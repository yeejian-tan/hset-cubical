{-# OPTIONS --cubical=uip --guardedness #-}

open import Example.Category

module Example.Term {C : Category} where

-- open import Agda.Builtin.Cubical.SqFill renaming (prim^sqFill to sqFill)
open import Function.Base using (id)
open import Example.Context
open import Example.Type
open import Cubical.Foundations.Prelude hiding (_,_)
open import Example.SubstitutionEquality

open Category C

private
  variable
    x : Obj
    Γ Δ Θ : Ctx C
    T S S' R : Ty Γ

record Tm (Γ : Ctx C) (T : Ty Γ) : Set where
  no-eta-equality
  constructor MkTm
  field
    term : (x : Obj) (γ : Γ ⟨ x ⟩) → T ⟨ x , γ ⟩
    naturality : ∀ {x y} {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
                 (f : Hom x y) (eγ : Γ ⟪ f ⟫ γy ≡ γx)
               → T ⟪ f , eγ ⟫ (term y γy) ≡ term x γx

open Tm public renaming (term to infix 15 _⟨_,_⟩')

private
  variable
    t t' : Tm Γ T
    s s' : Tm Γ S

ι[_]_ : T ≡ S → Tm Γ S → Tm Γ T
ι[ p ] s = subst (Tm _) (λ i → p (~ i)) s

ι⁻¹[_]_ : T ≡ S → Tm Γ T → Tm Γ S
ι⁻¹[ p ] t = subst (Tm _) p t

ι-cong : {T=S : T ≡ S} → s ≡ s' → ι[ T=S ] s ≡ ι[ T=S ] s'
ι-cong {T=S = T=S} e = cong (ι[ T=S ]_) e

-- substitution of terms
_[_]' : Tm Γ T → (σ : Δ ⇒ Γ) → Tm Δ (T [ σ ])
(t [ σ ]') ⟨ x , δ ⟩' = t ⟨ x , func σ δ ⟩'
naturality (t [ σ ]') f eγ = naturality t f _

record _≅ᵗᵐ_ {Γ : Ctx C} {T : Ty Γ} (t s : Tm Γ T) : Set where
  field
    eq : ∀ {x} γ → t ⟨ x , γ ⟩' ≡ s ⟨ x , γ ⟩'
open _≅ᵗᵐ_ public

≅ᵗᵐ→≡ : {t s : Tm Γ T} → t ≅ᵗᵐ s → t ≡ s
≅ᵗᵐ→≡ {t = t} {s = s} t~s i ⟨ x , γ ⟩' = t~s .eq {x} γ i
≅ᵗᵐ→≡ {T = T} {t = t} {s = s} t~s i .naturality {x = x} {γy = γy} {γx = γx} f eγ =
  sqFill (T ⟨ x , γx ⟩)
         (naturality t f eγ)
         (naturality s f eγ)
         (λ j → T ⟪ f , eγ ⟫ (t~s .eq γy j))
         (λ j → t~s .eq γx j)
         i
-- i = i0 ⊢ t .naturality f eγ
-- i = i1 ⊢ s .naturality f eγ

tm-subst-cong-tm : (σ : Δ ⇒ Γ) → t ≡ s → t [ σ ]' ≡ s [ σ ]'
tm-subst-cong-tm σ e i = e i [ σ ]'

tm-subst-id-P : (t : Tm Γ T) → PathP (λ i → Tm Γ (ty-subst-id T i)) (t [ id-subst Γ ]') t
tm-subst-id-P t i ⟨ x , γ ⟩' = t ⟨ x , γ ⟩'
tm-subst-id-P {Γ = Γ} {T = T} t i .naturality {x = x} {y = y} {γy = γy} {γx = γx} f eγ =
  sqFill (T ⟨ x , γx ⟩)
         (naturality (t [ id-subst Γ ]') f eγ)
         (naturality t f eγ)
         (λ j → (ty-subst-id T j) ⟪ f , eγ ⟫ (t ⟨ y , γy ⟩'))
         refl
         i

tm-subst-id : (t : Tm Γ T) → t [ id-subst Γ ]' ≡ ι[ ty-subst-id T ] t
tm-subst-id t = sym (fromPathP (λ i → tm-subst-id-P t (~ i)))

tm-subst-comp-P : {T : Ty Θ} (t : Tm Θ T) (τ : Γ ⇒ Θ) (σ : Δ ⇒ Γ)
                → PathP (λ i → Tm Δ (ty-subst-comp T τ σ i))
                        (t [ τ ]' [ σ ]')
                        (t [ τ ⊚ σ ]')
tm-subst-comp-P t τ σ i ⟨ x , δ ⟩' = t ⟨ x , func τ (func σ δ) ⟩'
tm-subst-comp-P {T = T} t τ σ i .naturality {x = x} {y = y} {γy = γy} {γx = γx} f eγ =
  sqFill (T ⟨ x , func τ (func σ γx) ⟩)
         (naturality (t [ τ ]' [ σ ]') f eγ)
         (naturality (t [ τ ⊚ σ ]') f eγ)
         (λ j → (ty-subst-comp T τ σ j) ⟪ f , eγ ⟫ (t ⟨ y , func τ (func σ γy) ⟩'))
         refl
         i

tm-subst-comp : (t : Tm Θ T) (τ : Γ ⇒ Θ) (σ : Δ ⇒ Γ)
              → t [ τ ]' [ σ ]' ≡ ι[ ty-subst-comp T τ σ ] (t [ τ ⊚ σ ]')
tm-subst-comp t τ σ = sym (fromPathP λ i → tm-subst-comp-P t τ σ (~ i))

-- need these for ctx-ext-subst-β₂:
-- cells of ι[ q ] s are cells of s, transported along q
ι-term : (q : T ≡ S) (s : Tm Γ S) (x : Obj) (γ : Γ ⟨ x ⟩)
       → transport (λ i → q (~ i) ⟨ x , γ ⟩) (s ⟨ x , γ ⟩') ≡ (ι[ q ] s) ⟨ x , γ ⟩'
ι-term {Γ = Γ} q s x γ = fromPathP (λ i → transport-filler (λ j → Tm Γ (q (~ j))) s i ⟨ x , γ ⟩')

-- transport along a loop of types is the id
transport-loop : {A : Set} (L : A ≡ A) (a : A) → transport L a ≡ a
transport-loop L a =
    transport L a
  ≡⟨ cong (λ q → transport q a) (uip L refl) ⟩
    transport refl a
  ≡⟨ transportRefl a ⟩
    a ∎

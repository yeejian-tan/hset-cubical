{-# OPTIONS --cubical=uip --guardedness #-}

module Example.ComputeBool where

open import Cubical.Foundations.Prelude renaming (_,_ to [_,_])
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false)

open import Example.Category
open import Example.Context

import Example.Type
import Example.ContextExtension
import Example.Term

𝟙 : Category
𝟙 .Category.Obj = ⊤
𝟙 .Category.Hom _ _ = ⊤
𝟙 .Category.hom-id = tt
(𝟙 Category.· _) _ = record {}
𝟙 .Category.·-assoc = refl
𝟙 .Category.hom-id-r i = record {}
𝟙 .Category.hom-id-l i = record {}

open Example.Type {𝟙}
open Example.ContextExtension {𝟙}
open Example.Term {𝟙}

𝔹 : Ty ◇
𝔹 ⟨ _ , _ ⟩ = Bool
𝔹 ⟪ _ , _ ⟫ b = b
𝔹 .ty-id = refl
𝔹 .ty-comp = refl

-- map the varaible to true
σ : ◇ ⇒ ◇ ,, 𝔹
σ .func _ = [ tt , true ]
σ .naturality = refl

-- x : 𝔹 ⊢ x ≡ true
T : Ty (◇ ,, 𝔹)
T ⟨ _ , γ ⟩ = snd γ ≡ true
T ⟪ _ , e ⟫ p = sym (cong snd e) ∙ p
T .ty-id = uip _ _
T .ty-comp = uip _ _

square : Path (true ≡ true) refl refl
square i = (T [ ctx-ext-subst-η σ i ]) ⟪ tt , refl ⟫ refl

-- x : (i : I) → square i ≡ refl
-- x i = refl

F : Bool → Set
F true  = Bool
F false = ⊤

diagonal : true ≡ true
diagonal i = square i i

t : Tm ◇ 𝔹
t ⟨ _ , _ ⟩' = subst F diagonal true -- transp (λ i → F (diagonal i)) i0 true
t .naturality _ _ = refl

computes : t ⟨ tt , tt ⟩' ≡ true
computes = refl

-- with postulate we get: t ⟨ tt , tt ⟩' -> transp (λ i → F (diagonal i)) i0 true -> transp (λ i → F ((T [ ctx-ext-subst-η σ i ]) ⟪ tt , refl ⟫ refl i)) i0 true; which gets stuck
-- with ctx-ext-subst-η defined (in ContextExtension.agda) as:
-- ctx-ext-subst-η : (τ : Δ ⇒ Γ ,, T) → ⟨ π ⊚ τ , ext-subst-to-term τ ∈ T ⟩ ≡ τ
-- ctx-ext-subst-η τ i .func = func τ
-- ctx-ext-subst-η {T = T} τ i .naturality = uip (naturality ⟨ π ⊚ τ , ext-subst-to-term τ ∈ T ⟩) (naturality τ) i

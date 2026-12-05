{-# OPTIONS --cubical=uip --guardedness #-}

open import Example.Category

module Example.Type {C : Category} where

open import Example.Context
open import Cubical.Foundations.Prelude renaming (_,_ to [_,_])
-- open import Agda.Builtin.Cubical.SqFill renaming (prim^sqFill to sqFill)
open import Example.SubstitutionEquality 

open import Function.Base hiding (_⟨_⟩_)

open Category C

private
  variable
    x y z w : Obj
    Δ Γ Θ : Ctx C

record Ty (Γ : Ctx C) : Set₁ where
  no-eta-equality
  constructor MkTy
  field
    ty-cell : (x : Obj) (γ : Γ ⟨ x ⟩) → Set
    ty-hom : {x y : Obj} (f : Hom x y) {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
           → Γ ⟪ f ⟫ γy ≡ γx → ty-cell y γy → ty-cell x γx
    ty-id : {x : Obj} {γ : Γ ⟨ x ⟩} {t : ty-cell x γ}
          → ty-hom hom-id (ctx-id Γ) t ≡ t
    ty-comp : {x y z : Obj} {f : Hom x y} {g : Hom y z}
              {γz : Γ ⟨ z ⟩} {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
            → {eq-γ-zy : Γ ⟪ g ⟫ γz ≡ γy} {eq-γ-yx : Γ ⟪ f ⟫ γy ≡ γx}
              {t : ty-cell z γz}
            → ty-hom (g · f) (strong-ctx-comp Γ eq-γ-zy eq-γ-yx) t ≡ ty-hom f eq-γ-yx (ty-hom g eq-γ-zy t)

open Ty public renaming (ty-cell to infix 15 _⟨_,_⟩; ty-hom to infixr 11 _⟪_,_⟫_)

private
  variable
    T S R : Ty Γ
    T1 T2 T3 T4 : Ty Γ

open Ty public

ty-cong : (T : Ty Γ) {f f' : Hom x y} (eq-hom : f ≡ f')
          {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
          {eq-γ : Γ ⟪ f ⟫ γy ≡ γx} {eq-γ' : Γ ⟪ f' ⟫ γy ≡ γx}
          {t : T ⟨ y , γy ⟩}
        → T ⟪ f , eq-γ ⟫ t ≡ T ⟪ f' , eq-γ' ⟫ t
ty-cong {Γ = Γ} T eq-hom {eq-γ = eq-γ} {eq-γ' = eq-γ'} {t} i =
  T ⟪ (eq-hom i) , sqFill (Γ ⟨ _ ⟩) eq-γ eq-γ' (cong (Γ ⟪_⟫ _) eq-hom) refl i ⟫ t

strong-ty-id : (T : Ty Γ) {γ : Γ ⟨ x ⟩} {eγ : Γ ⟪ hom-id ⟫ γ ≡ γ} {t : T ⟨ x , γ ⟩}
             → T ⟪ hom-id , eγ ⟫ t ≡ t
strong-ty-id T = ty-cong T refl ∙ ty-id T

strong-ty-comp : (T : Ty Γ) {f : Hom x y} {g : Hom y z} {γz : Γ ⟨ z ⟩} {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
                {eγ-zx : Γ ⟪ g · f ⟫ γz ≡ γx} {eγ-zy : Γ ⟪ g ⟫ γz ≡ γy} {eγ-yx : Γ ⟪ f ⟫ γy ≡ γx}
                {t : T ⟨ z , γz ⟩} →
                T ⟪ g · f , eγ-zx ⟫ t ≡ T ⟪ f , eγ-yx ⟫ T ⟪ g , eγ-zy ⟫ t
strong-ty-comp T = ty-cong T refl ∙ ty-comp T

ty-cong-2-1 : (T : Ty Γ)
              {f : Hom x y} {g : Hom y z} {h : Hom x z} (e-hom : g · f ≡ h)
              {γz : Γ ⟨ z ⟩} {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
              {ef : Γ ⟪ f ⟫ γy ≡ γx} {eg : Γ ⟪ g ⟫ γz ≡ γy} {eh : Γ ⟪ h ⟫ γz ≡ γx}
              {t : T ⟨ z , γz ⟩} →
              T ⟪ f , ef ⟫ (T ⟪ g , eg ⟫ t) ≡ T ⟪ h , eh ⟫ t
ty-cong-2-1 T {f}{g}{h} e-hom {t = t} = 
    T ⟪ f , _ ⟫ T ⟪ g , _ ⟫ t
  ≡⟨ sym (ty-comp T) ⟩
    T ⟪ g · f , _ ⟫ t
  ≡⟨ ty-cong T e-hom ⟩
    T ⟪ h , _ ⟫ t ∎

ty-cong-2-2 : (T : Ty Γ)
              {f : Hom x y} {f' : Hom x z} {g : Hom y w} {g' : Hom z w} (e-hom : g · f ≡ g' · f')
              {γw : Γ ⟨ w ⟩} {γz : Γ ⟨ z ⟩} {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩}
              {ef : Γ ⟪ f ⟫ γy ≡ γx} {ef' : Γ ⟪ f' ⟫ γz ≡ γx}
              {eg : Γ ⟪ g ⟫ γw ≡ γy} {eg' : Γ ⟪ g' ⟫ γw ≡ γz}
              {t : T ⟨ w , γw ⟩} →
              T ⟪ f , ef ⟫ (T ⟪ g , eg ⟫ t) ≡ T ⟪ f' , ef' ⟫ (T ⟪ g' , eg' ⟫ t)
ty-cong-2-2 T {f}{f'}{g}{g'} e-hom {t = t} = 
    T ⟪ f , _ ⟫ T ⟪ g , _ ⟫ t
  ≡⟨ sym (ty-comp T) ⟩
    T ⟪ g · f , _ ⟫ t
  ≡⟨ ty-cong T e-hom ⟩
    T ⟪ g' · f' , _ ⟫ t
  ≡⟨ ty-comp T ⟩
    T ⟪ f' , _ ⟫ T ⟪ g' , _ ⟫ t ∎

ty-ctx-subst : (T : Ty Γ) {γ γ' : Γ ⟨ x ⟩} → γ ≡ γ' → T ⟨ x , γ ⟩ → T ⟨ x , γ' ⟩
ty-ctx-subst {Γ = Γ} T eq-γ t = T ⟪ hom-id , ctx-id Γ ∙ eq-γ ⟫ t

ty-ctx-subst-inverse-l : (T : Ty Γ) {γ γ' : Γ ⟨ x ⟩} {eγ : γ ≡ γ'} {t : T ⟨ x , γ ⟩} →
                        ty-ctx-subst T (sym eγ) (ty-ctx-subst T eγ t) ≡ t
ty-ctx-subst-inverse-l T = (ty-cong-2-1 T hom-id-l) ∙ (ty-id T)

ty-ctx-subst-inverse-r : (T : Ty Γ) {γ γ' : Γ ⟨ x ⟩} {eγ : γ ≡ γ'} {t : T ⟨ x , γ' ⟩} →
                        ty-ctx-subst T eγ (ty-ctx-subst T (sym eγ) t) ≡ t
ty-ctx-subst-inverse-r T = (ty-cong-2-1 T hom-id-l) ∙ (ty-id T)

to-Σ-ty-eq : ∀ {ℓ} {A : Set ℓ} (T : Ty Γ)
          {a b : A} (e : a ≡ b)
          {γ : A → Γ ⟨ x ⟩}
          {ta : T ⟨ x , γ a ⟩} {tb : T ⟨ x , γ b ⟩} → ty-ctx-subst T (cong γ e) ta ≡ tb
        → [ a , ta ] ≡ [ b , tb ]
to-Σ-ty-eq T {a = a} e {γ = γ} {ta = ta} et =
  J (λ b' e' → (tb' : T ⟨ _ , γ b' ⟩) (et' : ty-ctx-subst T (cong γ e') ta ≡ tb') → [ a , ta ] ≡ [ b' , tb' ])
    (λ tb et' → cong ([ a ,_]) (sym (ty-id T) ∙ ty-cong T refl ∙ et'))
    e _ et

from-Σ-ty-eq : ∀ {ℓ} {A : Set ℓ} (T : Ty Γ)
               {a b : A} {γ : A → Γ ⟨ x ⟩}
               {ta : T ⟨ x , γ a ⟩} {tb : T ⟨ x , γ b ⟩} →
               [ a , ta ] ≡ [ b , tb ] →
               Σ[ e ∈ a ≡ b ] (ty-ctx-subst T (cong γ e) ta ≡ tb)
from-Σ-ty-eq {Γ = Γ} {x = x} {A = A} T {a = a} {b = b} {γ = γ} {ta = ta} {tb = tb} eq =
  J (λ (p : Σ[ b' ∈ A ] (T ⟨ x , γ b' ⟩)) (eq' : [ a , ta ] ≡ p) →
       Σ[ e ∈ a ≡ fst p ] (ty-ctx-subst T (cong γ e) ta ≡ snd p))
    [ refl , strong-ty-id T ]
    eq

-- substitution of types
_[_] : Ty Γ → Δ ⇒ Γ → Ty Δ
T [ σ ] ⟨ x , δ ⟩ = T ⟨ x , func σ δ ⟩
_⟪_,_⟫_ (_[_] {Γ = Γ} T σ) f {δy}{δx} eγ-yx t = T ⟪ f , proof ⟫ t
  where
    proof : Γ ⟪ f ⟫ func σ δy ≡ func σ δx
    proof = (naturality σ) ∙ (cong (func σ) eγ-yx)
ty-id (T [ σ ]) = strong-ty-id T
ty-comp (T [ σ ]) = strong-ty-comp T

ty-subst-id : (T : Ty Γ) → T [ id-subst Γ ] ≡ T
ty-subst-id T i .ty-cell x γ = T ⟨ x , γ ⟩
ty-subst-id T i .ty-hom f eγ t =
  ty-cong T refl {eq-γ = refl ∙ cong id eγ} {eq-γ' = eγ} {t = t} i
ty-subst-id {Γ = Γ} T i .ty-id {t = t} =
  sqFill (T ⟨ _ , _ ⟩)
         (ty-id (T [ id-subst Γ ]))
         (ty-id T)
         (λ j → ty-subst-id T j .ty-hom hom-id (ctx-id Γ) t)
         refl
         i
ty-subst-id {Γ = Γ} T i .ty-comp {f = f} {g = g} {eq-γ-zy = eq-γ-zy} {eq-γ-yx = eq-γ-yx} {t = t} =
  sqFill (T ⟨ _ , _ ⟩)
         (ty-comp (T [ id-subst Γ ]))
         (ty-comp T)
         (λ j → ty-subst-id T j .ty-hom (g · f) (strong-ctx-comp Γ eq-γ-zy eq-γ-yx) t)
         (λ j → ty-subst-id T j .ty-hom f eq-γ-yx (ty-subst-id T j .ty-hom g eq-γ-zy t))
         i

ty-subst-comp : (T : Ty Θ) (τ : Γ ⇒ Θ) (σ : Δ ⇒ Γ) → T [ τ ] [ σ ] ≡ T [ τ ⊚ σ ]
ty-subst-comp T τ σ i .ty-cell x δ = T ⟨ x , func τ (func σ δ) ⟩
ty-subst-comp T τ σ i .ty-hom f eγ t =
  ty-cong T refl
    {eq-γ  = naturality τ ∙ cong (func τ) (naturality σ ∙ cong (func σ) eγ)}
    {eq-γ' = naturality (τ ⊚ σ) ∙ cong (func (τ ⊚ σ)) eγ}
    {t = t} i
ty-subst-comp {Δ = Δ} T τ σ i .ty-id {t = t} =
  sqFill (T ⟨ _ , _ ⟩)
         (ty-id (T [ τ ] [ σ ]))
         (ty-id (T [ τ ⊚ σ ]))
         (λ j → ty-subst-comp T τ σ j .ty-hom hom-id (ctx-id Δ) t)
         refl
         i
ty-subst-comp {Δ = Δ} T τ σ i .ty-comp {f = f} {g = g} {eq-γ-zy = eq-γ-zy} {eq-γ-yx = eq-γ-yx} {t = t} =
  sqFill (T ⟨ _ , _ ⟩)
         (ty-comp (T [ τ ] [ σ ]))
         (ty-comp (T [ τ ⊚ σ ]))
         (λ j → ty-subst-comp T τ σ j .ty-hom (g · f) (strong-ctx-comp Δ eq-γ-zy eq-γ-yx) t)
         (λ j → ty-subst-comp T τ σ j .ty-hom f eq-γ-yx (ty-subst-comp T τ σ j .ty-hom g eq-γ-zy t))
         i

ty-subst-cong-ty : (σ : Δ ⇒ Γ) → T ≡ S → T [ σ ] ≡ S [ σ ]
ty-subst-cong-ty σ e i = e i [ σ ]

ty-subst-cong-subst : {σ τ : Δ ⇒ Γ} → σ ≡ τ → (T : Ty Γ) → T [ σ ] ≡ T [ τ ]
ty-subst-cong-subst e T = cong (T [_]) e

ty-subst-cong-subst-2-1 : {σ1 : Γ ⇒ Δ} {σ2 : Δ ⇒ Θ} {τ : Γ ⇒ Θ}
                          (T : Ty Θ) → σ2 ⊚ σ1 ≡ τ →
                          T [ σ2 ] [ σ1 ] ≡ T [ τ ]
ty-subst-cong-subst-2-1 {σ1 = σ1} {σ2 = σ2} {τ = τ} T ε =
    T [ σ2 ] [ σ1 ]
  ≡⟨ ty-subst-comp T σ2 σ1 ⟩
    T [ σ2 ⊚ σ1 ]
  ≡⟨ cong (T [_]) ε ⟩
    T [ τ ] ∎

record _↣_ {Γ : Ctx C} (T : Ty Γ) (S : Ty Γ) : Set where
  no-eta-equality
  field
    func : ∀ {x} {γ} → T ⟨ x , γ ⟩ → S ⟨ x , γ ⟩
    naturality : ∀ {x y} {f : Hom x y} {γy : Γ ⟨ y ⟩} {γx : Γ ⟨ x ⟩} {eγ : Γ ⟪ f ⟫ γy ≡ γx} {t : T ⟨ y , γy ⟩} →
                 S ⟪ f , eγ ⟫ (func t) ≡ func (T ⟪ f , eγ ⟫ t)
open _↣_ public

id-trans : (T : Ty Γ) → T ↣ T
func (id-trans T) = id
naturality (id-trans T) = refl

_⊙_ : S ↣ T → R ↣ S → R ↣ T
func (φ ⊙ η) = func φ ∘ func η
naturality (_⊙_ {S = S}{T = T}{R = R} φ η) {f = f}{eγ = eγ} {t = r} =
    T ⟪ f , eγ ⟫ func φ (func η r)
  ≡⟨ naturality φ ⟩
    func φ (S ⟪ f , eγ ⟫ func η r)
  ≡⟨ cong (func φ) (naturality η) ⟩
    func φ (func η (R ⟪ f , eγ ⟫ r)) ∎

id-trans-unitʳ : {η : T ↣ S} → η ⊙ id-trans T ≡ η
id-trans-unitʳ {η = η} i .func = func η
id-trans-unitʳ {T = T} {η = η} i .naturality = uip (naturality (η ⊙ id-trans T)) (naturality η) i

id-trans-unitˡ : {η : T ↣ S} → id-trans S ⊙ η ≡ η
id-trans-unitˡ {η = η} i .func = func η
id-trans-unitˡ {S = S} {η = η} i .naturality = uip (naturality (id-trans S ⊙ η)) (naturality η) i

⊙-assoc : {T₁ : Ty Γ} {T₂ : Ty Γ} {T₃ : Ty Γ} {T₄ : Ty Γ}
          {η₃₄ : T₃ ↣ T₄} {η₂₃ : T₂ ↣ T₃} {η₁₂ : T₁ ↣ T₂} →
          (η₃₄ ⊙ η₂₃) ⊙ η₁₂ ≡ η₃₄ ⊙ (η₂₃ ⊙ η₁₂)
⊙-assoc {η₃₄ = η₃₄} {η₂₃ = η₂₃} {η₁₂ = η₁₂} i .func = func η₃₄ ∘ func η₂₃ ∘ func η₁₂
⊙-assoc {η₃₄ = η₃₄} {η₂₃ = η₂₃} {η₁₂ = η₁₂} i .naturality =
  uip (naturality ((η₃₄ ⊙ η₂₃) ⊙ η₁₂)) (naturality (η₃₄ ⊙ (η₂₃ ⊙ η₁₂))) i

⊙-congʳ : {φ : S ↣ T} {η η' : R ↣ S} → η ≡ η' → φ ⊙ η ≡ φ ⊙ η'
⊙-congʳ {φ = φ} e i = φ ⊙ e i

⊙-congˡ : {φ φ' : S ↣ T} {η : R ↣ S} → φ ≡ φ' → φ ⊙ η ≡ φ' ⊙ η
⊙-congˡ {η = η} e i = e i ⊙ η

record _≅ᵗʸ_ {Γ : Ctx C} (T : Ty Γ) (S : Ty Γ) : Set₁ where
  no-eta-equality
  field
    from : T ↣ S
    to : S ↣ T
    isoˡ : to ⊙ from ≡ id-trans T
    isoʳ : from ⊙ to ≡ id-trans S
open _≅ᵗʸ_ public

infix 10 _↣_
infix 1 _≅ᵗʸ_
infixl 20 _⊙_

reflᵗʸ : T ≅ᵗʸ T
reflᵗʸ {T = T} .from = id-trans T
reflᵗʸ {T = T} .to = id-trans T
reflᵗʸ {T = T} .isoˡ i .func = id
reflᵗʸ {T = T} .isoˡ i .naturality = uip (naturality (id-trans T ⊙ id-trans T)) refl i
reflᵗʸ {T = T} .isoʳ i .func = id
reflᵗʸ {T = T} .isoʳ i .naturality = uip (naturality (id-trans T ⊙ id-trans T)) refl i

symᵗʸ : S ≅ᵗʸ T → T ≅ᵗʸ S
symᵗʸ S=T .from = to S=T
symᵗʸ S=T .to   = from S=T
symᵗʸ S=T .isoˡ = isoʳ S=T
symᵗʸ S=T .isoʳ = isoˡ S=T

transᵗʸ : S ≅ᵗʸ T → T ≅ᵗʸ R → S ≅ᵗʸ R
transᵗʸ S=T T=R .from = from T=R ⊙ from S=T
transᵗʸ S=T T=R .to   = to S=T ⊙ to T=R
transᵗʸ {S = S} {T = T} S=T T=R .isoˡ =
    (to S=T ⊙ to T=R) ⊙ (from T=R ⊙ from S=T)
  ≡⟨ ⊙-assoc ⟩
    to S=T ⊙ (to T=R ⊙ (from T=R ⊙ from S=T))
  ≡⟨ ⊙-congʳ (sym ⊙-assoc) ⟩
    to S=T ⊙ ((to T=R ⊙ from T=R) ⊙ from S=T)
  ≡⟨ ⊙-congʳ (⊙-congˡ (isoˡ T=R)) ⟩
    to S=T ⊙ (id-trans T ⊙ from S=T)
  ≡⟨ ⊙-congʳ id-trans-unitˡ ⟩
    to S=T ⊙ from S=T
  ≡⟨ isoˡ S=T ⟩
    id-trans S ∎
transᵗʸ {T = T} {R = R} S=T T=R .isoʳ =
    (from T=R ⊙ from S=T) ⊙ (to S=T ⊙ to T=R)
  ≡⟨ ⊙-assoc ⟩
    from T=R ⊙ (from S=T ⊙ (to S=T ⊙ to T=R))
  ≡⟨ ⊙-congʳ (sym ⊙-assoc) ⟩
    from T=R ⊙ ((from S=T ⊙ to S=T) ⊙ to T=R)
  ≡⟨ ⊙-congʳ (⊙-congˡ (isoʳ S=T)) ⟩
    from T=R ⊙ (id-trans T ⊙ to T=R)
  ≡⟨ ⊙-congʳ id-trans-unitˡ ⟩
    from T=R ⊙ to T=R
  ≡⟨ isoʳ T=R ⟩
    id-trans R ∎

≡→≅ᵗʸ : {Γ : Ctx C} {T S : Ty Γ} → T ≡ S → T ≅ᵗʸ S
≡→≅ᵗʸ {T = T} T=S = subst (T ≅ᵗʸ_) T=S reflᵗʸ

-- ty-subst-cong-subst-2-2 : {Δ' : Ctx C} {σ1 : Γ ⇒ Δ} {σ2 : Δ ⇒ Θ} {τ1 : Γ ⇒ Δ'} {τ2 : Δ' ⇒ Θ}
--                           (T : Ty Θ) → σ2 ⊚ σ1 ≡ τ2 ⊚ τ1 →
--                           T [ σ2 ] [ σ1 ] ≅ᵗʸ T [ τ2 ] [ τ1 ]
-- ty-subst-cong-subst-2-2 {τ1 = τ1} {τ2 = τ2} T ε =
--   ≡→≅ᵗʸ (ty-subst-cong-subst-2-1 T ε ∙ sym (ty-subst-comp T τ2 τ1))

-- record _≅ᵉ_ {T S : Ty Γ} (e1 e2 : T ≅ᵗʸ S) : Set where
--   no-eta-equality
--   field
--     from-eq : from e1 ≡ from e2
-- open _≅ᵉ_ public

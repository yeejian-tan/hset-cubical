{-# OPTIONS --cubical=no-glue #-}

open import Helper
open import Agda.Builtin.Maybe
open import SqFillDef

module SqFillMaybe where
  module _ {ℓ} (A : Type ℓ) (sqFillA : SqFill A) where
    open import Agda.Builtin.Unit

    private
      nothing≠just : {x : A} → (nothing ≡ just x) → ⊥
      nothing≠just p = transport (cong isNothing p) tt
          where
          isNothing : Maybe A → Type
          isNothing nothing = ⊤
          isNothing (just y) = ⊥

      -- edge rules (cf. IU.agda): per constructor, pointwise, no J
      isNothing : Maybe A → Type
      isNothing nothing = ⊤
      isNothing (just _) = ⊥

      decodeEncodeNothing : (z : Maybe A) → isNothing z → nothing ≡ z
      decodeEncodeNothing nothing _ = refl
      decodeEncodeNothing (just _) ()

      isJust : Maybe A → Type
      isJust (just _) = ⊤
      isJust nothing = ⊥

      encodeJust : (z : Maybe A) → isJust z → A
      encodeJust (just x) _ = x
      encodeJust nothing ()

      decodeJust : A → Maybe A
      decodeJust x = just x

      decodeEncodeJust : (z : Maybe A) (h : isJust z) → decodeJust (encodeJust z h) ≡ z
      decodeEncodeJust (just _) _ = refl
      decodeEncodeJust nothing ()

    SqFillMaybe : SqFill (Maybe A)
    SqFillMaybe {nothing} {nothing} l {nothing} {nothing} r u d i j =
        (hcomp (λ where
            k (i = i0) → decodeEncodeNothing (l j) (subst-filler isNothing l tt j) k
            k (i = i1) → decodeEncodeNothing (r j) (subst-filler isNothing r tt j) k
            k (j = i0) → decodeEncodeNothing (u i) (subst-filler isNothing u tt i) k
            k (j = i1) → decodeEncodeNothing (d i) (subst-filler isNothing d tt i) k) nothing)
    SqFillMaybe {just lu} {just ld} l {just ru} {just rd} r u d i j =
        (hcomp (λ where
            k (i = i0) → decodeEncodeJust (l j) (subst-filler isJust l tt j) k
            k (i = i1) → decodeEncodeJust (r j) (subst-filler isJust r tt j) k
            k (j = i0) → decodeEncodeJust (u i) (subst-filler isJust u tt i) k
            k (j = i1) → decodeEncodeJust (d i) (subst-filler isJust d tt i) k)
        (just (sqFillA (λ j → encodeJust (l j) (subst-filler isJust l tt j))
                       (λ j → encodeJust (r j) (subst-filler isJust r tt j))
                       (λ i → encodeJust (u i) (subst-filler isJust u tt i))
                       (λ i → encodeJust (d i) (subst-filler isJust d tt i)) i j)))
    SqFillMaybe {nothing} {just y} l _ _ _                     = ⊥-elim (nothing≠just l)
    SqFillMaybe {nothing} {nothing} _ {just y} _ u _           = ⊥-elim (nothing≠just u)
    SqFillMaybe {nothing} {nothing} _ {nothing} {just y} _ _ d = ⊥-elim (nothing≠just d)
    SqFillMaybe {just x} {nothing} l _ _ _                     = ⊥-elim (nothing≠just (sym l))
    SqFillMaybe {just x} {just _} _ {nothing} _ u _            = ⊥-elim (nothing≠just (sym u))
    SqFillMaybe {just _} {just x} _ {just _} {nothing} _ _ d   = ⊥-elim (nothing≠just (sym d))


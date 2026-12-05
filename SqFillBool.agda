{-# OPTIONS --cubical=no-glue #-}

open import Helper
open import SqFillDef
open import Agda.Builtin.Bool

module SqFillBool where
  true≠false : true ≡ false → ⊥
  true≠false p = transport (cong isTrue p) true
    where
      isTrue : Bool → Type
      isTrue true = Bool
      isTrue false = ⊥

  private
    -- edge rules (cf. IU.agda): per constructor, pointwise, no J
    isTrue : Bool → Type
    isTrue true = ⊤
    isTrue false = ⊥

    decodeEncodeTrue : (z : Bool) → isTrue z → true ≡ z
    decodeEncodeTrue true _ = refl
    decodeEncodeTrue false ()

    isFalse : Bool → Type
    isFalse false = ⊤
    isFalse true = ⊥

    decodeEncodeFalse : (z : Bool) → isFalse z → false ≡ z
    decodeEncodeFalse false _ = refl
    decodeEncodeFalse true ()

  SqFillBool : SqFill Bool
  SqFillBool {true} {true} l {true} {true} r u d i j =
    (hcomp (λ where k (i = i0) → decodeEncodeTrue (l j) (subst-filler isTrue l tt j) k
                    k (i = i1) → decodeEncodeTrue (r j) (subst-filler isTrue r tt j) k
                    k (j = i0) → decodeEncodeTrue (u i) (subst-filler isTrue u tt i) k
                    k (j = i1) → decodeEncodeTrue (d i) (subst-filler isTrue d tt i) k) true)
  SqFillBool {false} {false} l {false} {false} r u d i j =
    (hcomp (λ where k (i = i0) → decodeEncodeFalse (l j) (subst-filler isFalse l tt j) k
                    k (i = i1) → decodeEncodeFalse (r j) (subst-filler isFalse r tt j) k
                    k (j = i0) → decodeEncodeFalse (u i) (subst-filler isFalse u tt i) k
                    k (j = i1) → decodeEncodeFalse (d i) (subst-filler isFalse d tt i) k) false)
  SqFillBool {true} {false} l _ _ _ = ⊥-elim (true≠false l)
  SqFillBool {true} {true} _ {false} _ u _ = ⊥-elim (true≠false u)
  SqFillBool {true} {true} _ {true} {false} _ _ d = ⊥-elim (true≠false d)
  SqFillBool {false} {true} l _ _ _ = ⊥-elim (true≠false (sym l))
  SqFillBool {false} {false} _ {true} _ u _ = ⊥-elim (true≠false (sym u))
  SqFillBool {false} {false} _ {false} {true} _ _ d = ⊥-elim (true≠false (sym d))


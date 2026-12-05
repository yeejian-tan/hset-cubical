{-# OPTIONS --cubical=no-glue #-}

open import Helper
open import Agda.Builtin.Nat
open import SqFillDef

module SqFillNat where
  private
    zero≠suc : {n : Nat} → zero ≡ suc n → ⊥
    zero≠suc p = transport (cong isZero p) zero
        where
        isZero : Nat → Type
        isZero zero = Nat
        isZero (suc _) = ⊥

    -- edge rules (cf. IU.agda): per constructor, pointwise, no J
    isZero : Nat → Type
    isZero zero = ⊤
    isZero (suc _) = ⊥

    decodeEncodeZero : (z : Nat) → isZero z → zero ≡ z
    decodeEncodeZero zero _ = refl
    decodeEncodeZero (suc _) ()

    isSuc : Nat → Type
    isSuc (suc _) = ⊤
    isSuc zero = ⊥

    encodeSuc : (z : Nat) → isSuc z → Nat
    encodeSuc (suc n) _ = n
    encodeSuc zero ()

    decodeSuc : Nat → Nat
    decodeSuc n = suc n

    decodeEncodeSuc : (z : Nat) (h : isSuc z) → decodeSuc (encodeSuc z h) ≡ z
    decodeEncodeSuc (suc _) _ = refl
    decodeEncodeSuc zero ()


  SqFillNat : SqFill Nat
  SqFillNat {zero} {zero} l {zero} {zero} r u d i j =
    (hcomp (λ where k (i = i0) → decodeEncodeZero (l j) (subst-filler isZero l tt j) k
                    k (i = i1) → decodeEncodeZero (r j) (subst-filler isZero r tt j) k
                    k (j = i0) → decodeEncodeZero (u i) (subst-filler isZero u tt i) k
                    k (j = i1) → decodeEncodeZero (d i) (subst-filler isZero d tt i) k) zero)
  SqFillNat {suc lu} {suc ld} l {suc ru} {suc rd} r u d i j =
    (hcomp (λ where k (i = i0) → decodeEncodeSuc (l j) (subst-filler isSuc l tt j) k
                    k (i = i1) → decodeEncodeSuc (r j) (subst-filler isSuc r tt j) k
                    k (j = i0) → decodeEncodeSuc (u i) (subst-filler isSuc u tt i) k
                    k (j = i1) → decodeEncodeSuc (d i) (subst-filler isSuc d tt i) k) (
          suc (SqFillNat {lu} (λ j → encodeSuc (l j) (subst-filler isSuc l tt j))
                              (λ j → encodeSuc (r j) (subst-filler isSuc r tt j))
                              (λ i → encodeSuc (u i) (subst-filler isSuc u tt i))
                              (λ i → encodeSuc (d i) (subst-filler isSuc d tt i)) i j)))
  SqFillNat {zero} {suc _} l {_} {_} _ _ _ = ⊥-elim (zero≠suc l)
  SqFillNat {zero} {zero} _ {suc _} {_} _ u _ = ⊥-elim (zero≠suc u)
  SqFillNat {zero} {zero} _ {zero} {suc _} _ _ d = ⊥-elim (zero≠suc d)
  SqFillNat {suc _} {zero} l {_} {_} _ _ _ = ⊥-elim (zero≠suc (sym l))
  SqFillNat {suc _} {suc _} _ {zero} {_} _ u _ = ⊥-elim (zero≠suc (sym u))
  SqFillNat {suc _} {suc _} _ {suc _} {zero} _ _ d = ⊥-elim (zero≠suc (sym d))


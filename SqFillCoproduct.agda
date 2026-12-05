{-# OPTIONS --cubical=no-glue #-}

open import Helper
open import SqFillDef

module SqFillCoproduct where
  data _+_ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
    inl : A → A + B
    inr : B → A + B

  module _ {ℓ ℓ'} (A : Type ℓ) (SqFillA : SqFill A) (B : Type ℓ') (SqFillB : SqFill B) where
    private
      inl≠inr : (x : A) (y : B) → (inl x ≡ inr y) → ⊥*
      inl≠inr x y p = transport (cong isLeft p) tt*
        where
          isLeft : (A + B) → Type (ℓ ⊔ ℓ')
          isLeft (inl x) = ⊤*
          isLeft (inr y) = ⊥*

      -- edge rules (cf. IU.agda): per constructor, pointwise, no J
      isInl : A + B → Type
      isInl (inl _) = ⊤
      isInl (inr _) = ⊥

      encodeInl : (z : A + B) → isInl z → A
      encodeInl (inl x) _ = x
      encodeInl (inr _) ()

      decodeInl : A → A + B
      decodeInl x = inl x

      decodeEncodeInl : (z : A + B) (h : isInl z) → decodeInl (encodeInl z h) ≡ z
      decodeEncodeInl (inl _) _ = refl
      decodeEncodeInl (inr _) ()

      isInr : A + B → Type
      isInr (inr _) = ⊤
      isInr (inl _) = ⊥

      encodeInr : (z : A + B) → isInr z → B
      encodeInr (inr x) _ = x
      encodeInr (inl _) ()

      decodeInr : B → A + B
      decodeInr x = inr x

      decodeEncodeInr : (z : A + B) (h : isInr z) → decodeInr (encodeInr z h) ≡ z
      decodeEncodeInr (inr _) _ = refl
      decodeEncodeInr (inl _) ()

    SqFillCoproduct : SqFill (A + B)
    SqFillCoproduct {inl lu} {inl ld} l {inl ru} {inl rd} r u d i j =
        (hcomp (λ where
            k (i = i0) → decodeEncodeInl (l j) (subst-filler isInl l tt j) k
            k (i = i1) → decodeEncodeInl (r j) (subst-filler isInl r tt j) k
            k (j = i0) → decodeEncodeInl (u i) (subst-filler isInl u tt i) k
            k (j = i1) → decodeEncodeInl (d i) (subst-filler isInl d tt i) k)
        (inl {A = A} {B = B} (SqFillA (λ j → encodeInl (l j) (subst-filler isInl l tt j))
                                      (λ j → encodeInl (r j) (subst-filler isInl r tt j))
                                      (λ i → encodeInl (u i) (subst-filler isInl u tt i))
                                      (λ i → encodeInl (d i) (subst-filler isInl d tt i)) i j)))
    SqFillCoproduct {inr lu} {inr ld} l {inr ru} {inr rd} r u d i j =
        (hcomp (λ where
            k (i = i0) → decodeEncodeInr (l j) (subst-filler isInr l tt j) k
            k (i = i1) → decodeEncodeInr (r j) (subst-filler isInr r tt j) k
            k (j = i0) → decodeEncodeInr (u i) (subst-filler isInr u tt i) k
            k (j = i1) → decodeEncodeInr (d i) (subst-filler isInr d tt i) k)
        (inr {A = A} {B = B} (SqFillB (λ j → encodeInr (l j) (subst-filler isInr l tt j))
                                      (λ j → encodeInr (r j) (subst-filler isInr r tt j))
                                      (λ i → encodeInr (u i) (subst-filler isInr u tt i))
                                      (λ i → encodeInr (d i) (subst-filler isInr d tt i)) i j)))
    SqFillCoproduct {inl x} {inr y} l _ _ _                 = ⊥*-elim (inl≠inr x y l)
    SqFillCoproduct {inl x} {inl _} _ {inr y} _ u _         = ⊥*-elim (inl≠inr x y u)
    SqFillCoproduct {inl _} {inl x} _ {inl _} {inr y} _ _ d = ⊥*-elim (inl≠inr x y d)
    SqFillCoproduct {inr x} {inl y} l _ _ _                 = ⊥*-elim (inl≠inr y x (sym l))
    SqFillCoproduct {inr x} {inr _} _ {inl y} _ u _         = ⊥*-elim (inl≠inr y x (sym u))
    SqFillCoproduct {inr _} {inr x} _ {inr _} {inl y} _ _ d = ⊥*-elim (inl≠inr y x (sym d))


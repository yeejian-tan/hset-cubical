{-# OPTIONS --cubical=no-glue #-}
open import Helper
open import Agda.Builtin.List
open import SqFillDef

module SqFillList where
  module _ {ℓ} (A : Type ℓ) (sqFillA : SqFill A) where
    open import Agda.Builtin.Product

    private
      nil≠cons : {x : A} {xs : List A} → [] ≡ x ∷ xs → ⊥*
      nil≠cons p = transport (cong isNil p) []
        where
        isNil : List A → Type ℓ
        isNil [] = List A
        isNil (_ ∷ _) = ⊥*

      -- edge rules (cf. IU.agda): per constructor, pointwise, no J
      isNil : List A → Type
      isNil [] = ⊤
      isNil (_ ∷ _) = ⊥

      decodeEncodeNil : (z : List A) → isNil z → [] ≡ z
      decodeEncodeNil [] _ = refl
      decodeEncodeNil (_ ∷ _) ()

      isCons : List A → Type
      isCons (_ ∷ _) = ⊤
      isCons [] = ⊥

      encodeCons : (z : List A) → isCons z → A × List A
      encodeCons (x ∷ xs) _ = x , xs
      encodeCons [] ()

      decodeCons : A × List A → List A
      decodeCons t = t .fst ∷ t .snd

      decodeEncodeCons : (z : List A) (h : isCons z) → decodeCons (encodeCons z h) ≡ z
      decodeEncodeCons (_ ∷ _) _ = refl
      decodeEncodeCons [] ()

    SqFillList : SqFill {ℓ = ℓ} (List {a = ℓ} A)
    SqFillList {[]} {[]} l {[]} {[]} r u d i j =
               (hcomp (λ where k (i = i0) → decodeEncodeNil (l j) (subst-filler isNil l tt j) k
                               k (i = i1) → decodeEncodeNil (r j) (subst-filler isNil r tt j) k
                               k (j = i0) → decodeEncodeNil (u i) (subst-filler isNil u tt i) k
                               k (j = i1) → decodeEncodeNil (d i) (subst-filler isNil d tt i) k) [])
    SqFillList {lu ∷ lus} {ld ∷ lds} l {ru ∷ rus} {rd ∷ rds} r u d i j =
               (hcomp (λ where k (i = i0) → decodeEncodeCons (l j) (subst-filler isCons l tt j) k
                               k (i = i1) → decodeEncodeCons (r j) (subst-filler isCons r tt j) k
                               k (j = i0) → decodeEncodeCons (u i) (subst-filler isCons u tt i) k
                               k (j = i1) → decodeEncodeCons (d i) (subst-filler isCons d tt i) k)
                  (sqFillA (λ j → encodeCons (l j) (subst-filler isCons l tt j) .fst)
                           (λ j → encodeCons (r j) (subst-filler isCons r tt j) .fst)
                           (λ i → encodeCons (u i) (subst-filler isCons u tt i) .fst)
                           (λ i → encodeCons (d i) (subst-filler isCons d tt i) .fst) i j
                      ∷ SqFillList {lus} (λ j → encodeCons (l j) (subst-filler isCons l tt j) .snd)
                                         (λ j → encodeCons (r j) (subst-filler isCons r tt j) .snd)
                                         (λ i → encodeCons (u i) (subst-filler isCons u tt i) .snd)
                                         (λ i → encodeCons (d i) (subst-filler isCons d tt i) .snd) i j))
    SqFillList {[]} {_ ∷ _} l {_} {_} _ _ _ = ⊥*-elim (nil≠cons l)
    SqFillList {[]} {[]} _ {_ ∷ _} {_} _ u _ = ⊥*-elim (nil≠cons u)
    SqFillList {[]} {[]} _ {[]} {_ ∷ _} _ _ d = ⊥*-elim (nil≠cons d)
    SqFillList {_ ∷ _} {[]} l {_} {_} _ _ _ = ⊥*-elim (nil≠cons (sym l))
    SqFillList {_ ∷ _} {_ ∷ _} _ {[]} {_} _ u _ = ⊥*-elim (nil≠cons (sym u))
    SqFillList {_ ∷ _} {_ ∷ _} _ {_ ∷ _} {[]} _ _ d = ⊥*-elim (nil≠cons (sym d))

    -- -- An experiment with the cover as a list as well. Matches on indexed datatypes, unsupported
    -- module SqFillList' {ℓ} (A : Type ℓ) (sqFillA : SqFill A) where
    --   -- nil≠cons : {x : A} {xs : List A} → [] ≡ x ∷ xs → ⊥
    --   -- nil≠cons p = transport (cong isNil p) tt
    --   --     where
    --   --     isNil : List A → Type
    --   --     isNil [] = ⊤
    --   --     isNil (_ ∷ _) = ⊥

    --   data ListCover' : List A → List A → Type ℓ where
    --     nilListCover : ListCover' [] []
    --     consListCover : {x y : A} {xs ys : List A} → x ≡ y → ListCover' xs ys → ListCover' (x ∷ xs) (y ∷ ys)

    --   reflCode' : (xs : List A) → ListCover' xs xs
    --   reflCode' [] = nilListCover
    --   reflCode' (x ∷ xs) = consListCover refl (reflCode' xs)

    --   encode' : (xs ys : List A) → xs ≡ ys → ListCover' xs ys
    --   encode' xs ys = J (λ ys _ → ListCover' xs ys) (reflCode' xs)

    --   -- Warning: unsupported index matching
    --   decode' : (xs ys : List A) → ListCover' xs ys → xs ≡ ys
    --   decode' [] [] nilListCover = refl
    --   decode' (x ∷ xs) (y ∷ ys) (consListCover p ps) = cong₂ _∷_ p (decode' xs ys ps)

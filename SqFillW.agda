{-# OPTIONS --cubical=no-glue #-}

open import SqFillDef
open import Helper
open import SqFillWGeneral using (SqFillΣW)


module SqFillW where

  data W {ℓS ℓP} (S : Type ℓS) (P : S → Type ℓP) : Type (ℓS ⊔ ℓP) where
    sup-W : (s : S) → (P s → W S P) → W S P

  module _ {ℓS ℓP} (S : Type ℓS) (P : S → Type ℓP) (sqFillS : SqFill S) where

    open import Agda.Builtin.Sigma

    WtoΣ : W S P → Σ S (λ s → P s → W S P)
    WtoΣ (sup-W s x) = (s , x)

    ΣtoW : Σ S (λ s → P s → W S P) → W S P
    ΣtoW (s , x) = sup-W s x

    encodeW : W S P → Σ S (λ s → P s → W S P)
    encodeW = WtoΣ

    decodeW : Σ S (λ s → P s → W S P) → W S P
    decodeW = ΣtoW

    decodeEncodeW : (w : W S P) → decodeW (encodeW w) ≡ w
    decodeEncodeW (sup-W _ _) = refl

    SqFillW : SqFill (W S P)
    SqFillW {sup-W s00 x00} {sup-W s01 x01} w0- {sup-W s10 x10} {sup-W s11 x11} w1- w-0 w-1 i j =
        (hcomp (λ where
            k (i = i0) → decodeEncodeW (w0- j) k
            k (i = i1) → decodeEncodeW (w1- j) k
            k (j = i0) → decodeEncodeW (w-0 i) k
            k (j = i1) → decodeEncodeW (w-1 i) k)
          (decodeSquare encodeWFilledSquare i j)
        )
        where
          decodeSquare : ∀{lu ld l ru rd r u d} → Square {A = Σ S (λ s → P s → W S P)} {lu} {ld} l {ru} {rd} r u d
                       → Square (λ j → decodeW (l j)) (λ j → decodeW (r j)) (λ i → decodeW (u i)) (λ i → decodeW (d i))
          decodeSquare {(lus , lux)} {l = l} {r = r} {u} {d} sq i j = ΣtoW (sq i j)

          -- the recursive calls are on the corner s00 and on x00 x: structurally smaller
          encodeWFilledSquare : Square {a₀₀ = (s00 , x00)} (λ j → encodeW (w0- j)) (λ j → encodeW (w1- j))
                                                           (λ i → encodeW (w-0 i)) (λ i → encodeW (w-1 i))
          encodeWFilledSquare = SqFillΣW S P (W S P) (sqFillS {s00}) (λ x → SqFillW {x00 x})
                                  (λ j → encodeW (w0- j)) (λ j → encodeW (w1- j)) (λ i → encodeW (w-0 i)) (λ i → encodeW (w-1 i))

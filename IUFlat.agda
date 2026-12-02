{-# OPTIONS --cubical=no-glue #-}
-- Two-level tower with NO data-type parameters: each level's previous
-- universe is a top-level definition instead of a module parameter.
--
-- L0 and L1 are verbatim copies of the body of IU.Step (IU.agda), with
-- the three module parameters turned into definitions (L0 over the empty
-- universe, as IUEl zero; L1 over L0), so both levels have every code.
-- Consequently L0.IU and L1.IU are parameterless data types, and Agda
-- transports in them by the identity (transport regularity holds), unlike
-- IU.Step.IU.  Experiments live in IUFlatExperiments.agda (same checks as
-- IUExperiments.agda).
open import Agda.Primitive renaming (Set to Type)
open import Helper
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Sigma
open import SqFillDef
open import SqFillWGeneral using (SqFillΣW)
open import SqFillSigma using (SqFillΣFrom; SqFillSigma)
open import SqFillCoproduct using (SqFillCoproduct) renaming (_+_ to _⊎_)

module IUFlat where
  Fam : Type₁
  Fam = Σ Type (λ A → A → Type)

  -- level 0: previous universe is empty
  module L0 where
    -- the previous universe is empty (as IUEl zero in IU.agda)
    IUPrev : Type
    IUPrev = ⊥
    ElPrev : IUPrev → Type
    ElPrev ()
    sqFillIUPrev : SqFill IUPrev
    sqFillIUPrev {()}
    sqFillElPrev : ∀ A' → SqFill (ElPrev A')
    sqFillElPrev ()

    mutual
      data IU : Type where
        IU' : IU                            -- hat(U)_i : U_(i+1)
        El' : (A' : IUPrev) → IU -- hat(A) : U_i => hat(A) : U_(i+1)
        ℕ' : IU
        Π' : (A : IU) → (El A → IU) → IU
        Σ' : (A : IU) → (El A → IU) → IU
        ⊥' : IU
        _⊎'_ : IU → IU → IU
        PathP' : (A : I → IU) (a0 : El (A i0)) (a1 : El (A i1)) → IU

      El : IU → Type
      El IU' = IUPrev                          -- El hat(U)_i = U_i
      El (El' A') = ElPrev A' -- El (hat(A)) = Elprev hat(A)
      El ℕ' = ℕ
      El (Π' A B) = (x : El A) → El (B x)
      El (Σ' A B) = Σ (El A) (λ x → El (B x))
      El ⊥' = ⊥
      El (A ⊎' B) = El A ⊎ El B
      El (PathP' A a0 a1) = PathP (λ i → El (A i)) a0 a1

    -- codes for the Σ-type of the arguments of PathP'
    PathPArgs : Type
    PathPArgs = Σ (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1)))

    CoverIU : (x y : IU) → Type
    CoverIU IU' IU' = ⊤
    CoverIU (El' A') (El' A'') = A' ≡ A''
    CoverIU ℕ' ℕ' = ⊤
    CoverIU (Π' A B) (Π' A' B') = (A , B) ≡ (A' , B')
    CoverIU (Σ' A B) (Σ' A' B') = (A , B) ≡ (A' , B')
    CoverIU ⊥' ⊥' = ⊤
    CoverIU (A ⊎' B) (A' ⊎' B') = Σ (A ≡ A') (λ _ → B ≡ B')
    CoverIU (PathP' A a0 a1) (PathP' A' a0' a1') = _≡_ {A = PathPArgs} (A , (a0 , a1)) (A' , (a0' , a1'))
    CoverIU _ _ = ⊥ -- different heads

    reflCodeIU : ∀ x → CoverIU x x
    reflCodeIU IU' = tt
    reflCodeIU (El' A') = refl
    reflCodeIU ℕ' = tt
    reflCodeIU (Π' x y) = refl
    reflCodeIU (Σ' x y) = refl
    reflCodeIU ⊥' = tt
    reflCodeIU (A ⊎' B) = refl , refl
    reflCodeIU (PathP' A a0 a1) = refl

    encodeIU : ∀ {x} {y} → x ≡ y → CoverIU x y
    encodeIU {x} = J (λ y _ → CoverIU x y) (reflCodeIU x)

    encodeIURefl : ∀ x → encodeIU {x} refl ≡ reflCodeIU x
    encodeIURefl x = JRefl (λ y _ → y) (reflCodeIU x)

    decodeIU : ∀ {x} {y} → CoverIU x y → x ≡ y
    decodeIU {IU'} {IU'} tt = refl
    decodeIU {El' x} {El' y} c = cong El' c
    decodeIU {ℕ'} {ℕ'} c = refl
    decodeIU {Π' A B} {Π' A' B'} c = cong₂ Π' (cong fst c) (cong snd c)
    decodeIU {Σ' A B} {Σ' A' B'} c = cong₂ Σ' (cong fst c) (cong snd c)
    decodeIU {⊥'} {⊥'} c = refl
    decodeIU {A ⊎' B} {A' ⊎' B'} c i = c .fst i ⊎' c .snd i
    decodeIU {PathP' A a0 a1} {PathP' A' a0' a1'} c i = PathP' (c i .fst) (c i .snd .fst) (c i .snd .snd)

    decodeIURefl : ∀ x → decodeIU (reflCodeIU x) ≡ refl
    decodeIURefl IU' = refl
    decodeIURefl (El' A') = refl
    decodeIURefl ℕ' = refl
    decodeIURefl (Π' x x₁) = refl
    decodeIURefl (Σ' x x₁) = refl
    decodeIURefl ⊥' = refl
    decodeIURefl (A ⊎' B) = refl
    decodeIURefl (PathP' _ _ _) = refl

    encodeIUΠ' : ∀ {a : I → IU} {b : (i : I) → El (a i) → IU} → CoverIU (Π' (a i0) (b i0)) (Π' (a i1) (b i1))
    encodeIUΠ' {a} {b} i = a i , b i

    decodeIUΠ' : ∀ {a : I → IU} {b : (i : I) → El (a i) → IU} → CoverIU (Π' (a i0) (b i0)) (Π' (a i1) (b i1)) → (Π' (a i0) (b i0)) ≡ (Π' (a i1) (b i1))
    decodeIUΠ' {a} {b} c i = Π' (c i .fst) (c i .snd)

    decodeEncodeIUΠ' : ∀ {a : I → IU} {b : (i : I) → El (a i) → IU} →
      decodeIUΠ' {a} {b} (encodeIUΠ' {a} {b}) ≡ (λ i → Π' (a i) (b i))
    decodeEncodeIUΠ' = refl

    decodeEncodeIU : ∀ {x} {y} p → decodeIU {x} {y} (encodeIU p) ≡ p
    decodeEncodeIU {x} = J (λ y p → decodeIU (encodeIU p) ≡ p) ((transport (λ i → decodeIU (encodeIURefl x (~ i)) ≡ refl) (decodeIURefl x)))

    sqFillIU : SqFill IU             -- this shows the universe itself has sqfill
    sqFillIUEl : ∀ x → SqFill (El x) -- this shows every type has sqfill.

    sqFillIU {IU'} {IU'} l {IU'} {IU'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              IU'
    sqFillIU {El' lu} {El' ld} l {El' ru} {El' rd} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (El' (sqFillIUEl IU' (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d) i j))
    sqFillIU {ℕ'} {ℕ'} l {ℕ'} {ℕ'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              ℕ'
    sqFillIU {⊥'} {⊥'} l {⊥'} {⊥'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              ⊥'

    -- Π' and Σ' have the same arguments (A , B) : Σ IU (λ A → El A → IU),
    -- a layer of a W-type: SqFillΣW.
    sqFillIU {Π' lu lub} {Π' ld ldb} l {Π' ru rub} {Π' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (decodeSquare encodeIUFilledSquare i j)
      where
        decodeSquare : ∀{lu ld l ru rd r u d}
            → Square {A = Σ IU (λ s → El s → IU)} {lu} {ld} l {ru} {rd} r u d
            → Square {a₀₀ = Π' (lu .fst) (lu .snd)} {Π' (fst ld) (snd ld)} (decodeIU l)
                     {Π' (fst ru) (snd ru)} {Π' (fst rd) (snd rd)} (decodeIU r) (decodeIU u) (decodeIU d)
        decodeSquare sq i j = Π' (sq i j .fst) (sq i j .snd)

        -- the recursive calls are on the corner lu and on lub x: structurally smaller
        encodeIUFilledSquare : Square {a₀₀ = (lu , lub)} (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)
        encodeIUFilledSquare = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                                 (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)

    sqFillIU {Σ' lu lub} {Σ' ld ldb} l {Σ' ru rub} {Σ' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (decodeSquare encodeIUFilledSquare i j)
      where
        decodeSquare : ∀{lu ld l ru rd r u d}
            → Square {A = Σ IU (λ s → El s → IU)} {lu} {ld} l {ru} {rd} r u d
            → Square {a₀₀ = Σ' (lu .fst) (lu .snd)} {Σ' (fst ld) (snd ld)} (decodeIU l)
                     {Σ' (fst ru) (snd ru)} {Σ' (fst rd) (snd rd)} (decodeIU r) (decodeIU u) (decodeIU d)
        decodeSquare sq i j = Σ' (sq i j .fst) (sq i j .snd)

        -- the recursive calls are on the corner lu and on lub x: structurally smaller
        encodeIUFilledSquare : Square {a₀₀ = (lu , lub)} (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)
        encodeIUFilledSquare = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                                 (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)

    -- ⊎': componentwise, recursive calls on the corners lA and lB
    sqFillIU {lA ⊎' lB} {ldA ⊎' ldB} l {ruA ⊎' ruB} {rdA ⊎' rdB} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (sqFillIU {lA} (encodeIU l .fst) (encodeIU r .fst) (encodeIU u .fst) (encodeIU d .fst) i j
               ⊎' sqFillIU {lB} (encodeIU l .snd) (encodeIU r .snd) (encodeIU u .snd) (encodeIU d .snd) i j)

    -- PathP': the arguments live in PathPArgs = Σ (I → IU) (λ A → El (A i0) × El (A i1)).
    -- The fibre does not mention IU, only El, whose filler sqFillIUEl does not
    -- call sqFillIU; so SqFillΣFrom (SqFillSigma with the base filler only at
    -- the corner) suffices, with the recursive call on the corner luA k.
    sqFillIU {PathP' luA lua0 lua1} {PathP' ldA lda0 lda1} l {PathP' ruA rua0 rua1} {PathP' rdA rda0 rda1} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (decodeSquare encodeIUFilledSquare i j)
      where
        decodeSquare : ∀{lu ld l ru rd r u d}
            → Square {A = PathPArgs} {lu} {ld} l {ru} {rd} r u d
            → Square {a₀₀ = PathP' (lu .fst) (lu .snd .fst) (lu .snd .snd)} {PathP' (ld .fst) (ld .snd .fst) (ld .snd .snd)} (decodeIU l)
                     {PathP' (ru .fst) (ru .snd .fst) (ru .snd .snd)} {PathP' (rd .fst) (rd .snd .fst) (rd .snd .snd)} (decodeIU r) (decodeIU u) (decodeIU d)
        decodeSquare sq i j = PathP' (sq i j .fst) (sq i j .snd .fst) (sq i j .snd .snd)

        sqFillLine : SqFillFrom luA
        sqFillLine l' r' u' d' i j k = sqFillIU {luA k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

        encodeIUFilledSquare : Square {a₀₀ = (luA , (lua0 , lua1))} (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)
        encodeIUFilledSquare =
          SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) sqFillLine
            (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
            (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)

    -- mismatched heads on an edge: encodeIU gives ⊥ (generated: 3 × 8 × 7 clauses)
    sqFillIU {IU'} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)

    sqFillIU _ {IU'} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)

    sqFillIU {IU'} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)

    sqFillIUEl IU' = sqFillIUPrev
    sqFillIUEl (El' A') = sqFillElPrev A'
    sqFillIUEl ℕ' = SqFillNat
      where open import SqFillNat
    sqFillIUEl (Π' A' B') = SqFillPi (El A') (λ x → El (B' x)) (λ x → sqFillIUEl (B' x))
      where open import SqFillPi
    sqFillIUEl (Σ' A' B') = SqFillSigma (El A') (sqFillIUEl A') (λ x → El (B' x)) (λ x → sqFillIUEl (B' x))
    sqFillIUEl ⊥' {x} = ⊥-elim x
    sqFillIUEl (A ⊎' B) = SqFillCoproduct (El A) (sqFillIUEl A) (El B) (sqFillIUEl B)
    sqFillIUEl (PathP' A a0 a1) = SqFillPathP (El (A i0)) (El (A i1)) a0 a1 (λ i → El (A i)) (sqFillIUEl (A i0))
      where open import SqFillPath

    IUEl : Fam
    IUEl = IU , El

  -- level 1: previous universe is L0
  module L1 where
    IUPrev = L0.IU -- IU at the previous level
    ElPrev = L0.El -- El at the previous level
    sqFillIUPrev : SqFill IUPrev
    sqFillIUPrev = L0.sqFillIU
    sqFillElPrev : ∀ A' → SqFill (ElPrev A')
    sqFillElPrev = L0.sqFillIUEl

    mutual
      data IU : Type where
        IU' : IU                            -- hat(U)_i : U_(i+1)
        El' : (A' : IUPrev) → IU -- hat(A) : U_i => hat(A) : U_(i+1)
        ℕ' : IU
        Π' : (A : IU) → (El A → IU) → IU
        Σ' : (A : IU) → (El A → IU) → IU
        ⊥' : IU
        _⊎'_ : IU → IU → IU
        PathP' : (A : I → IU) (a0 : El (A i0)) (a1 : El (A i1)) → IU

      El : IU → Type
      El IU' = IUPrev                          -- El hat(U)_i = U_i
      El (El' A') = ElPrev A' -- El (hat(A)) = Elprev hat(A)
      El ℕ' = ℕ
      El (Π' A B) = (x : El A) → El (B x)
      El (Σ' A B) = Σ (El A) (λ x → El (B x))
      El ⊥' = ⊥
      El (A ⊎' B) = El A ⊎ El B
      El (PathP' A a0 a1) = PathP (λ i → El (A i)) a0 a1

    -- codes for the Σ-type of the arguments of PathP'
    PathPArgs : Type
    PathPArgs = Σ (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1)))

    CoverIU : (x y : IU) → Type
    CoverIU IU' IU' = ⊤
    CoverIU (El' A') (El' A'') = A' ≡ A''
    CoverIU ℕ' ℕ' = ⊤
    CoverIU (Π' A B) (Π' A' B') = (A , B) ≡ (A' , B')
    CoverIU (Σ' A B) (Σ' A' B') = (A , B) ≡ (A' , B')
    CoverIU ⊥' ⊥' = ⊤
    CoverIU (A ⊎' B) (A' ⊎' B') = Σ (A ≡ A') (λ _ → B ≡ B')
    CoverIU (PathP' A a0 a1) (PathP' A' a0' a1') = _≡_ {A = PathPArgs} (A , (a0 , a1)) (A' , (a0' , a1'))
    CoverIU _ _ = ⊥ -- different heads

    reflCodeIU : ∀ x → CoverIU x x
    reflCodeIU IU' = tt
    reflCodeIU (El' A') = refl
    reflCodeIU ℕ' = tt
    reflCodeIU (Π' x y) = refl
    reflCodeIU (Σ' x y) = refl
    reflCodeIU ⊥' = tt
    reflCodeIU (A ⊎' B) = refl , refl
    reflCodeIU (PathP' A a0 a1) = refl

    encodeIU : ∀ {x} {y} → x ≡ y → CoverIU x y
    encodeIU {x} = J (λ y _ → CoverIU x y) (reflCodeIU x)

    encodeIURefl : ∀ x → encodeIU {x} refl ≡ reflCodeIU x
    encodeIURefl x = JRefl (λ y _ → y) (reflCodeIU x)

    decodeIU : ∀ {x} {y} → CoverIU x y → x ≡ y
    decodeIU {IU'} {IU'} tt = refl
    decodeIU {El' x} {El' y} c = cong El' c
    decodeIU {ℕ'} {ℕ'} c = refl
    decodeIU {Π' A B} {Π' A' B'} c = cong₂ Π' (cong fst c) (cong snd c)
    decodeIU {Σ' A B} {Σ' A' B'} c = cong₂ Σ' (cong fst c) (cong snd c)
    decodeIU {⊥'} {⊥'} c = refl
    decodeIU {A ⊎' B} {A' ⊎' B'} c i = c .fst i ⊎' c .snd i
    decodeIU {PathP' A a0 a1} {PathP' A' a0' a1'} c i = PathP' (c i .fst) (c i .snd .fst) (c i .snd .snd)

    decodeIURefl : ∀ x → decodeIU (reflCodeIU x) ≡ refl
    decodeIURefl IU' = refl
    decodeIURefl (El' A') = refl
    decodeIURefl ℕ' = refl
    decodeIURefl (Π' x x₁) = refl
    decodeIURefl (Σ' x x₁) = refl
    decodeIURefl ⊥' = refl
    decodeIURefl (A ⊎' B) = refl
    decodeIURefl (PathP' _ _ _) = refl

    encodeIUΠ' : ∀ {a : I → IU} {b : (i : I) → El (a i) → IU} → CoverIU (Π' (a i0) (b i0)) (Π' (a i1) (b i1))
    encodeIUΠ' {a} {b} i = a i , b i

    decodeIUΠ' : ∀ {a : I → IU} {b : (i : I) → El (a i) → IU} → CoverIU (Π' (a i0) (b i0)) (Π' (a i1) (b i1)) → (Π' (a i0) (b i0)) ≡ (Π' (a i1) (b i1))
    decodeIUΠ' {a} {b} c i = Π' (c i .fst) (c i .snd)

    decodeEncodeIUΠ' : ∀ {a : I → IU} {b : (i : I) → El (a i) → IU} →
      decodeIUΠ' {a} {b} (encodeIUΠ' {a} {b}) ≡ (λ i → Π' (a i) (b i))
    decodeEncodeIUΠ' = refl

    decodeEncodeIU : ∀ {x} {y} p → decodeIU {x} {y} (encodeIU p) ≡ p
    decodeEncodeIU {x} = J (λ y p → decodeIU (encodeIU p) ≡ p) ((transport (λ i → decodeIU (encodeIURefl x (~ i)) ≡ refl) (decodeIURefl x)))

    sqFillIU : SqFill IU             -- this shows the universe itself has sqfill
    sqFillIUEl : ∀ x → SqFill (El x) -- this shows every type has sqfill.

    sqFillIU {IU'} {IU'} l {IU'} {IU'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              IU'
    sqFillIU {El' lu} {El' ld} l {El' ru} {El' rd} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (El' (sqFillIUEl IU' (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d) i j))
    sqFillIU {ℕ'} {ℕ'} l {ℕ'} {ℕ'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              ℕ'
    sqFillIU {⊥'} {⊥'} l {⊥'} {⊥'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              ⊥'

    -- Π' and Σ' have the same arguments (A , B) : Σ IU (λ A → El A → IU),
    -- a layer of a W-type: SqFillΣW.
    sqFillIU {Π' lu lub} {Π' ld ldb} l {Π' ru rub} {Π' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (decodeSquare encodeIUFilledSquare i j)
      where
        decodeSquare : ∀{lu ld l ru rd r u d}
            → Square {A = Σ IU (λ s → El s → IU)} {lu} {ld} l {ru} {rd} r u d
            → Square {a₀₀ = Π' (lu .fst) (lu .snd)} {Π' (fst ld) (snd ld)} (decodeIU l)
                     {Π' (fst ru) (snd ru)} {Π' (fst rd) (snd rd)} (decodeIU r) (decodeIU u) (decodeIU d)
        decodeSquare sq i j = Π' (sq i j .fst) (sq i j .snd)

        -- the recursive calls are on the corner lu and on lub x: structurally smaller
        encodeIUFilledSquare : Square {a₀₀ = (lu , lub)} (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)
        encodeIUFilledSquare = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                                 (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)

    sqFillIU {Σ' lu lub} {Σ' ld ldb} l {Σ' ru rub} {Σ' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (decodeSquare encodeIUFilledSquare i j)
      where
        decodeSquare : ∀{lu ld l ru rd r u d}
            → Square {A = Σ IU (λ s → El s → IU)} {lu} {ld} l {ru} {rd} r u d
            → Square {a₀₀ = Σ' (lu .fst) (lu .snd)} {Σ' (fst ld) (snd ld)} (decodeIU l)
                     {Σ' (fst ru) (snd ru)} {Σ' (fst rd) (snd rd)} (decodeIU r) (decodeIU u) (decodeIU d)
        decodeSquare sq i j = Σ' (sq i j .fst) (sq i j .snd)

        -- the recursive calls are on the corner lu and on lub x: structurally smaller
        encodeIUFilledSquare : Square {a₀₀ = (lu , lub)} (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)
        encodeIUFilledSquare = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                                 (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)

    -- ⊎': componentwise, recursive calls on the corners lA and lB
    sqFillIU {lA ⊎' lB} {ldA ⊎' ldB} l {ruA ⊎' ruB} {rdA ⊎' rdB} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (sqFillIU {lA} (encodeIU l .fst) (encodeIU r .fst) (encodeIU u .fst) (encodeIU d .fst) i j
               ⊎' sqFillIU {lB} (encodeIU l .snd) (encodeIU r .snd) (encodeIU u .snd) (encodeIU d .snd) i j)

    -- PathP': the arguments live in PathPArgs = Σ (I → IU) (λ A → El (A i0) × El (A i1)).
    -- The fibre does not mention IU, only El, whose filler sqFillIUEl does not
    -- call sqFillIU; so SqFillΣFrom (SqFillSigma with the base filler only at
    -- the corner) suffices, with the recursive call on the corner luA k.
    sqFillIU {PathP' luA lua0 lua1} {PathP' ldA lda0 lda1} l {PathP' ruA rua0 rua1} {PathP' rdA rda0 rda1} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeIU l k j
                       k (i = i1) → decodeEncodeIU r k j
                       k (j = i0) → decodeEncodeIU u k i
                       k (j = i1) → decodeEncodeIU d k i)
              (decodeSquare encodeIUFilledSquare i j)
      where
        decodeSquare : ∀{lu ld l ru rd r u d}
            → Square {A = PathPArgs} {lu} {ld} l {ru} {rd} r u d
            → Square {a₀₀ = PathP' (lu .fst) (lu .snd .fst) (lu .snd .snd)} {PathP' (ld .fst) (ld .snd .fst) (ld .snd .snd)} (decodeIU l)
                     {PathP' (ru .fst) (ru .snd .fst) (ru .snd .snd)} {PathP' (rd .fst) (rd .snd .fst) (rd .snd .snd)} (decodeIU r) (decodeIU u) (decodeIU d)
        decodeSquare sq i j = PathP' (sq i j .fst) (sq i j .snd .fst) (sq i j .snd .snd)

        sqFillLine : SqFillFrom luA
        sqFillLine l' r' u' d' i j k = sqFillIU {luA k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

        encodeIUFilledSquare : Square {a₀₀ = (luA , (lua0 , lua1))} (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)
        encodeIUFilledSquare =
          SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) sqFillLine
            (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
            (encodeIU l) (encodeIU r) (encodeIU u) (encodeIU d)

    -- mismatched heads on an edge: encodeIU gives ⊥ (generated: 3 × 8 × 7 clauses)
    sqFillIU {IU'} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {IU'} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {El' _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {ℕ'} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Π' _ _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {Σ' _ _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {⊥'} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {_ ⊎' _} {PathP' _ _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {IU'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {El' _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {ℕ'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {Π' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {Σ' _ _} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {⊥'} l _ _ _ = ⊥-elim (encodeIU l)
    sqFillIU {PathP' _ _ _} {_ ⊎' _} l _ _ _ = ⊥-elim (encodeIU l)

    sqFillIU _ {IU'} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {IU'} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {El' _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {ℕ'} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Π' _ _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {Σ' _ _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {⊥'} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {_ ⊎' _} {PathP' _ _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {IU'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {El' _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {ℕ'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {Π' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {Σ' _ _} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {⊥'} r _ _ = ⊥-elim (encodeIU r)
    sqFillIU _ {PathP' _ _ _} {_ ⊎' _} r _ _ = ⊥-elim (encodeIU r)

    sqFillIU {IU'} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {IU'} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {El' _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {ℕ'} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Π' _ _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {Σ' _ _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {⊥'} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {_ ⊎' _} _ {PathP' _ _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {IU'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {El' _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {ℕ'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {Π' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {Σ' _ _} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {⊥'} _ u _ = ⊥-elim (encodeIU u)
    sqFillIU {PathP' _ _ _} _ {_ ⊎' _} _ u _ = ⊥-elim (encodeIU u)

    sqFillIUEl IU' = sqFillIUPrev
    sqFillIUEl (El' A') = sqFillElPrev A'
    sqFillIUEl ℕ' = SqFillNat
      where open import SqFillNat
    sqFillIUEl (Π' A' B') = SqFillPi (El A') (λ x → El (B' x)) (λ x → sqFillIUEl (B' x))
      where open import SqFillPi
    sqFillIUEl (Σ' A' B') = SqFillSigma (El A') (sqFillIUEl A') (λ x → El (B' x)) (λ x → sqFillIUEl (B' x))
    sqFillIUEl ⊥' {x} = ⊥-elim x
    sqFillIUEl (A ⊎' B) = SqFillCoproduct (El A) (sqFillIUEl A) (El B) (sqFillIUEl B)
    sqFillIUEl (PathP' A a0 a1) = SqFillPathP (El (A i0)) (El (A i1)) a0 a1 (λ i → El (A i)) (sqFillIUEl (A i0))
      where open import SqFillPath

    IUEl : Fam
    IUEl = IU , El

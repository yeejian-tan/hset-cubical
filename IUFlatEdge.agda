{-# OPTIONS --cubical=no-glue #-}
open import Agda.Primitive renaming (Set to Type)
open import Helper
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Sigma
open import SqFillDef
open import SqFillWGeneral using (SqFillΣW)
open import SqFillSigma using (SqFillΣFrom; SqFillSigma)
open import SqFillCoproduct using (SqFillCoproduct) renaming (_+_ to _⊎_)

-- The *edge rules*.  IUFlat.agda builds sqFillIU from the encode-decode method,
-- with encodeIU and decodeEncodeIU defined by J, which computes only on refl.
-- So on an edge that is a line of a head, e.g.  λ j → Π' (A j) (B j),  the
-- arguments handed to the recursive call are the filler of  refl ∙ (A , B),
-- not (A , B), and the walls of the outer hcomp are not constant
-- (obstruction (c) in the experiment files).
--
-- Here the case split on the corners is the same, but there is no J: each
-- head C has its own pointwise  encodeC / decodeC / decodeEncodeC  (see "The
-- edge rules" below), used directly in the sqFillIU clauses.  On a line of
-- C the encoded edges are the lines of arguments and the walls are refl, so
-- constant.  On a neutral edge they are stuck, as the J's were.
--
-- The tower is that of IUFlat.agda: two levels, no data-type parameters,
-- every code at both levels (L0 over the empty universe).
module IUFlatEdge where
  Fam : Type₁
  Fam = Σ Type (λ A → A → Type)

  -- subst, at every point of the path
  subst-filler : ∀ {ℓa ℓb} {A : Type ℓa} {a a' : A} (B : A → Type ℓb) (p : a ≡ a') (b : B a)
               → PathP (λ i → B (p i)) b (subst B p b)
  subst-filler B p b = transport-filler (λ i → B (p i)) b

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

    -- the argument telescope of Π' and Σ'
    Tel : Type
    Tel = Σ IU (λ X → El X → IU)

    ----------------------------------------------------------------------
    -- The edge rules: the encode-decode method, per head and pointwise,
    -- without J.  For a head C:  isC z  says z has head C;  encodeC  reads
    -- the arguments off a C-code (absurd on any other head: no fallback);
    -- decodeC  is the constructor;  decodeEncodeC  is η for C-codes.  On an
    -- edge, the witness  isC (l j)  is carried along from the corner by
    -- subst-filler.  It is never inspected: on a line of C the encodes and
    -- the walls reduce whatever it is; on a neutral edge they are stuck.
    ----------------------------------------------------------------------

    isU : IU → Type
    isU IU' = ⊤
    isU _ = ⊥

    decodeEncodeU : (z : IU) → isU z → IU' ≡ z
    decodeEncodeU IU' _ = refl
    decodeEncodeU (El' _) ()
    decodeEncodeU ℕ' ()
    decodeEncodeU (Π' _ _) ()
    decodeEncodeU (Σ' _ _) ()
    decodeEncodeU ⊥' ()
    decodeEncodeU (_ ⊎' _) ()
    decodeEncodeU (PathP' _ _ _) ()

    isEl : IU → Type
    isEl (El' _) = ⊤
    isEl _ = ⊥

    encodeEl : (z : IU) → isEl z → IUPrev
    encodeEl (El' A) _ = A
    encodeEl IU' ()
    encodeEl ℕ' ()
    encodeEl (Π' _ _) ()
    encodeEl (Σ' _ _) ()
    encodeEl ⊥' ()
    encodeEl (_ ⊎' _) ()
    encodeEl (PathP' _ _ _) ()

    decodeEl : IUPrev → IU
    decodeEl A = El' A

    decodeEncodeEl : (z : IU) (h : isEl z) → decodeEl (encodeEl z h) ≡ z
    decodeEncodeEl (El' _) _ = refl
    decodeEncodeEl IU' ()
    decodeEncodeEl ℕ' ()
    decodeEncodeEl (Π' _ _) ()
    decodeEncodeEl (Σ' _ _) ()
    decodeEncodeEl ⊥' ()
    decodeEncodeEl (_ ⊎' _) ()
    decodeEncodeEl (PathP' _ _ _) ()

    isℕ : IU → Type
    isℕ ℕ' = ⊤
    isℕ _ = ⊥

    decodeEncodeℕ : (z : IU) → isℕ z → ℕ' ≡ z
    decodeEncodeℕ ℕ' _ = refl
    decodeEncodeℕ IU' ()
    decodeEncodeℕ (El' _) ()
    decodeEncodeℕ (Π' _ _) ()
    decodeEncodeℕ (Σ' _ _) ()
    decodeEncodeℕ ⊥' ()
    decodeEncodeℕ (_ ⊎' _) ()
    decodeEncodeℕ (PathP' _ _ _) ()

    isΠ : IU → Type
    isΠ (Π' _ _) = ⊤
    isΠ _ = ⊥

    encodeΠ : (z : IU) → isΠ z → Tel
    encodeΠ (Π' A B) _ = A , B
    encodeΠ IU' ()
    encodeΠ (El' _) ()
    encodeΠ ℕ' ()
    encodeΠ (Σ' _ _) ()
    encodeΠ ⊥' ()
    encodeΠ (_ ⊎' _) ()
    encodeΠ (PathP' _ _ _) ()

    decodeΠ : Tel → IU
    decodeΠ t = Π' (t .fst) (t .snd)

    decodeEncodeΠ : (z : IU) (h : isΠ z) → decodeΠ (encodeΠ z h) ≡ z
    decodeEncodeΠ (Π' _ _) _ = refl
    decodeEncodeΠ IU' ()
    decodeEncodeΠ (El' _) ()
    decodeEncodeΠ ℕ' ()
    decodeEncodeΠ (Σ' _ _) ()
    decodeEncodeΠ ⊥' ()
    decodeEncodeΠ (_ ⊎' _) ()
    decodeEncodeΠ (PathP' _ _ _) ()

    isΣ : IU → Type
    isΣ (Σ' _ _) = ⊤
    isΣ _ = ⊥

    encodeΣ : (z : IU) → isΣ z → Tel
    encodeΣ (Σ' A B) _ = A , B
    encodeΣ IU' ()
    encodeΣ (El' _) ()
    encodeΣ ℕ' ()
    encodeΣ (Π' _ _) ()
    encodeΣ ⊥' ()
    encodeΣ (_ ⊎' _) ()
    encodeΣ (PathP' _ _ _) ()

    decodeΣ : Tel → IU
    decodeΣ t = Σ' (t .fst) (t .snd)

    decodeEncodeΣ : (z : IU) (h : isΣ z) → decodeΣ (encodeΣ z h) ≡ z
    decodeEncodeΣ (Σ' _ _) _ = refl
    decodeEncodeΣ IU' ()
    decodeEncodeΣ (El' _) ()
    decodeEncodeΣ ℕ' ()
    decodeEncodeΣ (Π' _ _) ()
    decodeEncodeΣ ⊥' ()
    decodeEncodeΣ (_ ⊎' _) ()
    decodeEncodeΣ (PathP' _ _ _) ()

    is⊥ : IU → Type
    is⊥ ⊥' = ⊤
    is⊥ _ = ⊥

    decodeEncode⊥ : (z : IU) → is⊥ z → ⊥' ≡ z
    decodeEncode⊥ ⊥' _ = refl
    decodeEncode⊥ IU' ()
    decodeEncode⊥ (El' _) ()
    decodeEncode⊥ ℕ' ()
    decodeEncode⊥ (Π' _ _) ()
    decodeEncode⊥ (Σ' _ _) ()
    decodeEncode⊥ (_ ⊎' _) ()
    decodeEncode⊥ (PathP' _ _ _) ()

    is⊎ : IU → Type
    is⊎ (_ ⊎' _) = ⊤
    is⊎ _ = ⊥

    encode⊎ : (z : IU) → is⊎ z → Σ IU (λ _ → IU)
    encode⊎ (A ⊎' B) _ = A , B
    encode⊎ IU' ()
    encode⊎ (El' _) ()
    encode⊎ ℕ' ()
    encode⊎ (Π' _ _) ()
    encode⊎ (Σ' _ _) ()
    encode⊎ ⊥' ()
    encode⊎ (PathP' _ _ _) ()

    decode⊎ : Σ IU (λ _ → IU) → IU
    decode⊎ t = t .fst ⊎' t .snd

    decodeEncode⊎ : (z : IU) (h : is⊎ z) → decode⊎ (encode⊎ z h) ≡ z
    decodeEncode⊎ (_ ⊎' _) _ = refl
    decodeEncode⊎ IU' ()
    decodeEncode⊎ (El' _) ()
    decodeEncode⊎ ℕ' ()
    decodeEncode⊎ (Π' _ _) ()
    decodeEncode⊎ (Σ' _ _) ()
    decodeEncode⊎ ⊥' ()
    decodeEncode⊎ (PathP' _ _ _) ()

    isPathP : IU → Type
    isPathP (PathP' _ _ _) = ⊤
    isPathP _ = ⊥

    encodePathP : (z : IU) → isPathP z → PathPArgs
    encodePathP (PathP' A a0 a1) _ = A , (a0 , a1)
    encodePathP IU' ()
    encodePathP (El' _) ()
    encodePathP ℕ' ()
    encodePathP (Π' _ _) ()
    encodePathP (Σ' _ _) ()
    encodePathP ⊥' ()
    encodePathP (_ ⊎' _) ()

    decodePathP : PathPArgs → IU
    decodePathP t = PathP' (t .fst) (t .snd .fst) (t .snd .snd)

    decodeEncodePathP : (z : IU) (h : isPathP z) → decodePathP (encodePathP z h) ≡ z
    decodeEncodePathP (PathP' _ _ _) _ = refl
    decodeEncodePathP IU' ()
    decodeEncodePathP (El' _) ()
    decodeEncodePathP ℕ' ()
    decodeEncodePathP (Π' _ _) ()
    decodeEncodePathP (Σ' _ _) ()
    decodeEncodePathP ⊥' ()
    decodeEncodePathP (_ ⊎' _) ()

    sqFillIU : SqFill IU             -- this shows the universe itself has sqfill
    sqFillIUEl : ∀ x → SqFill (El x) -- this shows every type has sqfill.

    sqFillIU {IU'} {IU'} l {IU'} {IU'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeU (l j) (subst-filler isU l tt j) k
                       k (i = i1) → decodeEncodeU (r j) (subst-filler isU r tt j) k
                       k (j = i0) → decodeEncodeU (u i) (subst-filler isU u tt i) k
                       k (j = i1) → decodeEncodeU (d i) (subst-filler isU d tt i) k)
              IU'

    sqFillIU {El' lu} {El' ld} l {El' ru} {El' rd} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeEl (l j) (subst-filler isEl l tt j) k
                       k (i = i1) → decodeEncodeEl (r j) (subst-filler isEl r tt j) k
                       k (j = i0) → decodeEncodeEl (u i) (subst-filler isEl u tt i) k
                       k (j = i1) → decodeEncodeEl (d i) (subst-filler isEl d tt i) k)
              (decodeEl (sqFillIUEl IU'
                 (λ j → encodeEl (l j) (subst-filler isEl l tt j)) (λ j → encodeEl (r j) (subst-filler isEl r tt j))
                 (λ i → encodeEl (u i) (subst-filler isEl u tt i)) (λ i → encodeEl (d i) (subst-filler isEl d tt i)) i j))

    sqFillIU {ℕ'} {ℕ'} l {ℕ'} {ℕ'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeℕ (l j) (subst-filler isℕ l tt j) k
                       k (i = i1) → decodeEncodeℕ (r j) (subst-filler isℕ r tt j) k
                       k (j = i0) → decodeEncodeℕ (u i) (subst-filler isℕ u tt i) k
                       k (j = i1) → decodeEncodeℕ (d i) (subst-filler isℕ d tt i) k)
              ℕ'

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Π' lu lub} {Π' ld ldb} l {Π' ru rub} {Π' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeΠ (l j) (subst-filler isΠ l tt j) k
                       k (i = i1) → decodeEncodeΠ (r j) (subst-filler isΠ r tt j) k
                       k (j = i0) → decodeEncodeΠ (u i) (subst-filler isΠ u tt i) k
                       k (j = i1) → decodeEncodeΠ (d i) (subst-filler isΠ d tt i) k)
              (decodeΠ sq)
      where sq = SqFillΣW IU El IU {lu} {lub} (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (λ j → encodeΠ (l j) (subst-filler isΠ l tt j)) (λ j → encodeΠ (r j) (subst-filler isΠ r tt j))
                   (λ i → encodeΠ (u i) (subst-filler isΠ u tt i)) (λ i → encodeΠ (d i) (subst-filler isΠ d tt i)) i j

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Σ' lu lub} {Σ' ld ldb} l {Σ' ru rub} {Σ' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeΣ (l j) (subst-filler isΣ l tt j) k
                       k (i = i1) → decodeEncodeΣ (r j) (subst-filler isΣ r tt j) k
                       k (j = i0) → decodeEncodeΣ (u i) (subst-filler isΣ u tt i) k
                       k (j = i1) → decodeEncodeΣ (d i) (subst-filler isΣ d tt i) k)
              (decodeΣ sq)
      where sq = SqFillΣW IU El IU {lu} {lub} (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (λ j → encodeΣ (l j) (subst-filler isΣ l tt j)) (λ j → encodeΣ (r j) (subst-filler isΣ r tt j))
                   (λ i → encodeΣ (u i) (subst-filler isΣ u tt i)) (λ i → encodeΣ (d i) (subst-filler isΣ d tt i)) i j

    sqFillIU {⊥'} {⊥'} l {⊥'} {⊥'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncode⊥ (l j) (subst-filler is⊥ l tt j) k
                       k (i = i1) → decodeEncode⊥ (r j) (subst-filler is⊥ r tt j) k
                       k (j = i0) → decodeEncode⊥ (u i) (subst-filler is⊥ u tt i) k
                       k (j = i1) → decodeEncode⊥ (d i) (subst-filler is⊥ d tt i) k)
              ⊥'

    -- componentwise, recursive calls on the corners lA and lB
    sqFillIU {lA ⊎' lB} {ldA ⊎' ldB} l {ruA ⊎' ruB} {rdA ⊎' rdB} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncode⊎ (l j) (subst-filler is⊎ l tt j) k
                       k (i = i1) → decodeEncode⊎ (r j) (subst-filler is⊎ r tt j) k
                       k (j = i0) → decodeEncode⊎ (u i) (subst-filler is⊎ u tt i) k
                       k (j = i1) → decodeEncode⊎ (d i) (subst-filler is⊎ d tt i) k)
              (sqFillIU {lA}
                 (λ j → encode⊎ (l j) (subst-filler is⊎ l tt j) .fst) (λ j → encode⊎ (r j) (subst-filler is⊎ r tt j) .fst)
                 (λ i → encode⊎ (u i) (subst-filler is⊎ u tt i) .fst) (λ i → encode⊎ (d i) (subst-filler is⊎ d tt i) .fst) i j
               ⊎' sqFillIU {lB}
                 (λ j → encode⊎ (l j) (subst-filler is⊎ l tt j) .snd) (λ j → encode⊎ (r j) (subst-filler is⊎ r tt j) .snd)
                 (λ i → encode⊎ (u i) (subst-filler is⊎ u tt i) .snd) (λ i → encode⊎ (d i) (subst-filler is⊎ d tt i) .snd) i j)

    -- the recursive call is on the corner luA k (see IU.agda)
    sqFillIU {PathP' luA lua0 lua1} {PathP' ldA lda0 lda1} l {PathP' ruA rua0 rua1} {PathP' rdA rda0 rda1} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodePathP (l j) (subst-filler isPathP l tt j) k
                       k (i = i1) → decodeEncodePathP (r j) (subst-filler isPathP r tt j) k
                       k (j = i0) → decodeEncodePathP (u i) (subst-filler isPathP u tt i) k
                       k (j = i1) → decodeEncodePathP (d i) (subst-filler isPathP d tt i) k)
              (decodePathP sq)
      where
        sqFillLine : SqFillFrom luA
        sqFillLine l' r' u' d' i j k = sqFillIU {luA k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

        sq = SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) {luA} {lua0 , lua1} sqFillLine
               (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
               (λ j → encodePathP (l j) (subst-filler isPathP l tt j)) (λ j → encodePathP (r j) (subst-filler isPathP r tt j))
               (λ i → encodePathP (u i) (subst-filler isPathP u tt i)) (λ i → encodePathP (d i) (subst-filler isPathP d tt i)) i j

    -- mismatched heads on an edge: subst gives ⊥
    sqFillIU {IU'} {(El' _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {ℕ'} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {⊥'} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {(El' _)} {IU'} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {ℕ'} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {⊥'} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {ℕ'} {IU'} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(El' _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {⊥'} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {(Π' _ _)} {IU'} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(El' _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {ℕ'} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {⊥'} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Σ' _ _)} {IU'} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(El' _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {ℕ'} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {⊥'} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {⊥'} {IU'} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(El' _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {ℕ'} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(Π' _ _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {(_ ⊎' _)} {IU'} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(El' _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {ℕ'} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {⊥'} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(PathP' _ _ _)} {IU'} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(El' _)} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {ℕ'} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {⊥'} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isPathP l tt)

    sqFillIU _ {IU'} {(El' _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {ℕ'} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(Π' _ _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(Σ' _ _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {⊥'} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {(El' _)} {IU'} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {ℕ'} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(Π' _ _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {⊥'} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {ℕ'} {IU'} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(El' _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(Π' _ _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(Σ' _ _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {⊥'} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {(Π' _ _)} {IU'} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(El' _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {ℕ'} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {⊥'} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Σ' _ _)} {IU'} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(El' _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {ℕ'} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(Π' _ _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {⊥'} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {⊥'} {IU'} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(El' _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {ℕ'} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(Π' _ _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(Σ' _ _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(_ ⊎' _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {(_ ⊎' _)} {IU'} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(El' _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {ℕ'} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(Π' _ _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {⊥'} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(PathP' _ _ _)} {IU'} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(El' _)} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {ℕ'} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(Π' _ _)} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {⊥'} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isPathP r tt)

    sqFillIU {IU'} _ {(El' _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {ℕ'} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {⊥'} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {(El' _)} _ {IU'} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {ℕ'} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {⊥'} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {ℕ'} _ {IU'} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(El' _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {⊥'} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {(Π' _ _)} _ {IU'} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(El' _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {ℕ'} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {⊥'} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Σ' _ _)} _ {IU'} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(El' _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {ℕ'} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {⊥'} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {⊥'} _ {IU'} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(El' _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {ℕ'} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(Π' _ _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {(_ ⊎' _)} _ {IU'} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(El' _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {ℕ'} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {⊥'} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(PathP' _ _ _)} _ {IU'} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(El' _)} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {ℕ'} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {⊥'} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isPathP u tt)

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

    -- the argument telescope of Π' and Σ'
    Tel : Type
    Tel = Σ IU (λ X → El X → IU)

    ----------------------------------------------------------------------
    -- The edge rules: the encode-decode method, per head and pointwise,
    -- without J.  For a head C:  isC z  says z has head C;  encodeC  reads
    -- the arguments off a C-code (absurd on any other head: no fallback);
    -- decodeC  is the constructor;  decodeEncodeC  is η for C-codes.  On an
    -- edge, the witness  isC (l j)  is carried along from the corner by
    -- subst-filler.  It is never inspected: on a line of C the encodes and
    -- the walls reduce whatever it is; on a neutral edge they are stuck.
    ----------------------------------------------------------------------

    isU : IU → Type
    isU IU' = ⊤
    isU _ = ⊥

    decodeEncodeU : (z : IU) → isU z → IU' ≡ z
    decodeEncodeU IU' _ = refl
    decodeEncodeU (El' _) ()
    decodeEncodeU ℕ' ()
    decodeEncodeU (Π' _ _) ()
    decodeEncodeU (Σ' _ _) ()
    decodeEncodeU ⊥' ()
    decodeEncodeU (_ ⊎' _) ()
    decodeEncodeU (PathP' _ _ _) ()

    isEl : IU → Type
    isEl (El' _) = ⊤
    isEl _ = ⊥

    encodeEl : (z : IU) → isEl z → IUPrev
    encodeEl (El' A) _ = A
    encodeEl IU' ()
    encodeEl ℕ' ()
    encodeEl (Π' _ _) ()
    encodeEl (Σ' _ _) ()
    encodeEl ⊥' ()
    encodeEl (_ ⊎' _) ()
    encodeEl (PathP' _ _ _) ()

    decodeEl : IUPrev → IU
    decodeEl A = El' A

    decodeEncodeEl : (z : IU) (h : isEl z) → decodeEl (encodeEl z h) ≡ z
    decodeEncodeEl (El' _) _ = refl
    decodeEncodeEl IU' ()
    decodeEncodeEl ℕ' ()
    decodeEncodeEl (Π' _ _) ()
    decodeEncodeEl (Σ' _ _) ()
    decodeEncodeEl ⊥' ()
    decodeEncodeEl (_ ⊎' _) ()
    decodeEncodeEl (PathP' _ _ _) ()

    isℕ : IU → Type
    isℕ ℕ' = ⊤
    isℕ _ = ⊥

    decodeEncodeℕ : (z : IU) → isℕ z → ℕ' ≡ z
    decodeEncodeℕ ℕ' _ = refl
    decodeEncodeℕ IU' ()
    decodeEncodeℕ (El' _) ()
    decodeEncodeℕ (Π' _ _) ()
    decodeEncodeℕ (Σ' _ _) ()
    decodeEncodeℕ ⊥' ()
    decodeEncodeℕ (_ ⊎' _) ()
    decodeEncodeℕ (PathP' _ _ _) ()

    isΠ : IU → Type
    isΠ (Π' _ _) = ⊤
    isΠ _ = ⊥

    encodeΠ : (z : IU) → isΠ z → Tel
    encodeΠ (Π' A B) _ = A , B
    encodeΠ IU' ()
    encodeΠ (El' _) ()
    encodeΠ ℕ' ()
    encodeΠ (Σ' _ _) ()
    encodeΠ ⊥' ()
    encodeΠ (_ ⊎' _) ()
    encodeΠ (PathP' _ _ _) ()

    decodeΠ : Tel → IU
    decodeΠ t = Π' (t .fst) (t .snd)

    decodeEncodeΠ : (z : IU) (h : isΠ z) → decodeΠ (encodeΠ z h) ≡ z
    decodeEncodeΠ (Π' _ _) _ = refl
    decodeEncodeΠ IU' ()
    decodeEncodeΠ (El' _) ()
    decodeEncodeΠ ℕ' ()
    decodeEncodeΠ (Σ' _ _) ()
    decodeEncodeΠ ⊥' ()
    decodeEncodeΠ (_ ⊎' _) ()
    decodeEncodeΠ (PathP' _ _ _) ()

    isΣ : IU → Type
    isΣ (Σ' _ _) = ⊤
    isΣ _ = ⊥

    encodeΣ : (z : IU) → isΣ z → Tel
    encodeΣ (Σ' A B) _ = A , B
    encodeΣ IU' ()
    encodeΣ (El' _) ()
    encodeΣ ℕ' ()
    encodeΣ (Π' _ _) ()
    encodeΣ ⊥' ()
    encodeΣ (_ ⊎' _) ()
    encodeΣ (PathP' _ _ _) ()

    decodeΣ : Tel → IU
    decodeΣ t = Σ' (t .fst) (t .snd)

    decodeEncodeΣ : (z : IU) (h : isΣ z) → decodeΣ (encodeΣ z h) ≡ z
    decodeEncodeΣ (Σ' _ _) _ = refl
    decodeEncodeΣ IU' ()
    decodeEncodeΣ (El' _) ()
    decodeEncodeΣ ℕ' ()
    decodeEncodeΣ (Π' _ _) ()
    decodeEncodeΣ ⊥' ()
    decodeEncodeΣ (_ ⊎' _) ()
    decodeEncodeΣ (PathP' _ _ _) ()

    is⊥ : IU → Type
    is⊥ ⊥' = ⊤
    is⊥ _ = ⊥

    decodeEncode⊥ : (z : IU) → is⊥ z → ⊥' ≡ z
    decodeEncode⊥ ⊥' _ = refl
    decodeEncode⊥ IU' ()
    decodeEncode⊥ (El' _) ()
    decodeEncode⊥ ℕ' ()
    decodeEncode⊥ (Π' _ _) ()
    decodeEncode⊥ (Σ' _ _) ()
    decodeEncode⊥ (_ ⊎' _) ()
    decodeEncode⊥ (PathP' _ _ _) ()

    is⊎ : IU → Type
    is⊎ (_ ⊎' _) = ⊤
    is⊎ _ = ⊥

    encode⊎ : (z : IU) → is⊎ z → Σ IU (λ _ → IU)
    encode⊎ (A ⊎' B) _ = A , B
    encode⊎ IU' ()
    encode⊎ (El' _) ()
    encode⊎ ℕ' ()
    encode⊎ (Π' _ _) ()
    encode⊎ (Σ' _ _) ()
    encode⊎ ⊥' ()
    encode⊎ (PathP' _ _ _) ()

    decode⊎ : Σ IU (λ _ → IU) → IU
    decode⊎ t = t .fst ⊎' t .snd

    decodeEncode⊎ : (z : IU) (h : is⊎ z) → decode⊎ (encode⊎ z h) ≡ z
    decodeEncode⊎ (_ ⊎' _) _ = refl
    decodeEncode⊎ IU' ()
    decodeEncode⊎ (El' _) ()
    decodeEncode⊎ ℕ' ()
    decodeEncode⊎ (Π' _ _) ()
    decodeEncode⊎ (Σ' _ _) ()
    decodeEncode⊎ ⊥' ()
    decodeEncode⊎ (PathP' _ _ _) ()

    isPathP : IU → Type
    isPathP (PathP' _ _ _) = ⊤
    isPathP _ = ⊥

    encodePathP : (z : IU) → isPathP z → PathPArgs
    encodePathP (PathP' A a0 a1) _ = A , (a0 , a1)
    encodePathP IU' ()
    encodePathP (El' _) ()
    encodePathP ℕ' ()
    encodePathP (Π' _ _) ()
    encodePathP (Σ' _ _) ()
    encodePathP ⊥' ()
    encodePathP (_ ⊎' _) ()

    decodePathP : PathPArgs → IU
    decodePathP t = PathP' (t .fst) (t .snd .fst) (t .snd .snd)

    decodeEncodePathP : (z : IU) (h : isPathP z) → decodePathP (encodePathP z h) ≡ z
    decodeEncodePathP (PathP' _ _ _) _ = refl
    decodeEncodePathP IU' ()
    decodeEncodePathP (El' _) ()
    decodeEncodePathP ℕ' ()
    decodeEncodePathP (Π' _ _) ()
    decodeEncodePathP (Σ' _ _) ()
    decodeEncodePathP ⊥' ()
    decodeEncodePathP (_ ⊎' _) ()

    sqFillIU : SqFill IU             -- this shows the universe itself has sqfill
    sqFillIUEl : ∀ x → SqFill (El x) -- this shows every type has sqfill.

    sqFillIU {IU'} {IU'} l {IU'} {IU'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeU (l j) (subst-filler isU l tt j) k
                       k (i = i1) → decodeEncodeU (r j) (subst-filler isU r tt j) k
                       k (j = i0) → decodeEncodeU (u i) (subst-filler isU u tt i) k
                       k (j = i1) → decodeEncodeU (d i) (subst-filler isU d tt i) k)
              IU'

    sqFillIU {El' lu} {El' ld} l {El' ru} {El' rd} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeEl (l j) (subst-filler isEl l tt j) k
                       k (i = i1) → decodeEncodeEl (r j) (subst-filler isEl r tt j) k
                       k (j = i0) → decodeEncodeEl (u i) (subst-filler isEl u tt i) k
                       k (j = i1) → decodeEncodeEl (d i) (subst-filler isEl d tt i) k)
              (decodeEl (sqFillIUEl IU'
                 (λ j → encodeEl (l j) (subst-filler isEl l tt j)) (λ j → encodeEl (r j) (subst-filler isEl r tt j))
                 (λ i → encodeEl (u i) (subst-filler isEl u tt i)) (λ i → encodeEl (d i) (subst-filler isEl d tt i)) i j))

    sqFillIU {ℕ'} {ℕ'} l {ℕ'} {ℕ'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeℕ (l j) (subst-filler isℕ l tt j) k
                       k (i = i1) → decodeEncodeℕ (r j) (subst-filler isℕ r tt j) k
                       k (j = i0) → decodeEncodeℕ (u i) (subst-filler isℕ u tt i) k
                       k (j = i1) → decodeEncodeℕ (d i) (subst-filler isℕ d tt i) k)
              ℕ'

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Π' lu lub} {Π' ld ldb} l {Π' ru rub} {Π' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeΠ (l j) (subst-filler isΠ l tt j) k
                       k (i = i1) → decodeEncodeΠ (r j) (subst-filler isΠ r tt j) k
                       k (j = i0) → decodeEncodeΠ (u i) (subst-filler isΠ u tt i) k
                       k (j = i1) → decodeEncodeΠ (d i) (subst-filler isΠ d tt i) k)
              (decodeΠ sq)
      where sq = SqFillΣW IU El IU {lu} {lub} (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (λ j → encodeΠ (l j) (subst-filler isΠ l tt j)) (λ j → encodeΠ (r j) (subst-filler isΠ r tt j))
                   (λ i → encodeΠ (u i) (subst-filler isΠ u tt i)) (λ i → encodeΠ (d i) (subst-filler isΠ d tt i)) i j

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Σ' lu lub} {Σ' ld ldb} l {Σ' ru rub} {Σ' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodeΣ (l j) (subst-filler isΣ l tt j) k
                       k (i = i1) → decodeEncodeΣ (r j) (subst-filler isΣ r tt j) k
                       k (j = i0) → decodeEncodeΣ (u i) (subst-filler isΣ u tt i) k
                       k (j = i1) → decodeEncodeΣ (d i) (subst-filler isΣ d tt i) k)
              (decodeΣ sq)
      where sq = SqFillΣW IU El IU {lu} {lub} (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (λ j → encodeΣ (l j) (subst-filler isΣ l tt j)) (λ j → encodeΣ (r j) (subst-filler isΣ r tt j))
                   (λ i → encodeΣ (u i) (subst-filler isΣ u tt i)) (λ i → encodeΣ (d i) (subst-filler isΣ d tt i)) i j

    sqFillIU {⊥'} {⊥'} l {⊥'} {⊥'} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncode⊥ (l j) (subst-filler is⊥ l tt j) k
                       k (i = i1) → decodeEncode⊥ (r j) (subst-filler is⊥ r tt j) k
                       k (j = i0) → decodeEncode⊥ (u i) (subst-filler is⊥ u tt i) k
                       k (j = i1) → decodeEncode⊥ (d i) (subst-filler is⊥ d tt i) k)
              ⊥'

    -- componentwise, recursive calls on the corners lA and lB
    sqFillIU {lA ⊎' lB} {ldA ⊎' ldB} l {ruA ⊎' ruB} {rdA ⊎' rdB} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncode⊎ (l j) (subst-filler is⊎ l tt j) k
                       k (i = i1) → decodeEncode⊎ (r j) (subst-filler is⊎ r tt j) k
                       k (j = i0) → decodeEncode⊎ (u i) (subst-filler is⊎ u tt i) k
                       k (j = i1) → decodeEncode⊎ (d i) (subst-filler is⊎ d tt i) k)
              (sqFillIU {lA}
                 (λ j → encode⊎ (l j) (subst-filler is⊎ l tt j) .fst) (λ j → encode⊎ (r j) (subst-filler is⊎ r tt j) .fst)
                 (λ i → encode⊎ (u i) (subst-filler is⊎ u tt i) .fst) (λ i → encode⊎ (d i) (subst-filler is⊎ d tt i) .fst) i j
               ⊎' sqFillIU {lB}
                 (λ j → encode⊎ (l j) (subst-filler is⊎ l tt j) .snd) (λ j → encode⊎ (r j) (subst-filler is⊎ r tt j) .snd)
                 (λ i → encode⊎ (u i) (subst-filler is⊎ u tt i) .snd) (λ i → encode⊎ (d i) (subst-filler is⊎ d tt i) .snd) i j)

    -- the recursive call is on the corner luA k (see IU.agda)
    sqFillIU {PathP' luA lua0 lua1} {PathP' ldA lda0 lda1} l {PathP' ruA rua0 rua1} {PathP' rdA rda0 rda1} r u d i j
      = hcomp (λ where k (i = i0) → decodeEncodePathP (l j) (subst-filler isPathP l tt j) k
                       k (i = i1) → decodeEncodePathP (r j) (subst-filler isPathP r tt j) k
                       k (j = i0) → decodeEncodePathP (u i) (subst-filler isPathP u tt i) k
                       k (j = i1) → decodeEncodePathP (d i) (subst-filler isPathP d tt i) k)
              (decodePathP sq)
      where
        sqFillLine : SqFillFrom luA
        sqFillLine l' r' u' d' i j k = sqFillIU {luA k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

        sq = SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) {luA} {lua0 , lua1} sqFillLine
               (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
               (λ j → encodePathP (l j) (subst-filler isPathP l tt j)) (λ j → encodePathP (r j) (subst-filler isPathP r tt j))
               (λ i → encodePathP (u i) (subst-filler isPathP u tt i)) (λ i → encodePathP (d i) (subst-filler isPathP d tt i)) i j

    -- mismatched heads on an edge: subst gives ⊥
    sqFillIU {IU'} {(El' _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {ℕ'} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {⊥'} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {IU'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isU l tt)
    sqFillIU {(El' _)} {IU'} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {ℕ'} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {⊥'} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {(El' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isEl l tt)
    sqFillIU {ℕ'} {IU'} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(El' _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {⊥'} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {ℕ'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isℕ l tt)
    sqFillIU {(Π' _ _)} {IU'} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(El' _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {ℕ'} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {⊥'} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Π' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isΠ l tt)
    sqFillIU {(Σ' _ _)} {IU'} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(El' _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {ℕ'} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {⊥'} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {(Σ' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst isΣ l tt)
    sqFillIU {⊥'} {IU'} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(El' _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {ℕ'} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(Π' _ _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {⊥'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst is⊥ l tt)
    sqFillIU {(_ ⊎' _)} {IU'} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(El' _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {ℕ'} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {⊥'} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(_ ⊎' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (subst is⊎ l tt)
    sqFillIU {(PathP' _ _ _)} {IU'} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(El' _)} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {ℕ'} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {⊥'} l _ _ _ = ⊥-elim (subst isPathP l tt)
    sqFillIU {(PathP' _ _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (subst isPathP l tt)

    sqFillIU _ {IU'} {(El' _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {ℕ'} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(Π' _ _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(Σ' _ _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {⊥'} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {IU'} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isU r tt)
    sqFillIU _ {(El' _)} {IU'} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {ℕ'} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(Π' _ _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {⊥'} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {(El' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isEl r tt)
    sqFillIU _ {ℕ'} {IU'} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(El' _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(Π' _ _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(Σ' _ _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {⊥'} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {ℕ'} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isℕ r tt)
    sqFillIU _ {(Π' _ _)} {IU'} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(El' _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {ℕ'} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {⊥'} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Π' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isΠ r tt)
    sqFillIU _ {(Σ' _ _)} {IU'} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(El' _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {ℕ'} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(Π' _ _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {⊥'} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {(Σ' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst isΣ r tt)
    sqFillIU _ {⊥'} {IU'} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(El' _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {ℕ'} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(Π' _ _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(Σ' _ _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(_ ⊎' _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {⊥'} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst is⊥ r tt)
    sqFillIU _ {(_ ⊎' _)} {IU'} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(El' _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {ℕ'} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(Π' _ _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {⊥'} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(_ ⊎' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (subst is⊎ r tt)
    sqFillIU _ {(PathP' _ _ _)} {IU'} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(El' _)} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {ℕ'} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(Π' _ _)} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {⊥'} r _ _ = ⊥-elim (subst isPathP r tt)
    sqFillIU _ {(PathP' _ _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (subst isPathP r tt)

    sqFillIU {IU'} _ {(El' _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {ℕ'} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {⊥'} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {IU'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isU u tt)
    sqFillIU {(El' _)} _ {IU'} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {ℕ'} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {⊥'} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {(El' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isEl u tt)
    sqFillIU {ℕ'} _ {IU'} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(El' _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {⊥'} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {ℕ'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isℕ u tt)
    sqFillIU {(Π' _ _)} _ {IU'} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(El' _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {ℕ'} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {⊥'} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Π' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isΠ u tt)
    sqFillIU {(Σ' _ _)} _ {IU'} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(El' _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {ℕ'} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {⊥'} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {(Σ' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst isΣ u tt)
    sqFillIU {⊥'} _ {IU'} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(El' _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {ℕ'} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(Π' _ _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {⊥'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst is⊥ u tt)
    sqFillIU {(_ ⊎' _)} _ {IU'} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(El' _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {ℕ'} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {⊥'} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(_ ⊎' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (subst is⊎ u tt)
    sqFillIU {(PathP' _ _ _)} _ {IU'} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(El' _)} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {ℕ'} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {⊥'} _ u _ = ⊥-elim (subst isPathP u tt)
    sqFillIU {(PathP' _ _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (subst isPathP u tt)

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

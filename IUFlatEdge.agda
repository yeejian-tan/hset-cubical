{-# OPTIONS --cubical=no-glue #-}
open import Agda.Primitive renaming (Set to Type)
open import Helper
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Sigma
open import SqFillDef
open import SqFillWGeneral using (SqFillΣW)
open import SqFillSigma using (SqFillΣFrom; SqFillSigma)
open import SqFillCoproduct using (SqFillCoproduct) renaming (_+_ to _⊎_)

-- The *edge rules*.  IUFlat.agda builds sqFillIU from the encode-decode
-- method: encodeIU and decodeEncodeIU are J, which computes only on refl.  So on
-- an edge that is a line of a head, e.g.  λ j → Π' (A j) (B j),  the arguments
-- handed to the recursive call are the filler of  refl ∙ (A , B),  not (A , B),
-- and the walls of the outer hcomp are not constant (obstruction (c) in the
-- experiment files).
--
-- Here the case split on the corners stays the same, but no J is used:
--   * encode reads the arguments off each point of the edge (argsΠ … (p j));
--     on  λ j → Π' (A j) (B j)  this is  λ j → (A j , B j)  judgmentally;
--   * decodeEncode is η for codes at each point (eta), with the head carried
--     along the edge by a transport in  sameHead x  (headAt);
--     on a line of the head it is refl, so the walls are constant;
--   * mismatched heads are refuted by the same transport (noConf).
-- On a neutral edge, headAt and so the walls are stuck, as the J's were.
--
-- The tower is that of IUFlat.agda: two levels, no data-type parameters,
-- every code at both levels (L0 over the empty universe).
module IUFlatEdge where
  Fam : Type₁
  Fam = Σ Type (λ A → A → Type)

  -- level 0: previous universe is empty (as IUEl zero in IU.agda)
  module L0 where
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

    Tel : Type
    Tel = Σ IU (λ X → El X → IU)

    -- the arguments of PathP'
    PathPArgs : Type
    PathPArgs = Σ (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1)))

    ----------------------------------------------------------------------
    -- The edge rules: no encode-decode by J.  The arguments of an edge are
    -- read off pointwise, and decodeEncode is η for codes, pointwise.
    ----------------------------------------------------------------------

    -- same head: the only thing the edge rules need to know about the points of a path
    sameHead : IU → IU → Type
    sameHead IU' IU' = ⊤
    sameHead (El' _) (El' _) = ⊤
    sameHead ℕ' ℕ' = ⊤
    sameHead (Π' _ _) (Π' _ _) = ⊤
    sameHead (Σ' _ _) (Σ' _ _) = ⊤
    sameHead ⊥' ⊥' = ⊤
    sameHead (_ ⊎' _) (_ ⊎' _) = ⊤
    sameHead (PathP' _ _ _) (PathP' _ _ _) = ⊤
    sameHead _ _ = ⊥

    -- the head of x, carried along a path out of x (a transport in sameHead x, not J)
    headAt : ∀ {x y} → sameHead x x → (p : x ≡ y) (j : I) → sameHead x (p j)
    headAt {x} s p j = transp (λ t → sameHead x (p (j ∧ t))) i0 s

    -- different heads at the two ends of a path
    noConf : ∀ {x y} → sameHead x x → x ≡ y → sameHead x y
    noConf s p = headAt s p i1

    -- the arguments of z, read off with a given head; the default (the start
    -- corner's arguments) off that head, where η below is absurd anyway
    argEl : IUPrev → IU → IUPrev
    argEl _ (El' A) = A
    argEl a _ = a

    argsΠ : Tel → IU → Tel
    argsΠ _ (Π' A B) = A , B
    argsΠ t _ = t

    argsΣ : Tel → IU → Tel
    argsΣ _ (Σ' A B) = A , B
    argsΣ t _ = t

    argsSum : Σ IU (λ _ → IU) → IU → Σ IU (λ _ → IU)
    argsSum _ (A ⊎' B) = A , B
    argsSum t _ = t

    argsPathP : PathPArgs → IU → PathPArgs
    argsPathP _ (PathP' A a0 a1) = A , (a0 , a1)
    argsPathP t _ = t

    -- z rebuilt with the head of x from the arguments read off z
    rebuild : IU → IU → IU
    rebuild IU' _ = IU'
    rebuild (El' A) z = El' (argEl A z)
    rebuild ℕ' _ = ℕ'
    rebuild (Π' A B) z = Π' (argsΠ (A , B) z .fst) (argsΠ (A , B) z .snd)
    rebuild (Σ' A B) z = Σ' (argsΣ (A , B) z .fst) (argsΣ (A , B) z .snd)
    rebuild ⊥' _ = ⊥'
    rebuild (A ⊎' B) z = argsSum (A , B) z .fst ⊎' argsSum (A , B) z .snd
    rebuild (PathP' A a0 a1) z = PathP' (argsPathP (A , (a0 , a1)) z .fst)
                                        (argsPathP (A , (a0 , a1)) z .snd .fst)
                                        (argsPathP (A , (a0 , a1)) z .snd .snd)

    -- η for codes: on the head of x, rebuilding is the identity
    eta : (x z : IU) → sameHead x z → rebuild x z ≡ z
    eta IU' IU' _ = refl
    eta (El' _) (El' _) _ = refl
    eta ℕ' ℕ' _ = refl
    eta (Π' _ _) (Π' _ _) _ = refl
    eta (Σ' _ _) (Σ' _ _) _ = refl
    eta ⊥' ⊥' _ = refl
    eta (_ ⊎' _) (_ ⊎' _) _ = refl
    eta (PathP' _ _ _) (PathP' _ _ _) _ = refl
    eta IU' (El' _) ()
    eta IU' ℕ' ()
    eta IU' (Π' _ _) ()
    eta IU' (Σ' _ _) ()
    eta IU' ⊥' ()
    eta IU' (_ ⊎' _) ()
    eta IU' (PathP' _ _ _) ()
    eta (El' _) IU' ()
    eta (El' _) ℕ' ()
    eta (El' _) (Π' _ _) ()
    eta (El' _) (Σ' _ _) ()
    eta (El' _) ⊥' ()
    eta (El' _) (_ ⊎' _) ()
    eta (El' _) (PathP' _ _ _) ()
    eta ℕ' IU' ()
    eta ℕ' (El' _) ()
    eta ℕ' (Π' _ _) ()
    eta ℕ' (Σ' _ _) ()
    eta ℕ' ⊥' ()
    eta ℕ' (_ ⊎' _) ()
    eta ℕ' (PathP' _ _ _) ()
    eta (Π' _ _) IU' ()
    eta (Π' _ _) (El' _) ()
    eta (Π' _ _) ℕ' ()
    eta (Π' _ _) (Σ' _ _) ()
    eta (Π' _ _) ⊥' ()
    eta (Π' _ _) (_ ⊎' _) ()
    eta (Π' _ _) (PathP' _ _ _) ()
    eta (Σ' _ _) IU' ()
    eta (Σ' _ _) (El' _) ()
    eta (Σ' _ _) ℕ' ()
    eta (Σ' _ _) (Π' _ _) ()
    eta (Σ' _ _) ⊥' ()
    eta (Σ' _ _) (_ ⊎' _) ()
    eta (Σ' _ _) (PathP' _ _ _) ()
    eta ⊥' IU' ()
    eta ⊥' (El' _) ()
    eta ⊥' ℕ' ()
    eta ⊥' (Π' _ _) ()
    eta ⊥' (Σ' _ _) ()
    eta ⊥' (_ ⊎' _) ()
    eta ⊥' (PathP' _ _ _) ()
    eta (_ ⊎' _) IU' ()
    eta (_ ⊎' _) (El' _) ()
    eta (_ ⊎' _) ℕ' ()
    eta (_ ⊎' _) (Π' _ _) ()
    eta (_ ⊎' _) (Σ' _ _) ()
    eta (_ ⊎' _) ⊥' ()
    eta (_ ⊎' _) (PathP' _ _ _) ()
    eta (PathP' _ _ _) IU' ()
    eta (PathP' _ _ _) (El' _) ()
    eta (PathP' _ _ _) ℕ' ()
    eta (PathP' _ _ _) (Π' _ _) ()
    eta (PathP' _ _ _) (Σ' _ _) ()
    eta (PathP' _ _ _) ⊥' ()
    eta (PathP' _ _ _) (_ ⊎' _) ()

    -- encode: the arguments of an edge, pointwise
    encEl : ∀ {A A'} → El' A ≡ El' A' → A ≡ A'
    encEl {A} p j = argEl A (p j)

    encΠ : ∀ {A B A' B'} → Π' A B ≡ Π' A' B' → _≡_ {A = Tel} (A , B) (A' , B')
    encΠ {A} {B} p j = argsΠ (A , B) (p j)

    encΣ : ∀ {A B A' B'} → Σ' A B ≡ Σ' A' B' → _≡_ {A = Tel} (A , B) (A' , B')
    encΣ {A} {B} p j = argsΣ (A , B) (p j)

    encSum : ∀ {A B A' B'} → A ⊎' B ≡ A' ⊎' B' → Σ (A ≡ A') (λ _ → B ≡ B')
    encSum {A} {B} p = (λ j → argsSum (A , B) (p j) .fst) , (λ j → argsSum (A , B) (p j) .snd)

    encPathP : ∀ {A a0 a1 A' a0' a1'} → PathP' A a0 a1 ≡ PathP' A' a0' a1'
             → _≡_ {A = PathPArgs} (A , (a0 , a1)) (A' , (a0' , a1'))
    encPathP {A} {a0} {a1} p j = argsPathP (A , (a0 , a1)) (p j)

    -- decodeEncode: the wall from the rebuilt edge (k = i0) to the edge (k = i1),
    -- η at each point.  On an edge that is a line of the head, it is constant.
    wall : ∀ {x y} → sameHead x x → (p : x ≡ y) → I → I → IU
    wall {x} s p k j = eta x (p j) (headAt s p j) k

    sqFillIU : SqFill IU             -- this shows the universe itself has sqfill
    sqFillIUEl : ∀ x → SqFill (El x) -- this shows every type has sqfill.

    sqFillIU {IU'} {IU'} l {IU'} {IU'} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              IU'

    sqFillIU {El' lu} {El' ld} l {El' ru} {El' rd} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (El' (sqFillIUEl IU' (encEl l) (encEl r) (encEl u) (encEl d) i j))

    sqFillIU {ℕ'} {ℕ'} l {ℕ'} {ℕ'} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              ℕ'

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Π' lu lub} {Π' ld ldb} l {Π' ru rub} {Π' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (Π' (sq .fst) (sq .snd))
      where sq = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (encΠ l) (encΠ r) (encΠ u) (encΠ d) i j

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Σ' lu lub} {Σ' ld ldb} l {Σ' ru rub} {Σ' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (Σ' (sq .fst) (sq .snd))
      where sq = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (encΣ l) (encΣ r) (encΣ u) (encΣ d) i j

    sqFillIU {⊥'} {⊥'} l {⊥'} {⊥'} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              ⊥'

    sqFillIU {lA ⊎' lB} {ldA ⊎' ldB} l {ruA ⊎' ruB} {rdA ⊎' rdB} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (sqFillIU {lA} (encSum l .fst) (encSum r .fst) (encSum u .fst) (encSum d .fst) i j
               ⊎' sqFillIU {lB} (encSum l .snd) (encSum r .snd) (encSum u .snd) (encSum d .snd) i j)

    sqFillIU {PathP' luA lua0 lua1} {PathP' ldA lda0 lda1} l {PathP' ruA rua0 rua1} {PathP' rdA rda0 rda1} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (PathP' (sq .fst) (sq .snd .fst) (sq .snd .snd))
      where
        sqFillLine : SqFillFrom luA
        sqFillLine l' r' u' d' i j k = sqFillIU {luA k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

        sq = SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) sqFillLine
               (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
               (encPathP l) (encPathP r) (encPathP u) (encPathP d) i j

    -- mismatched heads on an edge: noConf gives ⊥
    sqFillIU {IU'} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)

    sqFillIU _ {IU'} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)

    sqFillIU {IU'} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)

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

    Tel : Type
    Tel = Σ IU (λ X → El X → IU)

    -- the arguments of PathP'
    PathPArgs : Type
    PathPArgs = Σ (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1)))

    ----------------------------------------------------------------------
    -- The edge rules: no encode-decode by J.  The arguments of an edge are
    -- read off pointwise, and decodeEncode is η for codes, pointwise.
    ----------------------------------------------------------------------

    -- same head: the only thing the edge rules need to know about the points of a path
    sameHead : IU → IU → Type
    sameHead IU' IU' = ⊤
    sameHead (El' _) (El' _) = ⊤
    sameHead ℕ' ℕ' = ⊤
    sameHead (Π' _ _) (Π' _ _) = ⊤
    sameHead (Σ' _ _) (Σ' _ _) = ⊤
    sameHead ⊥' ⊥' = ⊤
    sameHead (_ ⊎' _) (_ ⊎' _) = ⊤
    sameHead (PathP' _ _ _) (PathP' _ _ _) = ⊤
    sameHead _ _ = ⊥

    -- the head of x, carried along a path out of x (a transport in sameHead x, not J)
    headAt : ∀ {x y} → sameHead x x → (p : x ≡ y) (j : I) → sameHead x (p j)
    headAt {x} s p j = transp (λ t → sameHead x (p (j ∧ t))) i0 s

    -- different heads at the two ends of a path
    noConf : ∀ {x y} → sameHead x x → x ≡ y → sameHead x y
    noConf s p = headAt s p i1

    -- the arguments of z, read off with a given head; the default (the start
    -- corner's arguments) off that head, where η below is absurd anyway
    argEl : IUPrev → IU → IUPrev
    argEl _ (El' A) = A
    argEl a _ = a

    argsΠ : Tel → IU → Tel
    argsΠ _ (Π' A B) = A , B
    argsΠ t _ = t

    argsΣ : Tel → IU → Tel
    argsΣ _ (Σ' A B) = A , B
    argsΣ t _ = t

    argsSum : Σ IU (λ _ → IU) → IU → Σ IU (λ _ → IU)
    argsSum _ (A ⊎' B) = A , B
    argsSum t _ = t

    argsPathP : PathPArgs → IU → PathPArgs
    argsPathP _ (PathP' A a0 a1) = A , (a0 , a1)
    argsPathP t _ = t

    -- z rebuilt with the head of x from the arguments read off z
    rebuild : IU → IU → IU
    rebuild IU' _ = IU'
    rebuild (El' A) z = El' (argEl A z)
    rebuild ℕ' _ = ℕ'
    rebuild (Π' A B) z = Π' (argsΠ (A , B) z .fst) (argsΠ (A , B) z .snd)
    rebuild (Σ' A B) z = Σ' (argsΣ (A , B) z .fst) (argsΣ (A , B) z .snd)
    rebuild ⊥' _ = ⊥'
    rebuild (A ⊎' B) z = argsSum (A , B) z .fst ⊎' argsSum (A , B) z .snd
    rebuild (PathP' A a0 a1) z = PathP' (argsPathP (A , (a0 , a1)) z .fst)
                                        (argsPathP (A , (a0 , a1)) z .snd .fst)
                                        (argsPathP (A , (a0 , a1)) z .snd .snd)

    -- η for codes: on the head of x, rebuilding is the identity
    eta : (x z : IU) → sameHead x z → rebuild x z ≡ z
    eta IU' IU' _ = refl
    eta (El' _) (El' _) _ = refl
    eta ℕ' ℕ' _ = refl
    eta (Π' _ _) (Π' _ _) _ = refl
    eta (Σ' _ _) (Σ' _ _) _ = refl
    eta ⊥' ⊥' _ = refl
    eta (_ ⊎' _) (_ ⊎' _) _ = refl
    eta (PathP' _ _ _) (PathP' _ _ _) _ = refl
    eta IU' (El' _) ()
    eta IU' ℕ' ()
    eta IU' (Π' _ _) ()
    eta IU' (Σ' _ _) ()
    eta IU' ⊥' ()
    eta IU' (_ ⊎' _) ()
    eta IU' (PathP' _ _ _) ()
    eta (El' _) IU' ()
    eta (El' _) ℕ' ()
    eta (El' _) (Π' _ _) ()
    eta (El' _) (Σ' _ _) ()
    eta (El' _) ⊥' ()
    eta (El' _) (_ ⊎' _) ()
    eta (El' _) (PathP' _ _ _) ()
    eta ℕ' IU' ()
    eta ℕ' (El' _) ()
    eta ℕ' (Π' _ _) ()
    eta ℕ' (Σ' _ _) ()
    eta ℕ' ⊥' ()
    eta ℕ' (_ ⊎' _) ()
    eta ℕ' (PathP' _ _ _) ()
    eta (Π' _ _) IU' ()
    eta (Π' _ _) (El' _) ()
    eta (Π' _ _) ℕ' ()
    eta (Π' _ _) (Σ' _ _) ()
    eta (Π' _ _) ⊥' ()
    eta (Π' _ _) (_ ⊎' _) ()
    eta (Π' _ _) (PathP' _ _ _) ()
    eta (Σ' _ _) IU' ()
    eta (Σ' _ _) (El' _) ()
    eta (Σ' _ _) ℕ' ()
    eta (Σ' _ _) (Π' _ _) ()
    eta (Σ' _ _) ⊥' ()
    eta (Σ' _ _) (_ ⊎' _) ()
    eta (Σ' _ _) (PathP' _ _ _) ()
    eta ⊥' IU' ()
    eta ⊥' (El' _) ()
    eta ⊥' ℕ' ()
    eta ⊥' (Π' _ _) ()
    eta ⊥' (Σ' _ _) ()
    eta ⊥' (_ ⊎' _) ()
    eta ⊥' (PathP' _ _ _) ()
    eta (_ ⊎' _) IU' ()
    eta (_ ⊎' _) (El' _) ()
    eta (_ ⊎' _) ℕ' ()
    eta (_ ⊎' _) (Π' _ _) ()
    eta (_ ⊎' _) (Σ' _ _) ()
    eta (_ ⊎' _) ⊥' ()
    eta (_ ⊎' _) (PathP' _ _ _) ()
    eta (PathP' _ _ _) IU' ()
    eta (PathP' _ _ _) (El' _) ()
    eta (PathP' _ _ _) ℕ' ()
    eta (PathP' _ _ _) (Π' _ _) ()
    eta (PathP' _ _ _) (Σ' _ _) ()
    eta (PathP' _ _ _) ⊥' ()
    eta (PathP' _ _ _) (_ ⊎' _) ()

    -- encode: the arguments of an edge, pointwise
    encEl : ∀ {A A'} → El' A ≡ El' A' → A ≡ A'
    encEl {A} p j = argEl A (p j)

    encΠ : ∀ {A B A' B'} → Π' A B ≡ Π' A' B' → _≡_ {A = Tel} (A , B) (A' , B')
    encΠ {A} {B} p j = argsΠ (A , B) (p j)

    encΣ : ∀ {A B A' B'} → Σ' A B ≡ Σ' A' B' → _≡_ {A = Tel} (A , B) (A' , B')
    encΣ {A} {B} p j = argsΣ (A , B) (p j)

    encSum : ∀ {A B A' B'} → A ⊎' B ≡ A' ⊎' B' → Σ (A ≡ A') (λ _ → B ≡ B')
    encSum {A} {B} p = (λ j → argsSum (A , B) (p j) .fst) , (λ j → argsSum (A , B) (p j) .snd)

    encPathP : ∀ {A a0 a1 A' a0' a1'} → PathP' A a0 a1 ≡ PathP' A' a0' a1'
             → _≡_ {A = PathPArgs} (A , (a0 , a1)) (A' , (a0' , a1'))
    encPathP {A} {a0} {a1} p j = argsPathP (A , (a0 , a1)) (p j)

    -- decodeEncode: the wall from the rebuilt edge (k = i0) to the edge (k = i1),
    -- η at each point.  On an edge that is a line of the head, it is constant.
    wall : ∀ {x y} → sameHead x x → (p : x ≡ y) → I → I → IU
    wall {x} s p k j = eta x (p j) (headAt s p j) k

    sqFillIU : SqFill IU             -- this shows the universe itself has sqfill
    sqFillIUEl : ∀ x → SqFill (El x) -- this shows every type has sqfill.

    sqFillIU {IU'} {IU'} l {IU'} {IU'} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              IU'

    sqFillIU {El' lu} {El' ld} l {El' ru} {El' rd} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (El' (sqFillIUEl IU' (encEl l) (encEl r) (encEl u) (encEl d) i j))

    sqFillIU {ℕ'} {ℕ'} l {ℕ'} {ℕ'} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              ℕ'

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Π' lu lub} {Π' ld ldb} l {Π' ru rub} {Π' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (Π' (sq .fst) (sq .snd))
      where sq = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (encΠ l) (encΠ r) (encΠ u) (encΠ d) i j

    -- the recursive calls are on the corner lu and on lub x: structurally smaller
    sqFillIU {Σ' lu lub} {Σ' ld ldb} l {Σ' ru rub} {Σ' rd rdb} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (Σ' (sq .fst) (sq .snd))
      where sq = SqFillΣW IU El IU (sqFillIU {lu}) (λ x → sqFillIU {lub x})
                   (encΣ l) (encΣ r) (encΣ u) (encΣ d) i j

    sqFillIU {⊥'} {⊥'} l {⊥'} {⊥'} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              ⊥'

    sqFillIU {lA ⊎' lB} {ldA ⊎' ldB} l {ruA ⊎' ruB} {rdA ⊎' rdB} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (sqFillIU {lA} (encSum l .fst) (encSum r .fst) (encSum u .fst) (encSum d .fst) i j
               ⊎' sqFillIU {lB} (encSum l .snd) (encSum r .snd) (encSum u .snd) (encSum d .snd) i j)

    sqFillIU {PathP' luA lua0 lua1} {PathP' ldA lda0 lda1} l {PathP' ruA rua0 rua1} {PathP' rdA rda0 rda1} r u d i j
      = hcomp (λ where k (i = i0) → wall tt l k j
                       k (i = i1) → wall tt r k j
                       k (j = i0) → wall tt u k i
                       k (j = i1) → wall tt d k i)
              (PathP' (sq .fst) (sq .snd .fst) (sq .snd .snd))
      where
        sqFillLine : SqFillFrom luA
        sqFillLine l' r' u' d' i j k = sqFillIU {luA k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

        sq = SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) sqFillLine
               (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
               (encPathP l) (encPathP r) (encPathP u) (encPathP d) i j

    -- mismatched heads on an edge: noConf gives ⊥
    sqFillIU {IU'} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {IU'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(El' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {ℕ'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Π' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(Σ' _ _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {⊥'} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(_ ⊎' _)} {(PathP' _ _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {IU'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(El' _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {ℕ'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(Π' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(Σ' _ _)} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {⊥'} l _ _ _ = ⊥-elim (noConf tt l)
    sqFillIU {(PathP' _ _ _)} {(_ ⊎' _)} l _ _ _ = ⊥-elim (noConf tt l)

    sqFillIU _ {IU'} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {IU'} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(El' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {ℕ'} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Π' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(Σ' _ _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {⊥'} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(_ ⊎' _)} {(PathP' _ _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {IU'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(El' _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {ℕ'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(Π' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(Σ' _ _)} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {⊥'} r _ _ = ⊥-elim (noConf tt r)
    sqFillIU _ {(PathP' _ _ _)} {(_ ⊎' _)} r _ _ = ⊥-elim (noConf tt r)

    sqFillIU {IU'} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {IU'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(El' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {ℕ'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Π' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(Σ' _ _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {⊥'} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(_ ⊎' _)} _ {(PathP' _ _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {IU'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(El' _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {ℕ'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(Π' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(Σ' _ _)} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {⊥'} _ u _ = ⊥-elim (noConf tt u)
    sqFillIU {(PathP' _ _ _)} _ {(_ ⊎' _)} _ u _ = ⊥-elim (noConf tt u)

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

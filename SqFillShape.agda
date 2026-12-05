{-# OPTIONS --cubical=no-glue #-}

-- Experiment 6 (as in IUShape.agda) for the data types: the filler on
-- squares whose edges are lines of one constructor
--
-- Run on the edge-rule fillers (per-constructor encodeC / decodeEncodeC,
-- no J).  For every constructor C of Bool, Nat, Maybe, _+_, List and W,
-- over variables: the four edges are lines of C, λ j → C (args j), with
-- arbitrary corners and argument lines.  Is the filler C-headed (head),
-- and is it exactly one hcomp over a constant open box (the edges
-- themselves, constant in k) around the naive filler C (…), the filler of
-- the argument square (shape)?  The naive filler is what the C clause
-- uses on the argument square: sqA / sqB for just, inl, inr and the head
-- of _∷_, the recursive call for suc and the tail of _∷_, SqFillΣW for
-- sup-W.  Nullary constructors have only refl as lines.
--
-- Result: as for IU.  Every head and shape check holds judgmentally; the
-- control fails, and what is left is the one hcomp, pushed into the
-- constructor, with  transp (λ _ → A)  around the element filler:
-- obstructions (t) and (a) of IUShape.agda / Archive/IUExperiments.agda.
--   (t) transp along a constant line is the identity only on a closed,
--       parameterless type: stuck on the neutral type A.
--   (a) no constant-system rule for hcomp at a neutral base.
-- The element types A, B, S, P and their fillers are postulated, so sqA …
-- is neutral.  A check that passes is live code; a check that fails is
-- commented out, followed by the residual Agda reported (✗).  Checked with
-- agda-cubical-uip-dev (2.9.0-a081e3f).

open import Helper
open import SqFillDef
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import SqFillBool
open import SqFillNat
open import SqFillMaybe
open import SqFillCoproduct
open import SqFillList
open import SqFillW
open import SqFillWGeneral using (SqFillΣW)

module SqFillShape where
  postulate
    A B : Type
    sqA : SqFill A
    sqB : SqFill B
    S   : Type
    P   : S → Type
    sqS : SqFill S

  sqN : SqFill Nat
  sqN = SqFillNat

  sqM : SqFill (Maybe A)
  sqM = SqFillMaybe A sqA

  sqC : SqFill (A + B)
  sqC = SqFillCoproduct A sqA B sqB

  sqL : SqFill (List A)
  sqL = SqFillList A sqA

  sqW : SqFill (W S P)
  sqW = SqFillW S P sqS

  -- the head constructor

  isTrue : Bool → Type
  isTrue true  = ⊤
  isTrue false = ⊥

  isFalse : Bool → Type
  isFalse true  = ⊥
  isFalse false = ⊤

  isZero : Nat → Type
  isZero zero    = ⊤
  isZero (suc _) = ⊥

  isSuc : Nat → Type
  isSuc zero    = ⊥
  isSuc (suc _) = ⊤

  isNothing : Maybe A → Type
  isNothing nothing  = ⊤
  isNothing (just _) = ⊥

  isJust : Maybe A → Type
  isJust nothing  = ⊥
  isJust (just _) = ⊤

  isInl : A + B → Type
  isInl (inl _) = ⊤
  isInl (inr _) = ⊥

  isInr : A + B → Type
  isInr (inl _) = ⊥
  isInr (inr _) = ⊤

  isNil : List A → Type
  isNil []      = ⊤
  isNil (_ ∷ _) = ⊥

  isCons : List A → Type
  isCons []      = ⊥
  isCons (_ ∷ _) = ⊤

  isSup : W S P → Type
  isSup (sup-W _ _) = ⊤

  -- Bool: true, false

  exp6-true-head : (i j : I) → isTrue (SqFillBool {true} refl refl refl refl i j)
  exp6-true-head i j = tt

  exp6-true-shape : (i j : I)
    → SqFillBool {true} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → true ; (i = i1) → true ; (j = i0) → true ; (j = i1) → true })
            true
  exp6-true-shape i j = refl

  exp6-false-head : (i j : I) → isFalse (SqFillBool {false} refl refl refl refl i j)
  exp6-false-head i j = tt

  exp6-false-shape : (i j : I)
    → SqFillBool {false} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → false ; (i = i1) → false ; (j = i0) → false ; (j = i1) → false })
            false
  exp6-false-shape i j = refl

  -- Nat: zero, suc

  exp6-zero-head : (i j : I) → isZero (sqN {zero} refl refl refl refl i j)
  exp6-zero-head i j = tt

  exp6-zero-shape : (i j : I)
    → sqN {zero} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → zero ; (i = i1) → zero ; (j = i0) → zero ; (j = i1) → zero })
            zero
  exp6-zero-shape i j = refl

  exp6-suc-head : {n₀₀ n₀₁ n₁₀ n₁₁ : Nat}
    → (nl : n₀₀ ≡ n₀₁) (nr : n₁₀ ≡ n₁₁) (nu : n₀₀ ≡ n₁₀) (nd : n₀₁ ≡ n₁₁)
    → (i j : I)
    → isSuc (sqN (λ j → suc (nl j)) (λ j → suc (nr j)) (λ i → suc (nu i)) (λ i → suc (nd i)) i j)
  exp6-suc-head nl nr nu nd i j = tt

  exp6-suc-shape : {n₀₀ n₀₁ n₁₀ n₁₁ : Nat}
    → (nl : n₀₀ ≡ n₀₁) (nr : n₁₀ ≡ n₁₁) (nu : n₀₀ ≡ n₁₀) (nd : n₀₁ ≡ n₁₁)
    → (i j : I)
    → sqN (λ j → suc (nl j)) (λ j → suc (nr j)) (λ i → suc (nu i)) (λ i → suc (nd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → suc (nl j) ; (i = i1) → suc (nr j) ; (j = i0) → suc (nu i) ; (j = i1) → suc (nd i) })
            (suc (sqN nl nr nu nd i j))
  exp6-suc-shape nl nr nu nd i j = refl

  -- Maybe: nothing, just

  exp6-nothing-head : (i j : I) → isNothing (sqM {nothing} refl refl refl refl i j)
  exp6-nothing-head i j = tt

  exp6-nothing-shape : (i j : I)
    → sqM {nothing} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → nothing ; (i = i1) → nothing ; (j = i0) → nothing ; (j = i1) → nothing })
            nothing
  exp6-nothing-shape i j = refl

  exp6-just-head : {x₀₀ x₀₁ x₁₀ x₁₁ : A}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → isJust (sqM (λ j → just (xl j)) (λ j → just (xr j)) (λ i → just (xu i)) (λ i → just (xd i)) i j)
  exp6-just-head xl xr xu xd i j = tt

  exp6-just-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : A}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → sqM (λ j → just (xl j)) (λ j → just (xr j)) (λ i → just (xu i)) (λ i → just (xd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → just (xl j) ; (i = i1) → just (xr j) ; (j = i0) → just (xu i) ; (j = i1) → just (xd i) })
            (just (sqA xl xr xu xd i j))
  exp6-just-shape xl xr xu xd i j = refl

  -- _+_: inl, inr

  exp6-inl-head : {x₀₀ x₀₁ x₁₀ x₁₁ : A}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → isInl (sqC (λ j → inl (xl j)) (λ j → inl (xr j)) (λ i → inl (xu i)) (λ i → inl (xd i)) i j)
  exp6-inl-head xl xr xu xd i j = tt

  exp6-inl-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : A}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → sqC (λ j → inl (xl j)) (λ j → inl (xr j)) (λ i → inl (xu i)) (λ i → inl (xd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → inl (xl j) ; (i = i1) → inl (xr j) ; (j = i0) → inl (xu i) ; (j = i1) → inl (xd i) })
            (inl (sqA xl xr xu xd i j))
  exp6-inl-shape xl xr xu xd i j = refl

  exp6-inr-head : {x₀₀ x₀₁ x₁₀ x₁₁ : B}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → isInr (sqC (λ j → inr (xl j)) (λ j → inr (xr j)) (λ i → inr (xu i)) (λ i → inr (xd i)) i j)
  exp6-inr-head xl xr xu xd i j = tt

  exp6-inr-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : B}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → sqC (λ j → inr (xl j)) (λ j → inr (xr j)) (λ i → inr (xu i)) (λ i → inr (xd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → inr (xl j) ; (i = i1) → inr (xr j) ; (j = i0) → inr (xu i) ; (j = i1) → inr (xd i) })
            (inr (sqB xl xr xu xd i j))
  exp6-inr-shape xl xr xu xd i j = refl

  -- List: [], _∷_

  exp6-nil-head : (i j : I) → isNil (sqL {[]} refl refl refl refl i j)
  exp6-nil-head i j = tt

  exp6-nil-shape : (i j : I)
    → sqL {[]} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → [] ; (i = i1) → [] ; (j = i0) → [] ; (j = i1) → [] })
            []
  exp6-nil-shape i j = refl

  exp6-cons-head : {x₀₀ x₀₁ x₁₀ x₁₁ : A} {ys₀₀ ys₀₁ ys₁₀ ys₁₁ : List A}
    → (xl : x₀₀ ≡ x₀₁) (yl : ys₀₀ ≡ ys₀₁) (xr : x₁₀ ≡ x₁₁) (yr : ys₁₀ ≡ ys₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : ys₀₀ ≡ ys₁₀) (xd : x₀₁ ≡ x₁₁) (yd : ys₀₁ ≡ ys₁₁)
    → (i j : I)
    → isCons (sqL (λ j → xl j ∷ yl j) (λ j → xr j ∷ yr j) (λ i → xu i ∷ yu i) (λ i → xd i ∷ yd i) i j)
  exp6-cons-head xl yl xr yr xu yu xd yd i j = tt

  exp6-cons-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : A} {ys₀₀ ys₀₁ ys₁₀ ys₁₁ : List A}
    → (xl : x₀₀ ≡ x₀₁) (yl : ys₀₀ ≡ ys₀₁) (xr : x₁₀ ≡ x₁₁) (yr : ys₁₀ ≡ ys₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : ys₀₀ ≡ ys₁₀) (xd : x₀₁ ≡ x₁₁) (yd : ys₀₁ ≡ ys₁₁)
    → (i j : I)
    → sqL (λ j → xl j ∷ yl j) (λ j → xr j ∷ yr j) (λ i → xu i ∷ yu i) (λ i → xd i ∷ yd i) i j
    ≡ hcomp (λ k → λ { (i = i0) → xl j ∷ yl j ; (i = i1) → xr j ∷ yr j ; (j = i0) → xu i ∷ yu i ; (j = i1) → xd i ∷ yd i })
            (sqA xl xr xu xd i j ∷ sqL yl yr yu yd i j)
  exp6-cons-shape xl yl xr yr xu yu xd yd i j = refl

  -- W: sup-W

  exp6-sup-head : {s₀₀ s₀₁ s₁₀ s₁₁ : S} {f₀₀ : P s₀₀ → W S P} {f₀₁ : P s₀₁ → W S P}
      {f₁₀ : P s₁₀ → W S P} {f₁₁ : P s₁₁ → W S P}
    → (sl : s₀₀ ≡ s₀₁) (fl : PathP (λ j → P (sl j) → W S P) f₀₀ f₀₁)
    → (sr : s₁₀ ≡ s₁₁) (fr : PathP (λ j → P (sr j) → W S P) f₁₀ f₁₁)
    → (su : s₀₀ ≡ s₁₀) (fu : PathP (λ i → P (su i) → W S P) f₀₀ f₁₀)
    → (sd : s₀₁ ≡ s₁₁) (fd : PathP (λ i → P (sd i) → W S P) f₀₁ f₁₁)
    → (i j : I)
    → isSup (sqW (λ j → sup-W (sl j) (fl j)) (λ j → sup-W (sr j) (fr j))
                 (λ i → sup-W (su i) (fu i)) (λ i → sup-W (sd i) (fd i)) i j)
  exp6-sup-head sl fl sr fr su fu sd fd i j = tt

  exp6-sup-shape : {s₀₀ s₀₁ s₁₀ s₁₁ : S} {f₀₀ : P s₀₀ → W S P} {f₀₁ : P s₀₁ → W S P}
      {f₁₀ : P s₁₀ → W S P} {f₁₁ : P s₁₁ → W S P}
    → (sl : s₀₀ ≡ s₀₁) (fl : PathP (λ j → P (sl j) → W S P) f₀₀ f₀₁)
    → (sr : s₁₀ ≡ s₁₁) (fr : PathP (λ j → P (sr j) → W S P) f₁₀ f₁₁)
    → (su : s₀₀ ≡ s₁₀) (fu : PathP (λ i → P (su i) → W S P) f₀₀ f₁₀)
    → (sd : s₀₁ ≡ s₁₁) (fd : PathP (λ i → P (sd i) → W S P) f₀₁ f₁₁)
    → (i j : I)
    → sqW (λ j → sup-W (sl j) (fl j)) (λ j → sup-W (sr j) (fr j))
          (λ i → sup-W (su i) (fu i)) (λ i → sup-W (sd i) (fd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → sup-W (sl j) (fl j) ; (i = i1) → sup-W (sr j) (fr j) ; (j = i0) → sup-W (su i) (fu i) ; (j = i1) → sup-W (sd i) (fd i) })
            (let s = SqFillΣW S P (W S P) (sqS {s₀₀}) (λ x → sqW {f₀₀ x})
                    (λ j → (sl j , fl j)) (λ j → (sr j , fr j)) (λ i → (su i , fu i)) (λ i → (sd i , fd i)) i j
             in sup-W (s .fst) (s .snd))
  exp6-sup-shape sl fl sr fr su fu sd fd i j = refl

  -- control: without the hcomp it fails, so the shape checks are not vacuous
  -- exp6-cons-control : {x₀₀ x₀₁ x₁₀ x₁₁ : A} {ys₀₀ ys₀₁ ys₁₀ ys₁₁ : List A}
  --   → (xl : x₀₀ ≡ x₀₁) (yl : ys₀₀ ≡ ys₀₁) (xr : x₁₀ ≡ x₁₁) (yr : ys₁₀ ≡ ys₁₁)
  --   → (xu : x₀₀ ≡ x₁₀) (yu : ys₀₀ ≡ ys₁₀) (xd : x₀₁ ≡ x₁₁) (yd : ys₀₁ ≡ ys₁₁)
  --   → (i j : I)
  --   → sqL (λ j → xl j ∷ yl j) (λ j → xr j ∷ yr j) (λ i → xu i ∷ yu i) (λ i → xd i ∷ yd i) i j
  --   ≡ sqA xl xr xu xd i j ∷ sqL yl yr yu yd i j
  -- exp6-cons-control xl yl xr yr xu yu xd yd i j = refl
  --   ✗  the hcomp is pushed into _∷_, but the head is
  --      hcomp {A} (walls  transp (λ _ → A) k (…)) (transp (λ _ → A) i0 (sqA (λ j → encodeCons … .fst) …))
  --      ≠  sqA xl xr xu xd i j:  (t), (a); exactly the one hcomp of exp6-cons-shape

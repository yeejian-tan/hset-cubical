{-# OPTIONS --cubical=no-glue #-}

-- The experiments of Archive/IUParamExperiments.agda, run on the encode-decode square
-- fillers of SqFillBool, SqFillCoproduct and SqFillList: do four edges with
-- the same head constructor give a square with that head everywhere?
--
-- Same conventions as Archive/IUParamExperiments.agda: a check that passes is live code;
-- a check that fails is commented out, followed by the residual Agda
-- reported (✗).  Checked with agda-cubical-uip-dev (2.9.0-a081e3f).
--
-- The element types A, B and their fillers sqA, sqB are postulated, so
-- sqA … is neutral and "expected" means  inl (sqA …)  or  sqA … ∷ …,  never
-- a closed value.  Obstructions, with the letters of Archive/IUParamExperiments.agda:
--   (t) transp along a constant line is the identity only on a closed,
--       parameterless type: stuck on the neutral type A, and on a
--       parameterised data type (List, _+_) at a neutral argument.
--   (a) no constant-system rule for hcomp at a neutral base.
--   (c) encode is J, i.e. a transport, so encode l is the filler of
--       refl ∙ l,  not l;  and encode refl is not refl, by (t).
--
-- Results (✓ holds judgmentally, ✗ fails), with the Archive/IUParamExperiments.agda analogue:
--
--   check                     result  IU analogue
--   0. Regularity
--     reg-transp-Bool           ✓     reg-transp-ℕ
--     reg-transp-A              ✗     (t), at a neutral type
--     reg-transp-List-Bool      ✗     reg-transp-IU
--   1. Bool
--     bool-const                ✓     exp2-ℕ'-const
--     bool-neutral-isTrue       ✗     exp1-cn1-isΠ
--   2. Coproduct
--     cop-gen-isInl             ✓     exp1-gen-isΠ
--     cop-gen-expected          ✗     exp1-gen-expected
--     cop-const                 ✗     exp2-Π-neutral-const
--     cop-cn-isInl              ✗     exp1-cn-isΠ
--     cop-closed                ✓     exp2-Π-closed-const
--   3. List
--     lst-gen-isCons            ✓     exp1-gen-isΠ
--     lst-gen-hd                ✗     exp1-gen-expected
--     lst-two-isCons            ✓     exp3-nest-closed-isΠ
--     lst-two-tl-isCons         ✓     exp3-nest-closed-cod-isΠ
--     lst-two-tl-tl-isNil       ✓     —
--     lst-two-tl-tl             ✓     exp3-nest-closed-cod-dom
--     lst-nil                   ✓     exp2-ℕ'-const
--     lst-const                 ✗     exp2-Π-neutral-const
--     lst-cn-isCons             ✗     exp1-cn-isΠ
--     lst-closed                ✓     exp2-Π-closed-const
--   4. Experiment 6 (edge rules): moved to SqFillShape.agda
--
-- Conclusion: as for IU.  If the four corners have the same head
-- constructor, the corresponding clause of the filler fires; each wall
-- decodeEncode l k j is a J, i.e. a transp in a path type, which reduces
-- to a comp over the data type with walls  decode (encode …)  (headed by
-- the constructor, since decode is  cong inl …  or  cong₂ _∷_ …)  and the
-- edge l.  If the edges are headed by the constructor too, Agda pushes the
-- outer hcomp into it, so the square is headed by it everywhere.  What is
-- stuck (sqA on the encoded edges, the recursive SqFillList on a neutral
-- tail, transp in A) is under the constructor.  A neutral edge between
-- headed corners blocks the push (exp1-cn).  Bool is the degenerate case:
-- its constructors have no arguments, so a path headed by true everywhere
-- is refl, and any other path is neutral.

module Archive.SqFillDataExperiments where
  open import Helper
  open import SqFillDef
  open import Agda.Builtin.Bool
  open import Agda.Builtin.List
  open import SqFillBool
  open import SqFillList
  open import SqFillCoproduct

  postulate
    A B : Type
    sqA : SqFill A
    sqB : SqFill B
    a   : A
    bs  : List Bool

  ----------------------------------------------------------------------
  -- 0. Regularity
  ----------------------------------------------------------------------

  reg-transp-Bool : (b : Bool) → transp (λ _ → Bool) i0 b ≡ b
  reg-transp-Bool b = refl

  -- reg-transp-A : transp (λ _ → A) i0 a ≡ a
  -- reg-transp-A = refl
  --   ✗  transp (λ _ → A) i0 a  ≠  a   (t)

  -- reg-transp-List-Bool : transp (λ _ → List Bool) i0 bs ≡ bs
  -- reg-transp-List-Bool = refl
  --   ✗  transpList (λ _ → Bool) i0 bs  ≠  bs: List is parameterised   (t)

  ----------------------------------------------------------------------
  -- 1. Bool
  --
  -- Only refl is headed by true everywhere; it computes to true.  A
  -- neutral loop is stuck in KBool, whose J motive is a pattern lambda.
  ----------------------------------------------------------------------

  isTrue : Bool → Type
  isTrue true  = ⊤
  isTrue false = ⊥

  postulate
    lb : true ≡ true

  bool-const : (i j : I) → SqFillBool {true} refl refl refl refl i j ≡ true
  bool-const i j = refl

  -- bool-neutral-isTrue : (i j : I) → isTrue (SqFillBool lb refl refl refl i j)
  -- bool-neutral-isTrue i j = tt
  --   ✗  hcomp (λ k → [ i = i0 ↦ transp (λ i' → (λ { true q → q ≡ refl
  --                                                ; false _ → ⊥ }) (lb i') …)
  --                                     i0 refl (~ k) j , … ↦ true ]) true:
  --      the J motive of KBool is stuck on  lb i',  so the wall is not true

  ----------------------------------------------------------------------
  -- 2. Coproduct
  --
  -- Four inl-headed edges: inl-headed everywhere.  Under inl, the filler
  -- is not  sqA xl xr xu xd i j  but an hcomp in A over
  -- sqA (encode l .lower) …  (c), with transp in A around it (t).
  ----------------------------------------------------------------------

  sqC : SqFill (A + B)
  sqC = SqFillCoproduct A sqA B sqB

  isInl : A + B → Type
  isInl (inl _) = ⊤
  isInl (inr _) = ⊥

  postulate
    x₀₀ x₀₁ x₁₀ x₁₁ : A
    xl : x₀₀ ≡ x₀₁
    xr : x₁₀ ≡ x₁₁
    xu : x₀₀ ≡ x₁₀
    xd : x₀₁ ≡ x₁₁
    el er eu ed : inl {B = B} a ≡ inl a

  cop-gen : (i j : I) → A + B
  cop-gen i j = sqC (λ j → inl (xl j)) (λ j → inl (xr j)) (λ i → inl (xu i)) (λ i → inl (xd i)) i j

  cop-gen-isInl : (i j : I) → isInl (cop-gen i j)
  cop-gen-isInl i j = tt

  -- cop-gen-expected : (i j : I) → cop-gen i j ≡ inl (sqA xl xr xu xd i j)
  -- cop-gen-expected i j = refl
  --   ✗  at type A:  hcomp (λ k o → transp (λ _ → A) k (inl-0 …))
  --                    (transp (λ _ → A) i0 (sqA (encode (λ j → inl (xl j)) .lower) …))
  --      ≠  sqA xl xr xu xd i j   (c), (t), (a)

  -- cop-const : (i j : I) → sqC {inl a} refl refl refl refl i j ≡ inl (sqA {a} refl refl refl refl i j)
  -- cop-const i j = refl
  --   ✗  as cop-gen-expected, with  sqA (encode refl .lower) …:
  --      encode refl ≠ refl   (t), and the outer hcomp stays   (a)

  -- cop-cn-isInl : (i j : I) → isInl (sqC el er eu ed i j)
  -- cop-cn-isInl i j = tt
  --   ✗  the head is  hcomp {A + B} …:  the walls  decodeEncode el k j  end
  --      in the neutral edge  el j,  so the hcomp is not pushed into inl

  -- closed: Bool + Bool
  cop-closed : (i j : I) → SqFillCoproduct Bool SqFillBool Bool SqFillBool {inl true} refl refl refl refl i j ≡ inl true
  cop-closed i j = refl

  ----------------------------------------------------------------------
  -- 3. List
  --
  -- Four cons-headed edges: cons-headed everywhere, through as many
  -- conses as all four edges share, and [] where they all end in [].
  -- The head element fails as cop-gen-expected does.
  ----------------------------------------------------------------------

  sqL : SqFill (List A)
  sqL = SqFillList A sqA

  isCons : List A → Type
  isCons []      = ⊥
  isCons (_ ∷ _) = ⊤

  isNil : List A → Type
  isNil []      = ⊤
  isNil (_ ∷ _) = ⊥

  hd : (xs : List A) → isCons xs → A
  hd (x ∷ _) _ = x

  tl : List A → List A
  tl []       = []
  tl (_ ∷ xs) = xs

  postulate
    ys₀₀ ys₀₁ ys₁₀ ys₁₁ : List A
    yl : ys₀₀ ≡ ys₀₁
    yr : ys₁₀ ≡ ys₁₁
    yu : ys₀₀ ≡ ys₁₀
    yd : ys₀₁ ≡ ys₁₁
    fl fr fu fd : a ∷ [] ≡ a ∷ []

  -- one cons, neutral tails
  lst-gen : (i j : I) → List A
  lst-gen i j = sqL (λ j → xl j ∷ yl j) (λ j → xr j ∷ yr j) (λ i → xu i ∷ yu i) (λ i → xd i ∷ yd i) i j

  lst-gen-isCons : (i j : I) → isCons (lst-gen i j)
  lst-gen-isCons i j = tt

  -- lst-gen-hd : (i j : I) → hd (lst-gen i j) tt ≡ sqA xl xr xu xd i j
  -- lst-gen-hd i j = refl
  --   ✗  as cop-gen-expected, with  encode … .fst  for  encode … .lower   (c), (t), (a)

  -- two conses, then []
  lst-two : (i j : I) → List A
  lst-two i j = sqL (λ j → xl j ∷ xl j ∷ []) (λ j → xr j ∷ xr j ∷ []) (λ i → xu i ∷ xu i ∷ []) (λ i → xd i ∷ xd i ∷ []) i j

  lst-two-isCons : (i j : I) → isCons (lst-two i j)
  lst-two-isCons i j = tt

  lst-two-tl-isCons : (i j : I) → isCons (tl (lst-two i j))
  lst-two-tl-isCons i j = tt

  lst-two-tl-tl-isNil : (i j : I) → isNil (tl (tl (lst-two i j)))
  lst-two-tl-tl-isNil i j = tt

  lst-two-tl-tl : (i j : I) → tl (tl (lst-two i j)) ≡ []
  lst-two-tl-tl i j = refl

  lst-nil : (i j : I) → sqL {[]} refl refl refl refl i j ≡ []
  lst-nil i j = refl

  -- lst-const : (i j : I) → sqL {a ∷ []} refl refl refl refl i j ≡ sqA {a} refl refl refl refl i j ∷ []
  -- lst-const i j = refl
  --   ✗  head as cop-const   (t), (a)

  -- lst-cn-isCons : (i j : I) → isCons (sqL fl fr fu fd i j)
  -- lst-cn-isCons i j = tt
  --   ✗  as cop-cn-isInl: the head is  hcomp {List A} …  with walls ending in  fl j

  lst-closed : (i j : I) → SqFillList Bool SqFillBool {true ∷ []} refl refl refl refl i j ≡ true ∷ []
  lst-closed i j = refl

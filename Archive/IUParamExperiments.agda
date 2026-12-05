{-# OPTIONS --cubical=no-glue #-}

-- Experiments for the questions at the bottom of Archive/IUParam.agda, run on the
-- parametrised tower IUParam.Step (universe at level 1 over level 0).
--
-- Archive/IUParamExperiments.agda and Archive/IUFlatJExperiments.agda contain exactly the
-- same definitions and checks, with the same names and in the same order;
-- only the tower they open differs.  A check that passes is live code; a
-- check that fails is commented out, followed by the residual Agda
-- reported (✗).  Checked with agda-cubical-uip-dev (2.9.0-a081e3f).
--
-- Obstructions found:
--   (t) transp (λ _ → IU) i0 A is a stuck transpIU: no transport
--       regularity for data types with parameters.  IU only.
--   (a) no constant-system rule for hcomp on a data type with a neutral
--       base: hcomp [φ ↦ a] a ≠ a, even for ℕ.  Both towers.
--   (b) sqFillIU decides by case-splitting on its corners, so it (and
--       its recursive call in the Π' case) is stuck on a neutral corner.
--       Both towers.
--   (c) encodeIU is J, i.e. a transport in the path type, so on a path p
--       that is not refl it gives  hcomp [j = i0 ↦ p i0 , j = i1 ↦ p k] (p i0),
--       the filler of  refl ∙ p,  not p:  encodeIU (cong ΠT p) ≠ p.
--       Not a regularity gap: the wall p k is not constant, so this is the
--       unit law  refl ∙ p ≡ p,  which is only propositional in CCHM-style
--       theories (and J on a non-refl path is stuck in MLTT).  Both towers.
--   (t) and (a) are the regularity gaps; (b) is stuck pattern matching.
--
-- Results (✓ holds judgmentally, ✗ fails, ? no verdict):
--
--   check                        IU  IUFlat
--   0. Regularity
--     reg-transp-ℕ               ✓   ✓
--     reg-transp-IU              ✗   ✓
--     reg-hcomp-ℕ                ✗   ✗
--     reg-hcomp-IU               ✗   ✗
--     encode-El'                 ✗   ✗
--     encode-Π-closed-dom        ✗   ✗
--     encode-Π-path              ✗   ✗
--   1. sqFillIU on squares with Π' corners
--     exp1-degen-isΠ             ✓   ✓
--     exp1-degen-naive           ✗   ✗
--     exp1-CC-isΠ                ✓   ✓
--     exp1-CC-dom                ✓   ✓
--     exp1-CC-cod                ✓   ✓
--     exp1-CN-isΠ                ✓   ✓
--     exp1-CN-dom                ✓   ✓
--     exp1-CN-cod                ?   ✗
--     exp1-NC-isΠ                ✓   ✓
--     exp1-NC-dom                ✗   ✗
--     exp1-NC-cod                ✓   ✓
--     exp1-NN-isΠ                ✓   ✓
--     exp1-NN-dom                ✗   ✗
--     exp1-NN-naive-all          ✗   ✗
--     exp1-all-isΠ               ✓   ✓
--     exp1-NE-isΠ                ✗   ✗
--   2. sqFillIU on a constant square
--     exp2-ℕ'-const              ✓   ✓
--     exp2-IU'-const             ✓   ✓
--     exp2-El'-isEl'             ✓   ✓
--     exp2-El'-const             ✗   ✗
--     exp2-Π-closed-const        ✓   ✓
--     exp2-Π-neutral-isΠ         ✓   ✓
--     exp2-Π-neutral-const       ✗   ✗
--     exp2-Π-closed-dom-dom      ✓   ✓
--     exp2-Π-closed-dom-cod      ?   ✗
--     exp2-neutral-const         ✗   ✗
--   3. hcomp {IU} with Π'-headed walls and base
--     exp3-all-isΠ               ✓   ✓
--     exp3-closed-const          ✓   ✓
--     exp3-fixed-dom-isΠ         ✓   ✓
--     exp3-fixed-dom-naive       ✗   ✗
--     exp3-var-dom-isΠ           ✓   ✓
--     exp3-closed-dom-isΠ        ✓   ✓
--     exp3-closed-dom-dom        ✓   ✓
--     exp3-closed-dom-naive      ✗   ✓
--     exp3-nest-neutral-isΠ      ✓   ✓
--     exp3-nest-neutral-cod-isΠ  ✓   ✓
--     exp3-nest-closed-isΠ       ✓   ✓
--     exp3-nest-closed-cod-isΠ   ✓   ✓
--     exp3-nest-closed-dom       ✓   ✓
--     exp3-nest-closed-cod-dom   ✓   ✓
--     exp3-nest-closed-leaf      ✗   ✓
--     exp3-nest-closed-naive     ✗   ✓
--   4. El (hcomp {IU} …)
--     exp4-neutral-stuck         ✓   ✓
--     exp4-mixed-ℕ               ✗   ✗
--     exp4-fixed-dom-naive       ✗   ✗
--     exp4-closed-dom-naive      ✗   ✓
--   5. hcomp {IU} on Π'-headed walls = hcomp on the argument telescope
--     exp5-one-push              ✓   ✓
--     exp5-two-push              ✓   ✓
--     exp5-two-dom               ✓   ✓
--     exp5-two-cod               ✓   ✓
--     exp5-all-push              ✓   ✓
--     exp5-control               ✗   ✗
--   6. sqFillIU on squares whose edges are lines of one code
--     exp6-ℕ'-head               ✓   ✓
--     exp6-ℕ'-shape              ✓   ✓
--     exp6-IU'-head              ✓   ✓
--     exp6-IU'-shape             ✓   ✓
--     exp6-⊥'-head               ✓   ✓
--     exp6-⊥'-shape              ✓   ✓
--     exp6-El'-head              ✓   ✓
--     exp6-El'-shape             ✗   ✗
--     exp6-Π-head                ✓   ✓
--     exp6-Π-shape               ✗   ✗
--     exp6-Σ-head                ✓   ✓
--     exp6-Σ-shape               ✗   ✗
--     exp6-⊎-head                ✓   ✓
--     exp6-⊎-shape               ✗   ✗
--     exp6-PathP-head            ✓   ✓
--     exp6-PathP-shape           ✗   ✗
--     exp6-Π-control             ✗   ✗
--
-- Methods: refl / tt checks rather than reading normal forms (which can be
-- megabytes).  Do not normalise at *postulated* interval points
-- (postulate 𝕚 : I): the face (𝕚 = i0) never becomes a substitution, so no
-- hcomp reduces, not even exp3-closed 𝕚.

open import Helper
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Sigma
open import SqFillDef
open import SqFillWGeneral using (SqFillΣW)
open import SqFillSigma using (SqFillΣFrom; SqFillSigma)
import Archive.IUParam as Tower

module Archive.IUParamExperiments where
  -- the universe at level 1, parametrised by level 0
  open Tower.Step (Tower.IUEl 0) (Tower.sqFillIU 0) (Tower.sqFillIUEl 0)

  IU₀ : Type
  IU₀ = Tower.IUEl 0 .fst



  ℕ→ℕ : IU
  ℕ→ℕ = Π' ℕ' (λ _ → ℕ')

  postulate
    A A'  : IU
    B B'  : El A → IU
    pB    : B ≡ B'                    -- neutral path between codomains
    pA    : A ≡ A'                    -- neutral path between domains
    C     : (i : I) → El (pA i) → IU  -- codomain line over pA
    B₀ B₁ : ℕ → IU                    -- neutral codomains over a closed domain
    pBℕ   : B₀ ≡ B₁
    D     : El A → IU                 -- for two nested Π'
    E₀ E₁ : (x : El A) → El (D x) → IU
    pE    : E₀ ≡ E₁
    F₀ F₁ : ℕ → ℕ → IU
    pF    : F₀ ≡ F₁
    X Y Z : IU
    p     : X ≡ Y
    q     : Y ≡ Z
    r     : ℕ' ≡ Y                    -- neutral path out of a constructor
    a₀    : IU₀                       -- neutral code of the previous level
    n     : ℕ
    -- the four edges of a general square, all Π'-headed (experiment 1)
    a₀₀ a₀₁ a₁₀ a₁₁ : IU                 -- neutral domains
    al : a₀₀ ≡ a₀₁
    ar : a₁₀ ≡ a₁₁
    au : a₀₀ ≡ a₁₀
    ad : a₀₁ ≡ a₁₁
    b₀₀ b₀₁ b₁₀ b₁₁ : ℕ → IU             -- neutral codomains over ℕ'
    bl : b₀₀ ≡ b₀₁
    br : b₁₀ ≡ b₁₁
    bu : b₀₀ ≡ b₁₀
    bd : b₀₁ ≡ b₁₁

  isΠ : IU → Type
  isΠ (Π' _ _) = ⊤
  isΠ _        = ⊥

  isEl' : IU → Type
  isEl' (El' _) = ⊤
  isEl' _       = ⊥

  -- domain / codomain of a code, to split a check on a Π' in two
  dom : IU → IU
  dom (Π' a _) = a
  dom _        = ℕ'

  cod : (c : IU) → El (dom c) → IU
  cod (Π' _ b) = b
  cod _        = λ _ → ℕ'

  -- the argument telescope of Π' and Σ'
  Tel : Type
  Tel = Σ IU (λ X → El X → IU)

  ΠT : Tel → IU
  ΠT t = Π' (t .fst) (t .snd)

  postulate
    c₀₀ : El a₀₀ → IU                    -- neutral codomains over the neutral domains
    c₀₁ : El a₀₁ → IU
    c₁₀ : El a₁₀ → IU
    c₁₁ : El a₁₁ → IU
    cl : PathP (λ j → El (al j) → IU) c₀₀ c₀₁
    cr : PathP (λ j → El (ar j) → IU) c₁₀ c₁₁
    cu : PathP (λ i → El (au i) → IU) c₀₀ c₁₀
    cd : PathP (λ i → El (ad i) → IU) c₀₁ c₁₁


  ----------------------------------------------------------------------
  -- 0. Regularity
  -- Does transp / hcomp along a constant line or system reduce to the
  -- identity?  Experiments 1–2 go through encodeIU, which is J (= transp)
  -- followed by hcomps with constant walls, so this is what they hinge on.
  --
  -- Transport along a constant line is the identity only on a parameterless
  -- data type: IUParam.Step.IU is parametrised (by the Step module parameters), so
  -- Agda generates a transpIU that pattern-matches, and it is stuck on a
  -- neutral argument (t).  hcomp with a constant system over a neutral base
  -- never reduces, not even for ℕ (a).  Hence encodeIU refl is not the
  -- reflexivity code on neutral codes in either tower.  On a path p that is
  -- not refl, encodeIU gives the filler of  refl ∙ p,  not p (c), also when p
  -- is constructor-headed.
  ----------------------------------------------------------------------

  reg-transp-ℕ : transp (λ _ → ℕ) i0 n ≡ n
  reg-transp-ℕ = refl

  -- reg-transp-IU : transp (λ _ → IU) i0 A ≡ A
  -- reg-transp-IU = refl
  --   ✗  transpIU (λ _ → IUEl 0) … i0 A  ≠  A   (t)

  -- reg-hcomp-ℕ : (i : I) → hcomp {A = ℕ} (λ k → λ { (i = i0) → n ; (i = i1) → n }) n ≡ n
  -- reg-hcomp-ℕ i = refl
  --   ✗  hcomp (λ { k (i = i0) → n ; k (i = i1) → n }) n  ≠  n   (a)

  -- reg-hcomp-IU : (i : I) → hcomp {A = IU} (λ k → λ { (i = i0) → A ; (i = i1) → A }) A ≡ A
  -- reg-hcomp-IU i = refl
  --   ✗  hcomp (λ { k (i = i0) → A ; k (i = i1) → A }) A  ≠  A   (a)

  -- encode-El' : (j : I) → encodeIU {El' a₀} refl j ≡ a₀
  -- encode-El' j = refl
  --   ✗  hcomp (λ i o → transp (λ _ → IU₀) i (… a₀ …)) (transpIU … i0 a₀)  ≠  a₀
  --      (t) at level 0, and then (a)

  -- encode-Π-closed-dom : (j : I) → encodeIU {Π' ℕ' B₀} refl j ≡ (ℕ' , B₀)
  -- encode-Π-closed-dom j = refl
  --   ✗  domain fine; codomain is  hcomp (…) (transpIU … i0 (B₀ (transp … x)))
  --      (t), and then (a)

  -- encode-Π-path : (j : I) → encodeIU (λ j → Π' (al j) (cl j)) j ≡ (al j , cl j)
  -- encode-Π-path j = refl
  --   ✗  domain is  hcomp [j = i0 ↦ a₀₀ , j = i1 ↦ al k] (transpIU … a₀₀),  the
  --      filler of  refl ∙ al,  not  al j   (c), and (t)

  ----------------------------------------------------------------------
  -- Experiment 1. sqFillIU on squares with Π' corners
  -- Sorted from most to least closed: a degenerate square; four independent
  -- Π'-headed edges with domain and codomain each closed (C) or neutral (N),
  -- domain first; neutral edges that are not Π'-headed (NE).  Does the filler
  -- start with Π', and are its domain and codomain the naive ones, i.e. what
  -- SqFillΣW gives on the argument square, without encodeIU and the outer
  -- hcomp?
  --
  --            head   domain  codomain
  --     degen  Π'     not A   –
  --     CC     Π'     naive   naive
  --     CN     Π'     naive   not naive
  --     NC     Π'     hcomp   naive
  --     NN     Π'     hcomp   ?  (lives over the non-naive domain)
  --     NE     hcomp  –       –
  -- The head is Π' for every square with Π'-headed edges (exp1-all-isΠ,
  -- over variables): the outer hcomp is pushed into Π'.  With a neutral edge
  -- it is not, and no filler could be Π'-headed (NE).  A
  -- closed component survives the outer hcomp and the transports.  A neutral
  -- one is  hcomp (walls decodeEncodeIU) (sqFillIU (cong fst (encodeIU edge)) …),
  -- against the naive  sqFillIU (cong fst edge) ….  Both calls are stuck on the
  -- neutral corner (b), so they are compared by their arguments, which differ
  -- by (c); and the outer walls are J on a non-refl edge, not constant (c).
  -- Naive would need (c) gone twice, and then (a) for the outer hcomp.
  ----------------------------------------------------------------------

  -- degenerate: u = d = refl and l = r, so the naive filler has a closed
  -- form,  Π' A (pB j)  (neutral domain A, neutral codomain line pB)
  exp1-degen : (i j : I) → IU
  exp1-degen i j =
    sqFillIU {Π' A B} {Π' A B'} (λ j → Π' A (pB j))
             {Π' A B} {Π' A B'} (λ j → Π' A (pB j))
             refl refl i j

  -- CC: closed domain ℕ', closed codomain λ _ → ℕ'  (closed edges are refl)
  exp1-CC : (i j : I) → IU
  exp1-CC i j = sqFillIU (λ _ → ℕ→ℕ) (λ _ → ℕ→ℕ) (λ _ → ℕ→ℕ) (λ _ → ℕ→ℕ) i j

  -- CN: closed domain ℕ', neutral codomains
  exp1-CN : (i j : I) → IU
  exp1-CN i j = sqFillIU (λ j → Π' ℕ' (bl j)) (λ j → Π' ℕ' (br j)) (λ i → Π' ℕ' (bu i)) (λ i → Π' ℕ' (bd i)) i j

  -- NC: neutral domains, closed codomain λ _ → ℕ'
  exp1-NC : (i j : I) → IU
  exp1-NC i j = sqFillIU (λ j → Π' (al j) (λ _ → ℕ')) (λ j → Π' (ar j) (λ _ → ℕ'))
                         (λ i → Π' (au i) (λ _ → ℕ')) (λ i → Π' (ad i) (λ _ → ℕ')) i j

  -- NN: neutral domains (as in NC) and neutral codomains over them
  exp1-NN : (i j : I) → IU
  exp1-NN i j = sqFillIU (λ j → Π' (al j) (cl j)) (λ j → Π' (ar j) (cr j))
                         (λ i → Π' (au i) (cu i)) (λ i → Π' (ad i) (cd i)) i j

  -- neutral edges (not Π'-headed) between closed corners: the corners pick
  -- the Π' case of sqFillIU
  postulate
    el er eu ed : ℕ→ℕ ≡ ℕ→ℕ

  exp1-NE : (i j : I) → IU
  exp1-NE i j = sqFillIU el er eu ed i j

  -- the naive fillers (domains:  sqFillIU on the domain edges)
  exp1-CN-naive : (i j : I) → Tel
  exp1-CN-naive i j = SqFillΣW IU El IU sqFillIU (λ _ → sqFillIU)
    (λ j → (ℕ' , bl j)) (λ j → (ℕ' , br j)) (λ i → (ℕ' , bu i)) (λ i → (ℕ' , bd i)) i j

  exp1-NN-naive : (i j : I) → Tel
  exp1-NN-naive i j = SqFillΣW IU El IU sqFillIU (λ _ → sqFillIU)
    (λ j → (al j , cl j)) (λ j → (ar j , cr j)) (λ i → (au i , cu i)) (λ i → (ad i , cd i)) i j

  exp1-degen-isΠ : (i j : I) → isΠ (exp1-degen i j)
  exp1-degen-isΠ i j = tt

  -- exp1-degen-naive : (i j : I) → exp1-degen i j ≡ Π' A (pB j)
  -- exp1-degen-naive i j = refl
  --   ✗  domain ≠ A: ≈285k-line residual (89 s, 5 GB) ending in the stuck
  --      sqFillIU (lb …) … i j  on the neutral corner A   (b), and (t)

  exp1-CC-isΠ : (i j : I) → isΠ (exp1-CC i j)
  exp1-CC-isΠ i j = tt

  exp1-CC-dom : (i j : I) → dom (exp1-CC i j) ≡ ℕ'
  exp1-CC-dom i j = refl

  exp1-CC-cod : (i j : I) (x : ℕ) → cod (exp1-CC i j) x ≡ ℕ'
  exp1-CC-cod i j x = refl

  exp1-CN-isΠ : (i j : I) → isΠ (exp1-CN i j)
  exp1-CN-isΠ i j = tt

  exp1-CN-dom : (i j : I) → dom (exp1-CN i j) ≡ ℕ'
  exp1-CN-dom i j = refl

  -- exp1-CN-cod : (i j : I) (x : ℕ) → cod (exp1-CN i j) x ≡ exp1-CN-naive i j .snd x
  -- exp1-CN-cod i j x = refl
  --   ?  no verdict: timed out after 400 s at 8.7 GB

  exp1-NC-isΠ : (i j : I) → isΠ (exp1-NC i j)
  exp1-NC-isΠ i j = tt

  -- exp1-NC-dom : (i j : I) → dom (exp1-NC i j) ≡ sqFillIU al ar au ad i j
  -- exp1-NC-dom i j = refl
  --   ✗  ≈326k-line residual (122 s, 4.1 GB):  hcomp (walls from decodeEncodeIU)
  --      (sqFillIU (λ j → fst (encodeIU (λ j → Π' (al j) _) j)) …)  against
  --      sqFillIU al ar au ad.  Both calls are stuck on the neutral corner a₀₀
  --      (b), so they are compared by their arguments, and those differ, not
  --      even up to η:  fst (encodeIU … j)  is  hcomp [j = i0 ↦ a₀₀ , j = i1 ↦ al k] a₀₀,
  --      not  al j  (c, as encode-Π-path).  The outer walls are J on a non-refl
  --      edge as well, so not constant (c)

  exp1-NC-cod : (i j : I) (x : El (dom (exp1-NC i j))) → cod (exp1-NC i j) x ≡ ℕ'
  exp1-NC-cod i j x = refl

  exp1-NN-isΠ : (i j : I) → isΠ (exp1-NN i j)
  exp1-NN-isΠ i j = tt

  -- exp1-NN-dom : (i j : I) → dom (exp1-NN i j) ≡ sqFillIU al ar au ad i j
  -- exp1-NN-dom i j = refl
  --   ✗  ≈323k-line residual (109 s, 4.8 GB), as exp1-NC-dom: the same
  --      comparison against  sqFillIU al ar au ad,  with codomains c over al

  -- -- the codomains live over different domains, so compare the whole code
  -- exp1-NN-naive-all : (i j : I) → exp1-NN i j ≡ ΠT (exp1-NN-naive i j)
  -- exp1-NN-naive-all i j = refl
  --   ✗  same residual as exp1-NN-dom (the domain fails first)

  -- every square with Π'-headed edges (CC–NN are instances of this)
  exp1-all-isΠ : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
                 {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
    → (i j : I) → isΠ (sqFillIU (λ j → Π' (xl j) (yl j)) (λ j → Π' (xr j) (yr j))
                                (λ i → Π' (xu i) (yu i)) (λ i → Π' (xd i) (yd i)) i j)
  exp1-all-isΠ xl yl xr yr xu yu xd yd i j = tt

  -- exp1-NE-isΠ : (i j : I) → isΠ (exp1-NE i j)
  -- exp1-NE-isΠ i j = tt
  --   ✗  the head is  hcomp {IU} …:  the outer walls  decodeEncodeIU l k j  end
  --      (k = i1) in the neutral edge  el j,  so the hcomp is not pushed into Π'.
  --      No filler can be Π'-headed here: at i = i0 it must be  el j.
  --      One neutral edge (the other three refl) is enough

  ----------------------------------------------------------------------
  -- Experiment 2. sqFillIU on a constant square
  -- Constant, or a transport?
  --
  -- Nullary codes: constant, syntactically.  Closed Π': constant up to
  -- conversion.  Neutral arguments: the head survives, the arguments are
  -- stuck, in both towers ((b), plus (t) with parameters).
  ----------------------------------------------------------------------

  exp2-ℕ' : (i j : I) → IU
  exp2-ℕ' i j = sqFillIU {ℕ'} refl refl refl refl i j

  exp2-IU' : (i j : I) → IU
  exp2-IU' i j = sqFillIU {IU'} refl refl refl refl i j

  exp2-El' : (i j : I) → IU
  exp2-El' i j = sqFillIU {El' a₀} refl refl refl refl i j

  exp2-Π-closed : (i j : I) → IU
  exp2-Π-closed i j = sqFillIU {ℕ→ℕ} refl refl refl refl i j

  exp2-Π-neutral : (i j : I) → IU
  exp2-Π-neutral i j = sqFillIU {Π' A B} refl refl refl refl i j

  exp2-Π-closed-dom : (i j : I) → IU
  exp2-Π-closed-dom i j = sqFillIU {Π' ℕ' B₀} refl refl refl refl i j

  -- fully neutral corner
  exp2-neutral : (i j : I) → IU
  exp2-neutral i j = sqFillIU {X} refl refl refl refl i j

  exp2-ℕ'-const : (i j : I) → exp2-ℕ' i j ≡ ℕ'
  exp2-ℕ'-const i j = refl

  exp2-IU'-const : (i j : I) → exp2-IU' i j ≡ IU'
  exp2-IU'-const i j = refl

  exp2-El'-isEl' : (i j : I) → isEl' (exp2-El' i j)
  exp2-El'-isEl' i j = tt

  -- exp2-El'-const : (i j : I) → exp2-El' i j ≡ El' a₀
  -- exp2-El'-const i j = refl
  --   ✗  El' (sqFillIU₀ (encodeIU refl) (encodeIU refl) … i j)  wrapped in hcomps:
  --      the level-0 sqFillIU is stuck on the neutral corner a₀ (b);
  --      encodeIU refl is stuck as in encode-El'

  -- only up to conversion: the normal form is  Π' ℕ' (hcomp {ℕ → IU} …)
  -- with ~50 hcomps and ~240 transps; it collapses once the conversion
  -- checker eta-expands and applies the function-typed hcomp/transp
  exp2-Π-closed-const : (i j : I) → exp2-Π-closed i j ≡ ℕ→ℕ
  exp2-Π-closed-const i j = refl

  exp2-Π-neutral-isΠ : (i j : I) → isΠ (exp2-Π-neutral i j)
  exp2-Π-neutral-isΠ i j = tt

  -- exp2-Π-neutral-const : (i j : I) → exp2-Π-neutral i j ≡ Π' A B
  -- exp2-Π-neutral-const i j = refl
  --   ✗  domain ≠ A: ≈285k-line residual (89 s, 5 GB) ending in the stuck
  --      sqFillIU (lb …) … i j  on the neutral corner A   (b), and (t)

  exp2-Π-closed-dom-dom : (i j : I) → dom (exp2-Π-closed-dom i j) ≡ ℕ'
  exp2-Π-closed-dom-dom i j = refl

  -- exp2-Π-closed-dom-cod : (i j : I) (x : ℕ) → cod (exp2-Π-closed-dom i j) x ≡ B₀ x
  -- exp2-Π-closed-dom-cod i j x = refl
  --   ?  not run: on IU an analogous check (closed domain, neutral codomain,
  --      u = d = refl) ran out of memory at 23 GB

  -- exp2-neutral-const : (i j : I) → exp2-neutral i j ≡ X
  -- exp2-neutral-const i j = refl
  --   ✗  sqFillIU (λ _ → X) (λ _ → X) (λ _ → X) (λ _ → X) i j  ≠  X:
  --      sqFillIU does not fire, its case split on X is stuck   (b)

  ----------------------------------------------------------------------
  -- Experiment 3. hcomp {IU} with Π'-headed walls and base
  -- Does Agda push the hcomp into the arguments of Π'?  "naive" means
  -- Π' a (λ x → hcomp … (b x)), with no transports in between.
  --
  -- Yes, for every face formula and system (exp3-all-isΠ, over variables):
  -- Agda pushes it into Π' via the generated projections Π'-0 / Π'-1,
  -- as a comp over the constructor telescope, also through nested Π'.
  -- Without parameters the push is the naive one whenever the domains are
  -- closed; with parameters the leaves are wrapped in transpIU (t), which
  -- never blocks the push itself (transpIU on a constructor reduces).  A
  -- neutral domain becomes  hcomp (…) A  rather than A (a).
  ----------------------------------------------------------------------

  exp3-closed : (i : I) → IU
  exp3-closed i = hcomp (λ k → λ { (i = i0) → ℕ→ℕ ; (i = i1) → ℕ→ℕ }) ℕ→ℕ

  -- neutral domain fixed, codomain varies
  exp3-fixed-dom : (i : I) → IU
  exp3-fixed-dom i = hcomp (λ k → λ { (i = i0) → Π' A (pB k) ; (i = i1) → Π' A B }) (Π' A B)

  -- domain varies too: heterogeneous comp in the codomain
  exp3-var-dom : (i : I) → IU
  exp3-var-dom i = hcomp (λ k → λ { (i = i0) → Π' (pA k) (C k) ; (i = i1) → Π' A (C i0) }) (Π' A (C i0))

  -- closed domain, codomain varies
  exp3-closed-dom : (i : I) → IU
  exp3-closed-dom i = hcomp (λ k → λ { (i = i0) → Π' ℕ' (pBℕ k) ; (i = i1) → Π' ℕ' B₀ }) (Π' ℕ' B₀)

  -- two nested Π', only the innermost codomain varies; neutral domains
  exp3-nest-neutral : (i : I) → IU
  exp3-nest-neutral i =
    hcomp (λ k → λ { (i = i0) → Π' A (λ x → Π' (D x) (λ y → pE k x y))
                   ; (i = i1) → Π' A (λ x → Π' (D x) (λ y → pE k x y)) })
          (Π' A (λ x → Π' (D x) (λ y → E₀ x y)))

  -- two nested Π', closed domains
  exp3-nest-closed : (i : I) → IU
  exp3-nest-closed i =
    hcomp (λ k → λ { (i = i0) → Π' ℕ' (λ x → Π' ℕ' (λ y → pF k x y))
                   ; (i = i1) → Π' ℕ' (λ x → Π' ℕ' (λ y → pF k x y)) })
          (Π' ℕ' (λ x → Π' ℕ' (λ y → F₀ x y)))

  -- every hcomp with Π'-headed walls and base, any face formula
  exp3-all-isΠ : (φ : I) (w : I → Partial φ Tel) (w₀ : Tel [ φ ↦ w i0 ])
    → isΠ (hcomp (λ k o → ΠT (w k o)) (ΠT (outS w₀)))
  exp3-all-isΠ φ w w₀ = tt

  exp3-closed-const : (i : I) → exp3-closed i ≡ ℕ→ℕ
  exp3-closed-const i = refl

  exp3-fixed-dom-isΠ : (i : I) → isΠ (exp3-fixed-dom i)
  exp3-fixed-dom-isΠ i = tt

  -- exp3-fixed-dom-naive : (i : I)
  --   → exp3-fixed-dom i ≡ Π' A (λ x → hcomp (λ k → λ { (i = i0) → pB k x ; (i = i1) → B x }) (B x))
  -- exp3-fixed-dom-naive i = refl
  --   ✗  domain is  hcomp (λ k o → transp (λ _ → IU) k (Π'-0 …)) (transpIU … i0 A)  ≠  A
  --      (t) and (a)

  exp3-var-dom-isΠ : (i : I) → isΠ (exp3-var-dom i)
  exp3-var-dom-isΠ i = tt

  exp3-closed-dom-isΠ : (i : I) → isΠ (exp3-closed-dom i)
  exp3-closed-dom-isΠ i = tt

  exp3-closed-dom-dom : (i : I) → dom (exp3-closed-dom i) ≡ ℕ'
  exp3-closed-dom-dom i = refl

  -- exp3-closed-dom-naive : (i : I)
  --   → exp3-closed-dom i ≡ Π' ℕ' (λ x → hcomp (λ k → λ { (i = i0) → pBℕ k x ; (i = i1) → B₀ x }) (B₀ x))
  -- exp3-closed-dom-naive i = refl
  --   ✗  domain fine; codomain walls are
  --      transpIU … k (pBℕ k (transp … x))  ≠  pBℕ k x   (t)

  exp3-nest-neutral-isΠ : (i : I) → isΠ (exp3-nest-neutral i)
  exp3-nest-neutral-isΠ i = tt

  exp3-nest-neutral-cod-isΠ : (i : I) (x : El (dom (exp3-nest-neutral i))) → isΠ (cod (exp3-nest-neutral i) x)
  exp3-nest-neutral-cod-isΠ i x = tt

  exp3-nest-closed-isΠ : (i : I) → isΠ (exp3-nest-closed i)
  exp3-nest-closed-isΠ i = tt

  exp3-nest-closed-cod-isΠ : (i : I) (x : ℕ) → isΠ (cod (exp3-nest-closed i) x)
  exp3-nest-closed-cod-isΠ i x = tt

  exp3-nest-closed-dom : (i : I) → dom (exp3-nest-closed i) ≡ ℕ'
  exp3-nest-closed-dom i = refl

  exp3-nest-closed-cod-dom : (i : I) (x : ℕ) → dom (cod (exp3-nest-closed i) x) ≡ ℕ'
  exp3-nest-closed-cod-dom i x = refl

  -- exp3-nest-closed-leaf : (i : I) (x y : ℕ)
  --   → cod (cod (exp3-nest-closed i) x) y ≡ hcomp (λ k → λ { (i = i0) → pF k x y ; (i = i1) → pF k x y }) (F₀ x y)
  -- exp3-nest-closed-leaf i x y = refl
  --   ✗  walls are  transpIU … k (transpIU … k (pF k (transp … x) (transp … y)))
  --      ≠  pF k x y   (t)

  -- exp3-nest-closed-naive : (i : I)
  --   → exp3-nest-closed i ≡ Π' ℕ' (λ x → Π' ℕ' (λ y → hcomp (λ k → λ { (i = i0) → pF k x y ; (i = i1) → pF k x y }) (F₀ x y)))
  -- exp3-nest-closed-naive i = refl
  --   ✗  same as exp3-nest-closed-leaf   (t)

  ----------------------------------------------------------------------
  -- Experiment 4. El (hcomp {IU} …)
  -- Reduces, or stuck on neutral terms?
  --
  -- Stuck as soon as the base or any wall is neutral (exp4-mixed has base
  -- ℕ').  With Π'-headed walls and base, El computes to a Π-type; the
  -- naive form holds exactly when it holds in experiment 3.
  ----------------------------------------------------------------------

  -- neutral base and walls
  exp4-neutral : (i : I) → Type
  exp4-neutral i = El (hcomp (λ k → λ { (i = i0) → X ; (i = i1) → q k }) (p i))

  -- constructor base, one neutral wall
  exp4-mixed : (i : I) → Type
  exp4-mixed i = El (hcomp (λ k → λ { (i = i0) → ℕ' ; (i = i1) → r k }) ℕ')

  -- Π'-headed walls and base (experiment 3)
  exp4-fixed-dom : (i : I) → Type
  exp4-fixed-dom i = El (exp3-fixed-dom i)

  exp4-closed-dom : (i : I) → Type
  exp4-closed-dom i = El (exp3-closed-dom i)

  -- the normal form is literally  El (hcomp …)
  exp4-neutral-stuck : (i : I) → exp4-neutral i ≡ El (hcomp (λ k → λ { (i = i0) → X ; (i = i1) → q k }) (p i))
  exp4-neutral-stuck i = refl

  -- exp4-mixed-ℕ : (i : I) → exp4-mixed i ≡ ℕ
  -- exp4-mixed-ℕ i = refl
  --   ✗  El (hcomp (λ k → … ℕ' … r k …) ℕ')  ≠  ℕ: the neutral wall r k is not
  --      constructor-headed, so the hcomp is not pushed

  -- exp4-fixed-dom-naive : (i : I)
  --   → exp4-fixed-dom i ≡ ((x : El A) → El (hcomp (λ k → λ { (i = i0) → pB k x ; (i = i1) → B x }) (B x)))
  -- exp4-fixed-dom-naive i = refl
  --   ✗  domain as in exp3-fixed-dom-naive   (t) and (a)

  -- exp4-closed-dom-naive : (i : I)
  --   → exp4-closed-dom i ≡ ((x : ℕ) → El (hcomp (λ k → λ { (i = i0) → pBℕ k x ; (i = i1) → B₀ x }) (B₀ x)))
  -- exp4-closed-dom-naive i = refl
  --   ✗  codomain as in exp3-closed-dom-naive   (t)

  ----------------------------------------------------------------------
  -- Experiment 5. hcomp {IU} on Π'-headed walls = hcomp on the argument telescope
  -- Is the push of experiment 3 exactly the hcomp on the arguments (A , B)
  -- in  Σ IU (λ X → El X → IU), with nothing extra?  Neutral domain lines,
  -- codomain lines over them, one face or two different faces.
  --
  -- Yes, judgmentally, in both towers, for every face formula and system
  -- (exp5-all-push): Agda's push into Π' is exactly the hcomp on (A , B) in
  -- the telescope.  The transpIU wrappers of the
  -- parametrised tower are not added by the push: the Σ-hcomp produces the
  -- same ones (its second component is a comp in El X → IU, which transports
  -- along the constant IU line).  So whatever is stuck after the push (in
  -- experiments 3 and 4) is already stuck in the hcomp on the arguments.
  ----------------------------------------------------------------------

  postulate
    A''  : IU
    qA   : A ≡ A''                          -- second neutral domain line
    C''  : El A'' → IU
    qC   : PathP (λ k → El (qA k) → IU) (C i0) C''

  -- one face
  exp5-one : (i : I) → IU
  exp5-one i = hcomp (λ k → λ { (i = i0) → Π' (pA k) (C k) }) (Π' A (C i0))

  exp5-one-tel : (i : I) → Tel
  exp5-one-tel i = hcomp {A = Tel} (λ k → λ { (i = i0) → (pA k , C k) }) (A , C i0)

  -- two faces with different lines
  exp5-two : (i : I) → IU
  exp5-two i = hcomp (λ k → λ { (i = i0) → Π' (pA k) (C k) ; (i = i1) → Π' (qA k) (qC k) }) (Π' A (C i0))

  exp5-two-tel : (i : I) → Tel
  exp5-two-tel i = hcomp {A = Tel} (λ k → λ { (i = i0) → (pA k , C k) ; (i = i1) → (qA k , qC k) }) (A , C i0)

  exp5-one-push : (i : I) → exp5-one i ≡ Π' (exp5-one-tel i .fst) (exp5-one-tel i .snd)
  exp5-one-push i = refl

  exp5-two-push : (i : I) → exp5-two i ≡ Π' (exp5-two-tel i .fst) (exp5-two-tel i .snd)
  exp5-two-push i = refl

  exp5-two-dom : (i : I) → dom (exp5-two i) ≡ exp5-two-tel i .fst
  exp5-two-dom i = refl

  exp5-two-cod : (i : I) → PathP (λ _ → El (exp5-two-tel i .fst) → IU) (cod (exp5-two i)) (exp5-two-tel i .snd)
  exp5-two-cod i = refl

  -- the same for every hcomp with Π'-headed walls and base
  exp5-all-push : (φ : I) (w : I → Partial φ Tel) (w₀ : Tel [ φ ↦ w i0 ])
    → hcomp (λ k o → ΠT (w k o)) (ΠT (outS w₀)) ≡ ΠT (hcomp w (outS w₀))
  exp5-all-push φ w w₀ = refl

  -- exp5-control : (i : I) → exp5-two i ≡ Π' A (C i0)
  -- exp5-control i = refl
  --   ✗  control, fails as intended: the hcomp does not collapse to its base,
  --      so the refl checks above are not vacuous

  ----------------------------------------------------------------------
  -- Experiment 6. sqFillIU on squares whose edges are lines of one code
  -- For every code C (all codes exist in both towers), over variables: the
  -- four edges are lines of C, λ j → C (args j), with arbitrary corners and
  -- argument lines.  Is the filler C-headed (head), and is it exactly one
  -- hcomp over a constant open box (the edges themselves, constant in k)
  -- around the naive filler C (…), the filler of the argument square (shape)?
  -- With J (encodeIU / decodeEncodeIU) the shape is expected to fail (c).
  --
  -- Heads: yes, for every code, over variables, in both towers: the outer
  -- hcomp is pushed into C.  Shape: only for the nullary codes, which have no
  -- arguments.  For every code with arguments the filler is not one hcomp over
  -- a constant open box around the naive filler: the walls  decodeEncodeIU l k j
  -- are J on a non-refl line (not constant), and the arguments are  encodeIU l,
  -- the filler of  refl ∙ l  (c).  With the edge rules every shape holds
  -- (Archive/IUParamEdgeExperiments.agda, Archive/IUExperiments.agda).
  ----------------------------------------------------------------------

  -- same head (the edge towers export this; here it is local)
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

  exp6-ℕ'-head : (i j : I)
    → sameHead (ℕ') (sqFillIU {ℕ'} refl refl refl refl i j)
  exp6-ℕ'-head i j = tt

  -- both sides reduce to the constant: no arguments to encode, and the box over
  -- a closed nullary code reduces away
  exp6-ℕ'-shape : (i j : I)
    → sqFillIU {ℕ'} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → ℕ' ; (i = i1) → ℕ' ; (j = i0) → ℕ' ; (j = i1) → ℕ' })
            (ℕ')
  exp6-ℕ'-shape i j = refl

  exp6-IU'-head : (i j : I)
    → sameHead (IU') (sqFillIU {IU'} refl refl refl refl i j)
  exp6-IU'-head i j = tt

  -- both sides reduce to the constant, as for ℕ'
  exp6-IU'-shape : (i j : I)
    → sqFillIU {IU'} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → IU' ; (i = i1) → IU' ; (j = i0) → IU' ; (j = i1) → IU' })
            (IU')
  exp6-IU'-shape i j = refl

  exp6-⊥'-head : (i j : I)
    → sameHead (⊥') (sqFillIU {⊥'} refl refl refl refl i j)
  exp6-⊥'-head i j = tt

  -- both sides reduce to the constant, as for ℕ'
  exp6-⊥'-shape : (i j : I)
    → sqFillIU {⊥'} refl refl refl refl i j
    ≡ hcomp (λ k → λ { (i = i0) → ⊥' ; (i = i1) → ⊥' ; (j = i0) → ⊥' ; (j = i1) → ⊥' })
            (⊥')
  exp6-⊥'-shape i j = refl

  exp6-El'-head : {x₀₀ x₀₁ x₁₀ x₁₁ : IU₀}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → sameHead (El' x₀₀) (sqFillIU (λ j → El' (xl j)) (λ j → El' (xr j)) (λ i → El' (xu i)) (λ i → El' (xd i)) i j)
  exp6-El'-head xl xr xu xd i j = tt

  -- exp6-El'-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : IU₀}
  --   → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
  --   → (i j : I)
  --   → sqFillIU (λ j → El' (xl j)) (λ j → El' (xr j)) (λ i → El' (xu i)) (λ i → El' (xd i)) i j
  --   ≡ hcomp (λ k → λ { (i = i0) → El' (xl j) ; (i = i1) → El' (xr j) ; (j = i0) → El' (xu i) ; (j = i1) → El' (xd i) })
  --           (El' (sqFillIUEl IU' xl xr xu xd i j))
  -- exp6-El'-shape xl xr xu xd i j = refl
  --   ✗  the walls  decodeEncodeIU l k j  are J on the non-refl line l: a comp whose
  --      own walls vary in k (… (k ∨ …)), not the constant edge;  inside, encodeIU l
  --      is the filler of refl ∙ l, not l   (c), and (t)

  exp6-Π-head : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
      {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
    → (i j : I)
    → sameHead (Π' x₀₀ y₀₀) (sqFillIU (λ j → Π' (xl j) (yl j)) (λ j → Π' (xr j) (yr j))
                 (λ i → Π' (xu i) (yu i)) (λ i → Π' (xd i) (yd i)) i j)
  exp6-Π-head xl yl xr yr xu yu xd yd i j = tt

  -- exp6-Π-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
  --     {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
  --   → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
  --   → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
  --   → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
  --   → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
  --   → (i j : I)
  --   → sqFillIU (λ j → Π' (xl j) (yl j)) (λ j → Π' (xr j) (yr j))
  --                (λ i → Π' (xu i) (yu i)) (λ i → Π' (xd i) (yd i)) i j
  --   ≡ hcomp (λ k → λ { (i = i0) → Π' (xl j) (yl j) ; (i = i1) → Π' (xr j) (yr j) ; (j = i0) → Π' (xu i) (yu i) ; (j = i1) → Π' (xd i) (yd i) })
  --           (let s = SqFillΣW IU El IU (sqFillIU {x₀₀}) (λ x → sqFillIU {y₀₀ x})
  --                   (λ j → (xl j , yl j)) (λ j → (xr j , yr j)) (λ i → (xu i , yu i)) (λ i → (xd i , yd i)) i j
  --        in Π' (s .fst) (s .snd))
  -- exp6-Π-shape xl yl xr yr xu yu xd yd i j = refl
  --   ✗  the walls  decodeEncodeIU l k j  are J on the non-refl line l: a comp whose
  --      own walls vary in k (… (k ∨ …)), not the constant edge;  inside, encodeIU l
  --      is the filler of refl ∙ l, not l   (c), and (t)

  exp6-Σ-head : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
      {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
    → (i j : I)
    → sameHead (Σ' x₀₀ y₀₀) (sqFillIU (λ j → Σ' (xl j) (yl j)) (λ j → Σ' (xr j) (yr j))
                 (λ i → Σ' (xu i) (yu i)) (λ i → Σ' (xd i) (yd i)) i j)
  exp6-Σ-head xl yl xr yr xu yu xd yd i j = tt

  -- exp6-Σ-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
  --     {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
  --   → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
  --   → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
  --   → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
  --   → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
  --   → (i j : I)
  --   → sqFillIU (λ j → Σ' (xl j) (yl j)) (λ j → Σ' (xr j) (yr j))
  --                (λ i → Σ' (xu i) (yu i)) (λ i → Σ' (xd i) (yd i)) i j
  --   ≡ hcomp (λ k → λ { (i = i0) → Σ' (xl j) (yl j) ; (i = i1) → Σ' (xr j) (yr j) ; (j = i0) → Σ' (xu i) (yu i) ; (j = i1) → Σ' (xd i) (yd i) })
  --           (let s = SqFillΣW IU El IU (sqFillIU {x₀₀}) (λ x → sqFillIU {y₀₀ x})
  --                   (λ j → (xl j , yl j)) (λ j → (xr j , yr j)) (λ i → (xu i , yu i)) (λ i → (xd i , yd i)) i j
  --        in Σ' (s .fst) (s .snd))
  -- exp6-Σ-shape xl yl xr yr xu yu xd yd i j = refl
  --   ✗  the walls  decodeEncodeIU l k j  are J on the non-refl line l: a comp whose
  --      own walls vary in k (… (k ∨ …)), not the constant edge;  inside, encodeIU l
  --      is the filler of refl ∙ l, not l   (c), and (t)

  exp6-⊎-head : {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : y₀₀ ≡ y₀₁) (xr : x₁₀ ≡ x₁₁) (yr : y₁₀ ≡ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : y₀₀ ≡ y₁₀) (xd : x₀₁ ≡ x₁₁) (yd : y₀₁ ≡ y₁₁)
    → (i j : I)
    → sameHead (x₀₀ ⊎' y₀₀) (sqFillIU (λ j → xl j ⊎' yl j) (λ j → xr j ⊎' yr j)
                 (λ i → xu i ⊎' yu i) (λ i → xd i ⊎' yd i) i j)
  exp6-⊎-head xl yl xr yr xu yu xd yd i j = tt

  -- exp6-⊎-shape : {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : IU}
  --   → (xl : x₀₀ ≡ x₀₁) (yl : y₀₀ ≡ y₀₁) (xr : x₁₀ ≡ x₁₁) (yr : y₁₀ ≡ y₁₁)
  --   → (xu : x₀₀ ≡ x₁₀) (yu : y₀₀ ≡ y₁₀) (xd : x₀₁ ≡ x₁₁) (yd : y₀₁ ≡ y₁₁)
  --   → (i j : I)
  --   → sqFillIU (λ j → xl j ⊎' yl j) (λ j → xr j ⊎' yr j)
  --                (λ i → xu i ⊎' yu i) (λ i → xd i ⊎' yd i) i j
  --   ≡ hcomp (λ k → λ { (i = i0) → xl j ⊎' yl j ; (i = i1) → xr j ⊎' yr j ; (j = i0) → xu i ⊎' yu i ; (j = i1) → xd i ⊎' yd i })
  --           (sqFillIU xl xr xu xd i j ⊎' sqFillIU yl yr yu yd i j)
  -- exp6-⊎-shape xl yl xr yr xu yu xd yd i j = refl
  --   ✗  the walls  decodeEncodeIU l k j  are J on the non-refl line l: a comp whose
  --      own walls vary in k (… (k ∨ …)), not the constant edge;  inside, encodeIU l
  --      is the filler of refl ∙ l, not l   (c), and (t)

  exp6-PathP-head : {x₀₀ x₀₁ x₁₀ x₁₁ : I → IU}
      {y₀₀ : El (x₀₀ i0)} {y₀₁ : El (x₀₁ i0)} {y₁₀ : El (x₁₀ i0)} {y₁₁ : El (x₁₁ i0)}
      {z₀₀ : El (x₀₀ i1)} {z₀₁ : El (x₀₁ i1)} {z₁₀ : El (x₁₀ i1)} {z₁₁ : El (x₁₁ i1)}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j i0)) y₀₀ y₀₁) (zl : PathP (λ j → El (xl j i1)) z₀₀ z₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j i0)) y₁₀ y₁₁) (zr : PathP (λ j → El (xr j i1)) z₁₀ z₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i i0)) y₀₀ y₁₀) (zu : PathP (λ i → El (xu i i1)) z₀₀ z₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i i0)) y₀₁ y₁₁) (zd : PathP (λ i → El (xd i i1)) z₀₁ z₁₁)
    → (i j : I)
    → sameHead (PathP' x₀₀ y₀₀ z₀₀) (sqFillIU (λ j → PathP' (xl j) (yl j) (zl j)) (λ j → PathP' (xr j) (yr j) (zr j))
                 (λ i → PathP' (xu i) (yu i) (zu i)) (λ i → PathP' (xd i) (yd i) (zd i)) i j)
  exp6-PathP-head xl yl zl xr yr zr xu yu zu xd yd zd i j = tt

  -- -- the line filler of the PathP' clause
  -- lineFill : (A₀₀ : I → IU) → SqFillFrom A₀₀
  -- lineFill A₀₀ l' r' u' d' i j k = sqFillIU {A₀₀ k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j
  -- 
  -- exp6-PathP-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : I → IU}
  --     {y₀₀ : El (x₀₀ i0)} {y₀₁ : El (x₀₁ i0)} {y₁₀ : El (x₁₀ i0)} {y₁₁ : El (x₁₁ i0)}
  --     {z₀₀ : El (x₀₀ i1)} {z₀₁ : El (x₀₁ i1)} {z₁₀ : El (x₁₀ i1)} {z₁₁ : El (x₁₁ i1)}
  --   → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j i0)) y₀₀ y₀₁) (zl : PathP (λ j → El (xl j i1)) z₀₀ z₀₁)
  --   → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j i0)) y₁₀ y₁₁) (zr : PathP (λ j → El (xr j i1)) z₁₀ z₁₁)
  --   → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i i0)) y₀₀ y₁₀) (zu : PathP (λ i → El (xu i i1)) z₀₀ z₁₀)
  --   → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i i0)) y₀₁ y₁₁) (zd : PathP (λ i → El (xd i i1)) z₀₁ z₁₁)
  --   → (i j : I)
  --   → sqFillIU (λ j → PathP' (xl j) (yl j) (zl j)) (λ j → PathP' (xr j) (yr j) (zr j))
  --                (λ i → PathP' (xu i) (yu i) (zu i)) (λ i → PathP' (xd i) (yd i) (zd i)) i j
  --   ≡ hcomp (λ k → λ { (i = i0) → PathP' (xl j) (yl j) (zl j) ; (i = i1) → PathP' (xr j) (yr j) (zr j) ; (j = i0) → PathP' (xu i) (yu i) (zu i) ; (j = i1) → PathP' (xd i) (yd i) (zd i) })
  --           (let s = SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) (lineFill x₀₀)
  --                   (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
  --                   (λ j → (xl j , (yl j , zl j))) (λ j → (xr j , (yr j , zr j)))
  --                   (λ i → (xu i , (yu i , zu i))) (λ i → (xd i , (yd i , zd i))) i j
  --        in PathP' (s .fst) (s .snd .fst) (s .snd .snd))
  -- exp6-PathP-shape xl yl zl xr yr zr xu yu zu xd yd zd i j = refl
  --   ✗  the walls  decodeEncodeIU l k j  are J on the non-refl line l: a comp whose
  --      own walls vary in k (… (k ∨ …)), not the constant edge;  inside, encodeIU l
  --      is the filler of refl ∙ l, not l   (c), and (t)

  -- -- control: without the hcomp it fails, so the shape checks are not vacuous
  -- exp6-Π-control : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
  --     {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
  --   → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
  --   → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
  --   → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
  --   → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
  --   → (i j : I)
  --   → sqFillIU (λ j → Π' (xl j) (yl j)) (λ j → Π' (xr j) (yr j))
  --                (λ i → Π' (xu i) (yu i)) (λ i → Π' (xd i) (yd i)) i j
  --   ≡ (let s = SqFillΣW IU El IU (sqFillIU {x₀₀}) (λ x → sqFillIU {y₀₀ x})
  --                   (λ j → (xl j , yl j)) (λ j → (xr j , yr j)) (λ i → (xu i , yu i)) (λ i → (xd i , yd i)) i j
  --        in Π' (s .fst) (s .snd))
  -- exp6-Π-control xl yl xr yr xu yu xd yd i j = refl
  --   ✗  ≈323k-line residual (110 s, 5.8 GB), as exp1-NN-dom   (c), and (t)

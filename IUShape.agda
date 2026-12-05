{-# OPTIONS --cubical=no-glue #-}

-- Experiment 6. sqFillIU on squares whose edges are lines of one code
-- For every code C, over variables: the four edges are lines of C,
-- λ j → C (args j), with arbitrary corners and argument lines.  Is the
-- filler C-headed (head), and is it exactly one hcomp over a constant open
-- box (the edges themselves, constant in k) around the naive filler C (…),
-- the filler of the argument square (shape)?
--
-- Yes, for every code, over variables:
--     sqFillIU (λ j → C (args l j)) … i j
--       ≡ hcomp (λ k → λ { (i = i0) → C (args l j) ; … }) (C (naive i j))
-- where naive is the filler the C clause uses on the argument square:
-- SqFillΣW for Π'/Σ', SqFillΣFrom with the line filler for PathP',
-- componentwise sqFillIU for ⊎', the previous level's filler for El'.  So the
-- filler is C-headed (the hcomp is pushed into C), and it differs from the
-- naive filler by exactly one hcomp over a constant open box: its walls are
-- the edges.  For nullary codes the box is closed and reduces away.  Without
-- the hcomp the comparison fails (exp6-Π-control): that hcomp is all that is
-- left, and an hcomp unit law (a) would remove it.
--
-- Obstruction (a): there is no constant-system rule for hcomp on a data type
-- with a neutral base,  hcomp [φ ↦ a] a ≠ a,  even for ℕ.
--
-- Results (✓ holds judgmentally, ✗ fails), on the tower of IU.agda:
--     exp6-ℕ'-head      ✓      exp6-ℕ'-shape      ✓
--     exp6-IU'-head     ✓      exp6-IU'-shape     ✓
--     exp6-⊥'-head      ✓      exp6-⊥'-shape      ✓
--     exp6-El'-head     ✓      exp6-El'-shape     ✓
--     exp6-Π-head       ✓      exp6-Π-shape       ✓
--     exp6-Σ-head       ✓      exp6-Σ-shape       ✓
--     exp6-⊎-head       ✓      exp6-⊎-shape       ✓
--     exp6-PathP-head   ✓      exp6-PathP-shape   ✓
--     exp6-Π-control    ✗
-- A check that passes is live code; a check that fails is commented out,
-- followed by the residual Agda reported (✗).  Checked with
-- agda-cubical-uip-dev (2.9.0-a081e3f).  The same experiment on the
-- parametrised tower is in Archive/IUParamEdgeExperiments.agda, the same for
-- the data types in SqFillShape.agda, and experiments 0-5 on this tower in
-- Archive/IUExperiments.agda.

open import Helper
open import Agda.Builtin.Sigma
open import SqFillDef
open import SqFillWGeneral using (SqFillΣW)
open import SqFillSigma using (SqFillΣFrom; SqFillSigma)
open import IU

module IUShape where
  -- the universe at level 1, over level 0
  open L1

  IU₀ : Type
  IU₀ = L0.IU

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

  -- both sides reduce to the constant: an hcomp over a closed nullary code does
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

  exp6-El'-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : IU₀}
    → (xl : x₀₀ ≡ x₀₁) (xr : x₁₀ ≡ x₁₁) (xu : x₀₀ ≡ x₁₀) (xd : x₀₁ ≡ x₁₁)
    → (i j : I)
    → sqFillIU (λ j → El' (xl j)) (λ j → El' (xr j)) (λ i → El' (xu i)) (λ i → El' (xd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → El' (xl j) ; (i = i1) → El' (xr j) ; (j = i0) → El' (xu i) ; (j = i1) → El' (xd i) })
            (El' (sqFillIUEl IU' xl xr xu xd i j))
  exp6-El'-shape xl xr xu xd i j = refl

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

  exp6-Π-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
      {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
    → (i j : I)
    → sqFillIU (λ j → Π' (xl j) (yl j)) (λ j → Π' (xr j) (yr j))
                 (λ i → Π' (xu i) (yu i)) (λ i → Π' (xd i) (yd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → Π' (xl j) (yl j) ; (i = i1) → Π' (xr j) (yr j) ; (j = i0) → Π' (xu i) (yu i) ; (j = i1) → Π' (xd i) (yd i) })
            (let s = SqFillΣW IU El IU (sqFillIU {x₀₀}) (λ x → sqFillIU {y₀₀ x})
                    (λ j → (xl j , yl j)) (λ j → (xr j , yr j)) (λ i → (xu i , yu i)) (λ i → (xd i , yd i)) i j
         in Π' (s .fst) (s .snd))
  exp6-Π-shape xl yl xr yr xu yu xd yd i j = refl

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

  exp6-Σ-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : IU} {y₀₀ : El x₀₀ → IU} {y₀₁ : El x₀₁ → IU}
      {y₁₀ : El x₁₀ → IU} {y₁₁ : El x₁₁ → IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j) → IU) y₀₀ y₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j) → IU) y₁₀ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i) → IU) y₀₀ y₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i) → IU) y₀₁ y₁₁)
    → (i j : I)
    → sqFillIU (λ j → Σ' (xl j) (yl j)) (λ j → Σ' (xr j) (yr j))
                 (λ i → Σ' (xu i) (yu i)) (λ i → Σ' (xd i) (yd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → Σ' (xl j) (yl j) ; (i = i1) → Σ' (xr j) (yr j) ; (j = i0) → Σ' (xu i) (yu i) ; (j = i1) → Σ' (xd i) (yd i) })
            (let s = SqFillΣW IU El IU (sqFillIU {x₀₀}) (λ x → sqFillIU {y₀₀ x})
                    (λ j → (xl j , yl j)) (λ j → (xr j , yr j)) (λ i → (xu i , yu i)) (λ i → (xd i , yd i)) i j
         in Σ' (s .fst) (s .snd))
  exp6-Σ-shape xl yl xr yr xu yu xd yd i j = refl

  exp6-⊎-head : {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : y₀₀ ≡ y₀₁) (xr : x₁₀ ≡ x₁₁) (yr : y₁₀ ≡ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : y₀₀ ≡ y₁₀) (xd : x₀₁ ≡ x₁₁) (yd : y₀₁ ≡ y₁₁)
    → (i j : I)
    → sameHead (x₀₀ ⊎' y₀₀) (sqFillIU (λ j → xl j ⊎' yl j) (λ j → xr j ⊎' yr j)
                 (λ i → xu i ⊎' yu i) (λ i → xd i ⊎' yd i) i j)
  exp6-⊎-head xl yl xr yr xu yu xd yd i j = tt

  exp6-⊎-shape : {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : IU}
    → (xl : x₀₀ ≡ x₀₁) (yl : y₀₀ ≡ y₀₁) (xr : x₁₀ ≡ x₁₁) (yr : y₁₀ ≡ y₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : y₀₀ ≡ y₁₀) (xd : x₀₁ ≡ x₁₁) (yd : y₀₁ ≡ y₁₁)
    → (i j : I)
    → sqFillIU (λ j → xl j ⊎' yl j) (λ j → xr j ⊎' yr j)
                 (λ i → xu i ⊎' yu i) (λ i → xd i ⊎' yd i) i j
    ≡ hcomp (λ k → λ { (i = i0) → xl j ⊎' yl j ; (i = i1) → xr j ⊎' yr j ; (j = i0) → xu i ⊎' yu i ; (j = i1) → xd i ⊎' yd i })
            (sqFillIU xl xr xu xd i j ⊎' sqFillIU yl yr yu yd i j)
  exp6-⊎-shape xl yl xr yr xu yu xd yd i j = refl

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

  -- the line filler of the PathP' clause
  lineFill : (A₀₀ : I → IU) → SqFillFrom A₀₀
  lineFill A₀₀ l' r' u' d' i j k = sqFillIU {A₀₀ k} (λ j → l' j k) (λ j → r' j k) (λ i → u' i k) (λ i → d' i k) i j

  exp6-PathP-shape : {x₀₀ x₀₁ x₁₀ x₁₁ : I → IU}
      {y₀₀ : El (x₀₀ i0)} {y₀₁ : El (x₀₁ i0)} {y₁₀ : El (x₁₀ i0)} {y₁₁ : El (x₁₁ i0)}
      {z₀₀ : El (x₀₀ i1)} {z₀₁ : El (x₀₁ i1)} {z₁₀ : El (x₁₀ i1)} {z₁₁ : El (x₁₁ i1)}
    → (xl : x₀₀ ≡ x₀₁) (yl : PathP (λ j → El (xl j i0)) y₀₀ y₀₁) (zl : PathP (λ j → El (xl j i1)) z₀₀ z₀₁)
    → (xr : x₁₀ ≡ x₁₁) (yr : PathP (λ j → El (xr j i0)) y₁₀ y₁₁) (zr : PathP (λ j → El (xr j i1)) z₁₀ z₁₁)
    → (xu : x₀₀ ≡ x₁₀) (yu : PathP (λ i → El (xu i i0)) y₀₀ y₁₀) (zu : PathP (λ i → El (xu i i1)) z₀₀ z₁₀)
    → (xd : x₀₁ ≡ x₁₁) (yd : PathP (λ i → El (xd i i0)) y₀₁ y₁₁) (zd : PathP (λ i → El (xd i i1)) z₀₁ z₁₁)
    → (i j : I)
    → sqFillIU (λ j → PathP' (xl j) (yl j) (zl j)) (λ j → PathP' (xr j) (yr j) (zr j))
                 (λ i → PathP' (xu i) (yu i) (zu i)) (λ i → PathP' (xd i) (yd i) (zd i)) i j
    ≡ hcomp (λ k → λ { (i = i0) → PathP' (xl j) (yl j) (zl j) ; (i = i1) → PathP' (xr j) (yr j) (zr j) ; (j = i0) → PathP' (xu i) (yu i) (zu i) ; (j = i1) → PathP' (xd i) (yd i) (zd i) })
            (let s = SqFillΣFrom (I → IU) (λ A → Σ (El (A i0)) (λ _ → El (A i1))) (lineFill x₀₀)
                    (λ A → SqFillSigma (El (A i0)) (sqFillIUEl (A i0)) (λ _ → El (A i1)) (λ _ → sqFillIUEl (A i1)))
                    (λ j → (xl j , (yl j , zl j))) (λ j → (xr j , (yr j , zr j)))
                    (λ i → (xu i , (yu i , zu i))) (λ i → (xd i , (yd i , zd i))) i j
         in PathP' (s .fst) (s .snd .fst) (s .snd .snd))
  exp6-PathP-shape xl yl zl xr yr zr xu yu zu xd yd zd i j = refl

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
  --   ✗  the domain is  hcomp (constant walls xl j …) (sqFillIU (λ j → xl j) …)
  --      ≠  sqFillIU xl xr xu xd i j:  (a); exactly the one hcomp of exp6-Π-shape

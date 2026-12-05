{-# OPTIONS --cubical=no-glue #-}

open import SqFillDef
open import Helper
open import Agda.Builtin.Sigma


module SqFillWGeneral where

  -- Squares in  Σ S (λ s → P s → W)  ("one layer of a W-type").
  --
  -- The hypotheses are only asked for at the top-left corner (s₀₀ , w₀₀):
  -- square filling in S from s₀₀, and in W from every w₀₀ x.  When W is
  -- the inductive type being defined (W S P itself, or IU with S = IU,
  -- P = El), these are the recursive calls
  --     sqFill {s₀₀}       and       λ x → sqFill {w₀₀ x},
  -- which are structurally smaller than the corner  sup s₀₀ w₀₀  /
  -- Π' s₀₀ w₀₀,  so the caller passes the termination checker.
  --
  -- Unlike SqFillSigma (SqFillΣFrom), the second component is never
  -- transported as a function: the codomains are precomposed with
  -- transports in P (lub' p = w₀₀ (transport … p)), so the inner square
  -- starts at the corner  w₀₀ (p00 ps)  and the recursion stays on w₀₀.
  -- Via SqFillΣFrom + SqFillPi one would need SqFill (P s → W) at the
  -- transported corner sqs i j, i.e. a non-structural recursive call.
  -- (SqFillΣFrom is fine when the fibre does not mention W.)
  module _ {ℓS ℓP ℓW} (S : Type ℓS) (P : S → Type ℓP) (W : Type ℓW) where

    SqFillΣW : {s₀₀ : S} {w₀₀ : P s₀₀ → W}
             → SqFillFrom s₀₀
             → ((x : P s₀₀) → SqFillFrom (w₀₀ x))
             → SqFillFrom {A = Σ S (λ s → P s → W)} (s₀₀ , w₀₀)
    SqFillΣW {s₀₀} {lub} sqFillS sqFillW {ld} l {ru} {rd} r u d i j = filledSquare i j
        where
          sqs = sqFillS (cong fst l) (cong fst r) (cong fst u) (cong fst d)

          spread : (i j i' j' : I) → sqs i j ≡ sqs i' j'
          spread i j i' j' k = sqs (if k then i' else i end) (if k then j' else j end)

          B : S → Type (ℓP ⊔ ℓW)
          B s = P s → W

          p00 : P (sqs i j) → P (sqs i0 i0)
          p00 p = transport (λ k → P (spread i0 i0 i j (~ k))) p

          lub' : P (sqs i j) → W
          lub' p = lub (transport (λ k → P (spread i0 i0 i j (~ k))) p)
          LemmaLU : PathP (λ k → B (spread i0 i0 i j k)) lub lub'
          LemmaLU k p = lub (transp (λ l → P (spread i0 i0 i j (~ l ∧ k))) (~ k) p)

          ldb : B (sqs i0 i1)
          ldb = ld .snd
          ldb' : B (sqs i j)
          ldb' p = ldb (transport (λ k → P (spread i0 i1 i j (~ k))) p)
          LemmaLD : PathP (λ k → B (spread i0 i1 i j k)) ldb ldb'
          LemmaLD k p = ldb (transp (λ l → P (spread i0 i1 i j (~ l ∧ k))) (~ k) p)

          lb : PathP (λ k → B (spread i0 i0 i0 i1 k)) lub ldb
          lb = cong snd l
          lb' : lub' ≡ ldb'
          lb' j' p = lb j' (transport (λ k → P (spread i0 j' i j (~ k))) p)
          LemmaL : PathP (λ k' → PathP (λ k → B (spread (k' ∧ i) (k' ∧ j) (k' ∧ i) (~ k' ∨ j) k)) (LemmaLU k') (LemmaLD k')) lb lb'
          LemmaL k j' p = lb j' (transp (λ l → P (spread i0 j' i j (~ l ∧ k))) (~ k) p)

          rub : B (sqs i1 i0)
          rub = snd ru
          rub' : B (sqs i j)
          rub' p = rub (transport (λ k → P (spread i1 i0 i j (~ k))) p)
          LemmaRU : PathP (λ k → B (spread i1 i0 i j k)) rub rub'
          LemmaRU k p = rub (transp (λ l → P (spread i1 i0 i j (~ l ∧ k))) (~ k) p)

          rdb : B (sqs i1 i1)
          rdb = snd rd
          rdb' : B (sqs i j)
          rdb' p = rdb (transport (λ k → P (spread i1 i1 i j (~ k))) p)
          LemmaRD : PathP (λ k → B (spread i1 i1 i j k)) rdb rdb'
          LemmaRD k p = rdb (transp (λ l → P (spread i1 i1 i j (~ l ∧ k))) (~ k) p)

          rb : PathP (λ j → B (sqs i1 j)) rub rdb
          rb = cong snd r
          rb' : rub' ≡ rdb'
          rb' j' p = rb j' (transp (λ k → P (spread i1 j' i j (~ k))) i0 p)
          LemmaR : PathP (λ k' → PathP (λ k → B (spread (~ k' ∨ i) (k' ∧ j) (~ k' ∨ i) (~ k' ∨ j) k)) (LemmaRU k') (LemmaRD k')) rb rb'
          LemmaR k j' p = rb j' (transp (λ l → P (spread i1 j' i j (~ l ∧ k))) (~ k) p)

          ub : PathP (λ i → B (sqs i i0)) lub rub
          ub = cong snd u
          ub' : lub' ≡ rub'
          ub' i' p = ub i' (transport ((λ k → P (spread i' i0 i j (~ k)))) p)
          LemmaU : PathP (λ k' → PathP (λ k → B (spread (k' ∧ i) (k' ∧ j) (~ k' ∨ i) (k' ∧ j) k)) (LemmaLU k') (LemmaRU k')) ub ub'
          LemmaU k i' p = ub i' (transp (λ l → P (spread i' i0 i j (~ l ∧ k))) (~ k) p)

          db : PathP (λ i → B (sqs i i1)) ldb rdb
          db = cong snd d
          db' : ldb' ≡ rdb'
          db' i' p = db i' (transport ((λ k → P (spread i' i1 i j (~ k)))) p)
          LemmaD : PathP (λ k' → PathP (λ k → B (spread (k' ∧ i) (~ k' ∨ j) (~ k' ∨ i) (~ k' ∨ j) k)) (LemmaLD k') (LemmaRD k')) db db'
          LemmaD k i' p = db i' (transp (λ l → P (spread i' i1 i j (~ l ∧ k))) (~ k) p)

          filledSquare : PathP (λ i → u i ≡ d i) l r
          filledSquare i' j' .fst = sqFillS (cong fst l) (cong fst r) (cong fst u) (cong fst d) i' j'
          filledSquare i' j' .snd =
            comp (λ k → B (spread i j i' j' k)) (λ where
              k (i' = i0) → LemmaL (~ k) j'
              k (i' = i1) → LemmaR (~ k) j'
              k (j' = i0) → LemmaU (~ k) i'
              k (j' = i1) → LemmaD (~ k) i') (λ ps → sqFillW (p00 ps) (λ j → lb' j ps) (λ j → rb' j ps) (λ i → ub' i ps) (λ i → db' i ps) i' j')

    -- With unrestricted hypotheses (the previous interface).
    SqFillWGeneral : SqFill S → SqFill W → SqFill (Σ S (λ s → P s → W))
    SqFillWGeneral sqFillS sqFillW {s₀₀ , w₀₀} =
      SqFillΣW (sqFillS {s₀₀}) (λ x → sqFillW {w₀₀ x})

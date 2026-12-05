-- If you are running mainline Agda, use --cubical
{-# OPTIONS --cubical=no-glue #-}

module SqFill where
  open import SqFillPi public
  open import SqFillSigma public
  open import SqFillProduct public
  open import SqFillCoproduct public
  open import SqFillPath public
  open import SqFillUnit public
  open import SqFillBool public
  open import SqFillNat public
  open import SqFillList public
  open import SqFillMaybe public
  open import SqFillW public

  {-# BUILTIN SQFILLPI SqFillPi #-}
  {-# BUILTIN SQFILLSIGMA SqFillSigma #-}
  {-# BUILTIN SQFILLPRODUCT SqFillProduct #-}
  {-# BUILTIN SQFILLPATH SqFillPath #-}
  {-# BUILTIN SQFILLPATHP SqFillPathP #-}

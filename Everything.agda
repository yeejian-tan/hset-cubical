{-# OPTIONS --cubical=no-glue #-}

module Everything where

-- Definition of SqFill
import SqFillDef

-- All preservation proofs for SqFill
import SqFill 
-- All preservation proofs for SqPFill
import SqPFill
-- The inductive-recursive universe IU of sets. 
-- IU also has the SqFill property.
import IU

-- Experiments
-- On squares whose edges are lines of one constructor, the
-- filler is the naive one (filling the arguments, then 
-- applying the constructor) up to one irregular hcomp.
import IUShape     -- the codes of IU
import SqFillShape -- the data types

import Misc


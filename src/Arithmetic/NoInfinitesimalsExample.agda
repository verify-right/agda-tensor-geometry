{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.NoInfinitesimals and Arithmetic.NoInfinitesimalsTower.
--
-- In K = ℚ[√2][√5] (Arithmetic.RadicalTowerOrderExample) an element below
-- every positive rational is nonpositive. In ℚ × ℚ with the lexicographic
-- order the same inference fails.
module Arithmetic.NoInfinitesimalsExample where

open import Arithmetic.NoInfinitesimals
open import Arithmetic.NoInfinitesimalsTower
open import Arithmetic.RadicalTowerOrderExample using (good; T; s5)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_)
open import Relation.Nullary using (¬_)

-- Instances.
ℚ-instance : NoInfinitesimals ℚ-group (λ q → q)
ℚ-instance = ℚ-noinf

open Level T using (K; embedding)

tower-instance : NoInfinitesimals (Lengths.group K embedding) (Embedding.ι embedding)
tower-instance = radical-noinf _ good

-- √5 has a rational upper bound in K.
bound-√5 : ℚ
bound-√5 = proj₁ (radical-bounded _ good s5)

-- The inference fails in a lexicographically ordered group.
no-instance : ¬ NoInfinitesimals lex-group lex-ι
no-instance = lex-counterexample

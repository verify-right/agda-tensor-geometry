{-# OPTIONS --safe --without-K #-}
-- Rank of the jet matrix over 𝔽₂ (`Algebra.JetRankSmith`, `Algebra.JetShift`, `Algebra.JetBlock`).
--   diag(1, t²) at L = 4: the jet matrix T₄ has determinantal rank 4 + 2 = 6 = jetDim;
--   Tp 4 (t²) is a partial permutation matrix with 4 ∸ 2 = 2 ones.
module Algebra.JetRankSmithExample where

open import Data.Fin.Properties using (_≟_)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.F2 using (isField; inverse; nontrivial)
open import Algebra.Polynomial.Base isField using (polyRing; Ring)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfileExample using (diag12)
open import Algebra.SpecializationProfile isField _≟_ inverse nontrivial using (T)
open import Algebra.UniformizerValuation polyRing using (πpow)
open import Algebra.SmithShape polyRing using (normal; Result)
open import Algebra.JetImage isField _≟_ inverse nontrivial using (jetDim)
open import Algebra.JetRank isField using (RankIs)
open import Algebra.JetToeplitz isField using () renaming (T to JT)
open import Algebra.JetRankSmith isField _≟_ inverse nontrivial using (jet-rank-result)
open import Algebra.JetShift isField _≟_ inverse nontrivial using (Tp-shift-pp)
open import Algebra.JetBlock isField _≟_ inverse nontrivial using (Tp)
open import Matrix.PartialPermutation Ring using (PP)

diag12-jet-rank : RankIs (JT 4 diag12) (jetDim (normal (smith diag12)) 4)
diag12-jet-rank = jet-rank (smith diag12)
  where
  -- For every Smith form of diag12; `smith` is not evaluated.
  jet-rank : (r : Result diag12) → RankIs (JT 4 diag12) (jetDim (normal r) 4)
  jet-rank r = jet-rank-result 4 r

shift-pp : PP (Tp 4 (πpow T 2)) 2
shift-pp = Tp-shift-pp 4 2

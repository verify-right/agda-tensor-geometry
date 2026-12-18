{-# OPTIONS --safe --without-K #-}
-- Rank defects of a base change, computed in the divisor lattice of p^a q^b.
--
-- Model. The divisors (a, b) of p^a q^b with val = a + b are the subgroups of a cyclic group of that order,
-- valued by length. Fix c = (1, 1) and the down-set ↓c of subgroups of the order-pq part. The adjunction `HN.MeetJoinAdjunction`
-- gives two defects with rank budget 1 (`HN.AdjunctionDefect`):
--     counit defect  δ(x) = val x − val (x ∧ c)   the rank discarded by restricting to ↓c,
--     unit defect    η(x) = val (x ∨ c) − val x   the rank added by completing to ↑c.
-- Values at x = (3, 2): δ x = 5 − 2 = 3 and η x = 0; at x = (0, 0): δ x = 0 and η x = 2. `δ-below` and `η-above`
-- are the vanishing statements of `HN.MeetJoinAdjunction`. The numbers are computed by evaluation.
-- Scope: an abstract valued-lattice model; no module-theoretic base change is constructed.
module Presentation.BaseChangeDefect where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base using (ℤ; +_; 0ℤ)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
import Relation.Binary.Lattice.Bundles as LB
import Lattice.ExponentVectors
module E2 = Lattice.ExponentVectors 2
open E2 using (Exp; L; exponent-valuation)
import HN.MeetJoinAdjunction L as MJ

pt : ℕ → ℕ → Exp
pt a b fz = a
pt a b (fs fz) = b

c : Exp
c = pt 1 1

open MJ.Core exponent-valuation c

δ-big : Meet.δ (pt 3 2) ≡ + 3
δ-big = PE.refl

η-big : Join.η (pt 3 2) ≡ + 0
η-big = PE.refl

δ-bot : Meet.δ (pt 0 0) ≡ + 0
δ-bot = PE.refl

η-bot : Join.η (pt 0 0) ≡ + 2
η-bot = PE.refl

-- below c the counit defect vanishes, above c the unit defect vanishes
δ-below : Meet.δ c ≡ 0ℤ
δ-below = meet-defect-zero {y = c} (LB.Lattice.refl L {c})

η-above : Join.η c ≡ 0ℤ
η-above = join-defect-zero {y = c} (LB.Lattice.refl L {c})

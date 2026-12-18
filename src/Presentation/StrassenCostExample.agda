{-# OPTIONS --safe --without-K #-}
-- Strassen's cost recurrences on small depths, and the first growth step against the real scheme.
--
-- `table`: for matrix sizes 1, 2, 4, 8, 16, 32 (depth 0 to 5) the counts `mults` and `adds` and the growth
-- bound `E` at B = 1, by evaluation. `one-level`: if all eight entries of x and y are bounded by B, every
-- entry of `strassen x y` (`Algebra.StrassenCorrect` at ℤ) is bounded by E 1 B = 16 B², the first step of
-- the recurrence of `Algebra.StrassenCost`.
module Presentation.StrassenCostExample where

open import Data.Nat.Base using (ℕ; _^_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (ℤ) renaming (_+_ to _+ᶻ_; _-_ to _-ᶻ_; _*_ to _*ᶻ_; -_ to -ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; _∷_; [])
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.HeightCalculus using (Bound; bound-mono; bound-+; bound-*; bound-neg)
open import Algebra.StrassenCost
import Algebra.StrassenCorrect as SC

module Z = SC (CommutativeRing.ring ZP.+-*-commutativeRing)

-- sizes 1, 2, 4, 8, 16, 32: multiplications 1, 7, 49, 343, 2401, 16807; additions 0, 18, 198, 1674, 12870, 94698
table : mults 5 ≡ 16807
table = PE.refl

table-adds : adds 5 ≡ 94698
table-adds = PE.refl

-- the closed form adds k + 6·4^k = 6·7^k at k = 3: 1674 + 384 = 2058 = 6 · 343
table-closed : adds 3 +ₙ 6 *ₙ 4 ^ 3 ≡ 6 *ₙ 7 ^ 3
table-closed = adds-closed 3

-- growth bound at B = 1: 1, 16, 256, 4096, … against the final bound 1, 2, 4, 8, …
table-growth : E 3 1 ≡ 4096
table-growth = PE.refl

table-final : final-bound 3 1 ≡ 8
table-final = PE.refl

open Z.M2

one-level : ∀ {B} (x y : Z.M2) →
  Bound B (a x) → Bound B (b x) → Bound B (c x) → Bound B (d x) →
  Bound B (a y) → Bound B (b y) → Bound B (c y) → Bound B (d y) →
  Bound (E 1 B) (a (Z.strassen x y)) × Bound (E 1 B) (b (Z.strassen x y))
  × Bound (E 1 B) (c (Z.strassen x y)) × Bound (E 1 B) (d (Z.strassen x y))
one-level {B} x y ax bx cx dx ay by cy dy = fix (a (Z.strassen x y)) c11 , fix (b (Z.strassen x y)) (up2 (b (Z.strassen x y)) c12)
  , fix (c (Z.strassen x y)) (up2 (c (Z.strassen x y)) c21) , fix (d (Z.strassen x y)) c22
  where
  S : ℕ
  S = (B +ₙ B) *ₙ (B +ₙ B)
  up : ∀ z → Bound B z → Bound (B +ₙ B) z
  up z h = bound-mono {x = z} (NP.m≤m+n B B) h
  -- the seven products, each bounded by S = (2B)²
  m₁ = bound-* (a x +ᶻ d x) (a y +ᶻ d y) (bound-+ (a x) (d x) ax dx) (bound-+ (a y) (d y) ay dy)
  m₂ = bound-* (c x +ᶻ d x) (a y) (bound-+ (c x) (d x) cx dx) (up (a y) ay)
  m₃ = bound-* (a x) (b y -ᶻ d y) (up (a x) ax) (bound-+ (b y) (-ᶻ d y) by (bound-neg (d y) dy))
  m₄ = bound-* (d x) (c y -ᶻ a y) (up (d x) dx) (bound-+ (c y) (-ᶻ a y) cy (bound-neg (a y) ay))
  m₅ = bound-* (a x +ᶻ b x) (d y) (bound-+ (a x) (b x) ax bx) (up (d y) dy)
  m₆ = bound-* (c x -ᶻ a x) (a y +ᶻ b y) (bound-+ (c x) (-ᶻ a x) cx (bound-neg (a x) ax)) (bound-+ (a y) (b y) ay by)
  m₇ = bound-* (b x -ᶻ d x) (c y +ᶻ d y) (bound-+ (b x) (-ᶻ d x) bx (bound-neg (d x) dx)) (bound-+ (c y) (d y) cy dy)
  comb = combine-bounds S ((a x +ᶻ d x) *ᶻ (a y +ᶻ d y)) ((c x +ᶻ d x) *ᶻ a y) (a x *ᶻ (b y -ᶻ d y)) (d x *ᶻ (c y -ᶻ a y))
           ((a x +ᶻ b x) *ᶻ d y) ((c x -ᶻ a x) *ᶻ (a y +ᶻ b y)) ((b x -ᶻ d x) *ᶻ (c y +ᶻ d y))
           m₁ m₂ m₃ m₄ m₅ m₆ m₇
  c11 = proj₁ comb
  c12 = proj₁ (proj₂ comb)
  c21 = proj₁ (proj₂ (proj₂ comb))
  c22 = proj₂ (proj₂ (proj₂ comb))
  four : S +ₙ (S +ₙ (S +ₙ S)) ≡ E 1 B
  four = shape B
    where shape : ∀ B → ((B +ₙ B) *ₙ (B +ₙ B)) +ₙ (((B +ₙ B) *ₙ (B +ₙ B)) +ₙ (((B +ₙ B) *ₙ (B +ₙ B)) +ₙ ((B +ₙ B) *ₙ (B +ₙ B)))) ≡ 4 *ₙ ((2 *ₙ B) *ₙ (2 *ₙ B))
          shape = solve-∀
  fix : ∀ z → Bound (S +ₙ (S +ₙ (S +ₙ S))) z → Bound (E 1 B) z
  fix z h = bound-mono {x = z} (NP.≤-reflexive four) h
  up2 : ∀ z → Bound (S +ₙ S) z → Bound (S +ₙ (S +ₙ (S +ₙ S))) z
  up2 z h = bound-mono {x = z} (NP.≤-trans (NP.m≤m+n (S +ₙ S) (S +ₙ S)) (NP.≤-reflexive (assoc S))) h
    where assoc : ∀ S → (S +ₙ S) +ₙ (S +ₙ S) ≡ S +ₙ (S +ₙ (S +ₙ S))
          assoc = solve-∀

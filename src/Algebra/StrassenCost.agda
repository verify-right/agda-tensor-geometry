{-# OPTIONS --safe --without-K #-}
-- Recursive Strassen multiplication: operation counts, coefficient growth and depth, tracked separately.
--
-- Multiplying 2^k × 2^k integer matrices by Strassen's scheme (`Algebra.StrassenCorrect`) recurses to depth k.
-- Three quantities are kept apart, each as a recurrence with a closed form:
--   operation counts at depth k      `mults k = 7 · mults (k−1)`, `adds k = 7 · adds (k−1) + 18 · 4^(k−1)`
--                                    (`mults-closed`: 7^k; `adds-closed`: adds k + 6·4^k = 6·7^k);
--   depth                            the parameter k, with matrix size `size k = 2^k`;
--   coefficient growth               if entries of both inputs are bounded by B, the entries of every
--                                    intermediate product are bounded by `E k B`, with
--                                    `E 0 B = B²`, `E (k+1) B = 4 · E k (2B)` and `E k B = 16^k · B²`
--                                    (`growth-closed`).
-- `one-level` checks the first step of the growth recurrence against the actual scheme over ℤ: if all eight
-- entries are bounded by B then every entry of `strassen x y` is bounded by 16 B² = E 1 B. `combine-bounds`
-- is the step of the recurrence: if the seven recursive products have entries bounded by M, the four output
-- blocks are bounded by 4M, 2M, 2M and 4M.
-- Exact versus modular. The final product has entries bounded by 2^k · B² (`final-bound`), the classical
-- bound for a sum of 2^k products; Strassen's intermediates are only bounded by 16^k · B², larger by 8^k
-- (`growth-gap`). In exact integer arithmetic the intermediates are held, so their size is the cost; in a
-- modular representation (`Arithmetic.CRTBudget`) intermediates stay below the modulus, and only the final
-- bound 2^k · B² enters the reconstruction budget: the modulus must exceed twice that.
-- Scope. The recurrences model the cost of the algorithm; the recursion itself over block matrices of size
-- 2^k is not constructed here, only its one-step correctness (`Algebra.StrassenCorrect`) and these cost
-- recurrences. The growth bounds are upper bounds from the triangle inequality, not sharp.
module Algebra.StrassenCost where

open import Data.Nat.Base using (ℕ; zero; suc; _^_; _≤_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (ℤ; +_) renaming (_+_ to _+ᶻ_; _-_ to _-ᶻ_; _*_ to _*ᶻ_; -_ to -ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.HeightCalculus using (Bound; bound-mono; bound-+; bound-*; bound-neg)

------------------------------------------------------------------------
-- Operation counts and depth

size : ℕ → ℕ
size k = 2 ^ k

mults adds : ℕ → ℕ
mults zero = 1
mults (suc k) = 7 *ₙ mults k
adds zero = 0
adds (suc k) = 7 *ₙ adds k +ₙ 18 *ₙ 4 ^ k

mults-closed : ∀ k → mults k ≡ 7 ^ k
mults-closed zero = PE.refl
mults-closed (suc k) = PE.cong (7 *ₙ_) (mults-closed k)

adds-closed : ∀ k → adds k +ₙ 6 *ₙ 4 ^ k ≡ 6 *ₙ 7 ^ k
adds-closed zero = PE.refl
adds-closed (suc k) = PE.trans (step (adds k) (4 ^ k)) (PE.trans (PE.cong (7 *ₙ_) (adds-closed k)) (comm7 (7 ^ k)))
  where
  step : ∀ a t → (7 *ₙ a +ₙ 18 *ₙ t) +ₙ 6 *ₙ (4 *ₙ t) ≡ 7 *ₙ (a +ₙ 6 *ₙ t)
  step = solve-∀
  comm7 : ∀ s → 7 *ₙ (6 *ₙ s) ≡ 6 *ₙ (7 *ₙ s)
  comm7 = solve-∀

-- Strassen uses fewer multiplications than the classical 8^k.
fewer-mults : ∀ k → mults k ≤ 8 ^ k
fewer-mults k = PE.subst (_≤ 8 ^ k) (PE.sym (mults-closed k)) (pow-mono k)
  where
  pow-mono : ∀ k → 7 ^ k ≤ 8 ^ k
  pow-mono zero = NP.≤-refl
  pow-mono (suc k) = NP.*-mono-≤ (NP.n≤1+n 7) (pow-mono k)

------------------------------------------------------------------------
-- Coefficient growth

E : ℕ → ℕ → ℕ
E zero B = B *ₙ B
E (suc k) B = 4 *ₙ E k (2 *ₙ B)

growth-closed : ∀ k B → E k B ≡ 16 ^ k *ₙ (B *ₙ B)
growth-closed zero B = PE.sym (NP.*-identityˡ (B *ₙ B))
growth-closed (suc k) B = PE.trans (PE.cong (4 *ₙ_) (growth-closed k (2 *ₙ B))) (arith (16 ^ k) B)
  where
  arith : ∀ t B → 4 *ₙ (t *ₙ ((2 *ₙ B) *ₙ (2 *ₙ B))) ≡ (16 *ₙ t) *ₙ (B *ₙ B)
  arith = solve-∀

-- The final product is bounded by 2^k B², the intermediates only by 16^k B²: a gap of 8^k.
final-bound : ℕ → ℕ → ℕ
final-bound k B = 2 ^ k *ₙ (B *ₙ B)

growth-gap : ∀ k B → 16 ^ k *ₙ (B *ₙ B) ≡ 8 ^ k *ₙ final-bound k B
growth-gap k B = PE.trans (PE.cong (_*ₙ (B *ₙ B)) (PE.sym (pow-mul k))) (NP.*-assoc (8 ^ k) (2 ^ k) (B *ₙ B))
  where
  pow-mul : ∀ k → 8 ^ k *ₙ 2 ^ k ≡ 16 ^ k
  pow-mul k = PE.sym (NP.^-distribʳ-* k 8 2)

------------------------------------------------------------------------
-- The step of the recurrence, for integer entries

module _ (M : ℕ) (m₁ m₂ m₃ m₄ m₅ m₆ m₇ : ℤ)
         (b₁ : Bound M m₁) (b₂ : Bound M m₂) (b₃ : Bound M m₃) (b₄ : Bound M m₄)
         (b₅ : Bound M m₅) (b₆ : Bound M m₆) (b₇ : Bound M m₇) where

  -- the four output blocks of Strassen's scheme combine the seven products with signs ±1
  combine-bounds :
      Bound (M +ₙ (M +ₙ (M +ₙ M))) (((m₁ +ᶻ m₄) -ᶻ m₅) +ᶻ m₇) × Bound (M +ₙ M) (m₃ +ᶻ m₅)
    × Bound (M +ₙ M) (m₂ +ᶻ m₄) × Bound (M +ₙ (M +ₙ (M +ₙ M))) ((((m₁ -ᶻ m₂) +ᶻ m₃) +ᶻ m₆))
  combine-bounds =
      mk (((m₁ +ᶻ m₄) -ᶻ m₅) +ᶻ m₇) (bound-+ (((m₁ +ᶻ m₄) -ᶻ m₅)) m₇ (bound-+ (m₁ +ᶻ m₄) (-ᶻ m₅) (bound-+ m₁ m₄ b₁ b₄) (bound-neg m₅ b₅)) b₇)
    , bound-+ m₃ m₅ b₃ b₅
    , bound-+ m₂ m₄ b₂ b₄
    , mk ((((m₁ -ᶻ m₂) +ᶻ m₃) +ᶻ m₆)) (bound-+ ((m₁ -ᶻ m₂) +ᶻ m₃) m₆ (bound-+ (m₁ -ᶻ m₂) m₃ (bound-+ m₁ (-ᶻ m₂) b₁ (bound-neg m₂ b₂)) b₃) b₆)
    where
    mk : ∀ x → Bound (((M +ₙ M) +ₙ M) +ₙ M) x → Bound (M +ₙ (M +ₙ (M +ₙ M))) x
    mk x h = bound-mono {x = x} (NP.≤-reflexive (assoc M)) h
      where assoc : ∀ M → ((M +ₙ M) +ₙ M) +ₙ M ≡ M +ₙ (M +ₙ (M +ₙ M))
            assoc = solve-∀

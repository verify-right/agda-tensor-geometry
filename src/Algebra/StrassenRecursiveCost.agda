{-# OPTIONS --safe --without-K #-}
-- Scalar operation count of the recursive Strassen product `S k` (`Algebra.StrassenRecursive`).
--
-- `S (suc k)` makes 7 recursive calls `S k` on blocks of size `sz k`, and forms 10 block sums or differences of
-- inputs and 8 of products (`strassenBy`): 18 block additions, each costing `sz k ^ 2` scalar additions.
-- `count` is this specification, recursive on `k` exactly as `S` is; it is not an instrumented run of `S`.
-- Results: `mults (count k) = 7^k` (`count-mults`), `adds (count k) = adds k` of `Algebra.StrassenCost`
-- (`count-adds`: the recurrence `a (k+1) = 7 a k + 18 · 4^k`), and `sz k = 2^k` (`sz-pow`).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.StrassenRecursiveCost {r ℓ} (R : CommutativeRing r ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.StrassenRecursive R using (sz)
import Algebra.StrassenCost as C

record Cost : Set where
  constructor cost
  field mults adds : ℕ
open Cost

-- block additions in one Strassen step: 10 before the products, 8 after
block-adds : ℕ
block-adds = 10 +ₙ 8

count : ∀ (k : ℕ) → Cost
count zero = cost 1 0
count (suc k) = cost (7 *ₙ mults (count k)) (7 *ₙ adds (count k) +ₙ block-adds *ₙ (sz k *ₙ sz k))

sz-pow : ∀ (k : ℕ) → sz k ≡ 2 ^ k
sz-pow zero = PE.refl
sz-pow (suc k) = PE.trans (PE.cong₂ _+ₙ_ (sz-pow k) (sz-pow k)) (double (2 ^ k))
  where
  double : ∀ t → t +ₙ t ≡ 2 *ₙ t
  double = solve-∀

sz-sq : ∀ (k : ℕ) → sz k *ₙ sz k ≡ 4 ^ k
sz-sq k = PE.trans (PE.cong₂ _*ₙ_ (sz-pow k) (sz-pow k)) (PE.sym (NP.^-distribʳ-* k 2 2))

count-mults : ∀ (k : ℕ) → mults (count k) ≡ C.mults k
count-mults zero = PE.refl
count-mults (suc k) = PE.cong (7 *ₙ_) (count-mults k)

count-adds : ∀ (k : ℕ) → adds (count k) ≡ C.adds k
count-adds zero = PE.refl
count-adds (suc k) = PE.cong₂ _+ₙ_ (PE.cong (7 *ₙ_) (count-adds k)) (PE.cong (18 *ₙ_) (sz-sq k))

count-mults-closed : ∀ (k : ℕ) → mults (count k) ≡ 7 ^ k
count-mults-closed k = PE.trans (count-mults k) (C.mults-closed k)

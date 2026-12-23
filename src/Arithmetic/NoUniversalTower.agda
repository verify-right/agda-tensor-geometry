{-# OPTIONS --safe --without-K #-}
-- No finite prime tower contains all rational planar lengths.
--
-- Let ps be a finite list of primes and N = 2 · ∏ ps. Then
--
--   * every p ∈ ps is coprime to N² + 1 (`outside`: N² + 1 ≡ 1 mod p), and
--   * N² + 1 is not a perfect square (`not-square`), since
--     N² < N² + 1 < (N + 1)².
--
-- Hence the squarefree part of ‖(N , 1)‖² = N² + 1 is greater than 1 and
-- involves only primes outside ps. Together with the independence of square
-- roots of distinct squarefree numbers (Arithmetic.RadicalIndep,
-- Arithmetic.RadicalTowerOrder), this shows that √(N² + 1) is absent from the
-- tower K(ps). This module proves the arithmetic part. The transfer to
-- "√(N²+1) ∉ K(ps)" additionally needs: if the squarefree part s > 1 of an
-- integer is coprime to the radicands of a good tower, then √s ∉ K(ps)
-- (an instance of `Indep ps s` for coprime s; not stated in the library).
module Arithmetic.NoUniversalTower where

open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base as ℕ using (ℕ; suc; zero; _+_; _*_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.Divisibility using (_∣_; ∣n⇒∣m*n; ∣m+n∣m⇒∣n; ∣1⇒≡1)
open import Data.Nat.ListAction using (product)
open import Data.Nat.ListAction.Properties using (∈⇒∣product)
import Data.Nat.Properties as P
open import Data.Nat.Primality using (Prime; ¬prime[1])
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

N : List ℕ → ℕ
N ps = 2 * product ps

-- A prime of ps does not divide N² + 1.
outside : ∀ {ps p} → Prime p → p ∈ ps → ¬ (p ∣ N ps * N ps + 1)
outside {ps} {p} pp p∈ps d = prime-not-1 pp (∣m+n∣m⇒∣n d (∣n⇒∣m*n (N ps) pN))
  where
  pN : p ∣ N ps
  pN = ∣n⇒∣m*n 2 (∈⇒∣product p∈ps)
  prime-not-1 : Prime p → ¬ (p ∣ 1)
  prime-not-1 pr h = ¬prime[1] (subst Prime (∣1⇒≡1 h) pr)

sq-id : ∀ m → m * m + (m + m) + 1 ≡ suc m * suc m
sq-id = solve-∀

-- m² + 1 is not a square for m ≥ 1.
not-square : ∀ m k → 1 ≤ m → ¬ (k * k ≡ m * m + 1)
not-square m k 1≤m e with P.<-cmp k m
... | tri< k<m _ _ = P.<⇒≱ (P.<-≤-trans (P.*-mono-< k<m k<m) (P.m≤m+n (m * m) 1)) (P.≤-reflexive (sym e))
... | tri≈ _ refl _ = P.<-irrefl (trans e (P.+-comm (m * m) 1)) (P.n<1+n (m * m))
... | tri> _ _ m<k = P.<⇒≱ big (P.≤-reflexive e)
  where
  -- (m+1)² = m² + 2m + 1 ≥ m² + 3 > m² + 1
  big : m * m + 1 < k * k
  big = P.<-≤-trans (P.+-monoʳ-< (m * m) {1} {2} (s≤s (s≤s z≤n)))
          (P.≤-trans two≤ (P.≤-trans (P.≤-reflexive sq) (P.*-mono-≤ m<k m<k)))
    where
    two≤ : m * m + 2 ≤ m * m + (m + m) + 1
    two≤ = P.≤-trans (P.+-monoʳ-≤ (m * m) (P.≤-trans (s≤s (s≤s z≤n)) (P.+-mono-≤ 1≤m 1≤m)))
                     (P.m≤m+n (m * m + (m + m)) 1)
    sq : m * m + (m + m) + 1 ≡ suc m * suc m
    sq = sq-id m

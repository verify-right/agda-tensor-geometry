{-# OPTIONS --safe --without-K #-}
-- Cumulative domination of diagonal profiles: a ⊴_r b  iff  C_a(k) ≤ r·C_b(k) for all k.
--
-- Over a DVR, diag(π^a) restricts from r copies of diag(π^b) exactly when a ⊴_r b (derived
-- criterion; only the combinatorial laws are proved here). Laws: reflexive, transitive with
-- multiplicative cost, additive under direct sums, monotone in r.
module Arithmetic.Domination where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; +-mono-≤; *-monoʳ-≤; *-monoˡ-≤; *-assoc; *-identityˡ; *-distribʳ-+; m≤n*m; ≤-reflexive; *-comm; m≤m+n)
open import Data.List.Base using (List; _++_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
open import Arithmetic.Profile using (cum; cum-++)

_⊴[_]_ : List ℕ → ℕ → List ℕ → Set
a ⊴[ r ] b = ∀ k → cum a k ≤ r * cum b k

⊴-refl : ∀ {a} → a ⊴[ 1 ] a
⊴-refl {a} k = ≤-reflexive (sym (*-identityˡ (cum a k)))

⊴-trans : ∀ {a b c r s} → a ⊴[ r ] b → b ⊴[ s ] c → a ⊴[ r * s ] c
⊴-trans {a} {b} {c} {r} {s} h g k =
  ≤-trans (h k) (≤-trans (*-monoʳ-≤ r (g k)) (≤-reflexive (sym (*-assoc r s (cum c k)))))

⊴-mono : ∀ {a b r s} → r ≤ s → a ⊴[ r ] b → a ⊴[ s ] b
⊴-mono {b = b} le h k = ≤-trans (h k) (*-monoˡ-≤ (cum b k) le)

⊴-++ : ∀ {a a′ b b′ r} → a ⊴[ r ] b → a′ ⊴[ r ] b′ → (a ++ a′) ⊴[ r ] (b ++ b′)
⊴-++ {a} {a′} {b} {b′} {r} h g k =
  ≤-trans (≤-reflexive (cum-++ a a′ k))
    (≤-trans (+-mono-≤ (h k) (g k))
      (≤-reflexive (sym (trans (cong (r *_) (cum-++ b b′ k)) (*-distribˡ-+ r (cum b k) (cum b′ k))))))
  where open import Data.Nat.Properties using (*-distribˡ-+)

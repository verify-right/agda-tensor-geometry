{-# OPTIONS --safe --without-K #-}
-- Counting by labels: sums over a set partitioned by a partial label.
--
-- For π : Fin a → Maybe (Fin n):
--   Σ_k [π x = just k] = [π x is just]                                  (`label-sum`)
--   Σ_x [π x is just] = Σ_k Σ_x [π x = just k]                          (`partition`)
-- and Σ_x Σ_y f x · g y = (Σ f)(Σ g)                                    (`sum-product`).
module Finite.Partition where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.Semiring.Sum ℕP.+-*-semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid
  using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+) renaming (sum-replicate-zero to zeros)

ind : Bool → ℕ
ind b = if b then 1 else 0

-- [m = just k]
isk : ∀ {n} → Maybe (Fin n) → Fin n → ℕ
isk nothing  k = 0
isk (just j) k = ind (does (j ≟ k))

one-hit : ∀ {n} (j : Fin n) → sum {n} (λ k → ind (does (j ≟ k))) ≡ 1
one-hit {suc n} fz = cong suc (trans (sum-cong-≋ {n} (λ k → refl)) (zeros n))
one-hit {suc n} (fs j) = trans (sum-cong-≋ {n} (λ k → step j k)) (one-hit j)
  where
  step : ∀ {n} (j k : Fin n) → ind (does (fs j ≟ fs k)) ≡ ind (does (j ≟ k))
  step j k with j ≟ k
  ... | yes refl = refl
  ... | no _ = refl

label-sum : ∀ {n} (m : Maybe (Fin n)) → sum {n} (isk m) ≡ ind (is-just m)
label-sum {n} nothing = trans (sum-cong-≋ {n} (λ k → refl)) (zeros n)
label-sum (just j) = one-hit j

-- Σ_x [π x is just] = Σ_k Σ_x [π x = just k]
partition : ∀ {a n} (π : Fin a → Maybe (Fin n)) →
  sum {a} (λ x → ind (is-just (π x))) ≡ sum {n} (λ k → sum {a} (λ x → isk (π x) k))
partition {a} {n} π = trans (sym (sum-cong-≋ {a} (λ x → label-sum (π x)))) (∑-comm (λ x k → isk (π x) k))

-- Σ_x Σ_y f x · g y = (Σ f)(Σ g)
sum-scale : ∀ {m} (c : ℕ) (f : Fin m → ℕ) → sum {m} (λ i → c * f i) ≡ c * sum {m} f
sum-scale c f = sym (*-distribˡ-sum c f)

sum-product : ∀ {a b} (f : Fin a → ℕ) (g : Fin b → ℕ) →
  sum {a} (λ x → sum {b} (λ y → f x * g y)) ≡ sum {a} f * sum {b} g
sum-product {a} f g = trans (sum-cong-≋ {a} (λ x → sum-scale (f x) g)) (sym (*-distribʳ-sum (sum g) f))

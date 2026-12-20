{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem A.11(a), induction on the positive number of moving legs.
-- https://hexagonmath.org/pdf/2612.04265v1#page=48
-- T k consists of instances with k+1 moving legs. m is twice the
-- midpoint price, d the sum on the diagonal and x the mixed sum.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.MovingLegs {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (cancel : ∀ x y d → (x ∙ d) ≤ (y ∙ d) → x ≤ y) where

open import Arithmetic.CornerIteration M _≤_ ref chain mono
open import Arithmetic.CornerRoute M _≤_ ref chain mono cancel using (module Split)
open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base renaming (_×_ to _×ₚ_) using ()

module Families {a} (T : ℕ → Set a) (m d x : ∀ {k} → T k → Carrier)
  (positive : ∀ {k} (v : T k) → ε ≤ m v)
  (single : ∀ v → m {0} v ≤ d v)
  -- Fixing the first leg at the two endpoints leaves k moving legs.
  (left right : ∀ {k} → T (suc k) → T k)
  (first : ∀ {k} (v : T (suc k)) → (m v ∙ m v) ≤ (m (left v) ∙ m (right v)))
  (corners : ∀ {k} (v : T (suc k)) → (d (left v) ∙ d (right v)) ≈ (d v ∙ x v))
  -- A and B represent doubled split tensors at power n+1.
  (A B : ∀ {k} → T (suc k) → ℕ → T (suc k))
  (wire : ∀ {k} → T (suc k) → ℕ → Carrier)
  (loss penalty : ∀ {k} → T (suc k) → Carrier)
  (diag : ∀ {k} (v : T (suc k)) n → let h = (suc n × (d v ∙ d v)) ∙ wire v n in
    (d (A v n) ≤ h) ×ₚ (d (B v n) ≤ h))
  (mixed : ∀ {k} (v : T (suc k)) n → let h = ((suc n × (d v ∙ x v)) ∙ wire v n) ∙ loss v in
    (x (A v n) ≤ h) ×ₚ (x (B v n) ≤ h))
  (sum : ∀ {k} (v : T (suc k)) n t z → mix t (m (A v n)) (m (A v n)) ≤ z →
    mix t (m (B v n)) (m (B v n)) ≤ z →
    let u = (suc n × (m v ∙ m v)) ∙ wire v n in mix t u u ≤ (z ∙ mix t (penalty v) (penalty v)))
  (arch : Archimedean) (halve : ∀ a b → (a ∙ a) ≤ (b ∙ b) → a ≤ b) where

  midpoint : ∀ k (v : T k) → m v ≤ d v
  midpoint zero = single
  midpoint (suc k) = λ v → Split.midpoint (T (suc k)) m d x A B wire loss penalty
    diag mixed sum arch halve base v (positive v)
    where
    base : ∀ v → U 1 (m {suc k} v) (d v) (x v)
    base v = chain (ref (initial (m v) (m v)))
      (chain (first v)
      (chain (mono (midpoint k (left v)) (midpoint k (right v)))
        (ref (trans (corners v) (sym (initial (d v) (x v)))))))

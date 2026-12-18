{-# OPTIONS --safe --without-K #-}
-- Abel summation over threshold pieces (lattice-free part of the perturbation bound).
--
-- For ℕ-grades n (decreasing on [0,p), bounded by W) and any Φ : ℕ → ℤ along a chain,
--     Σ_{j<p} nⱼ·(Φ(j+1) − Φ j) = Σ_{s<W} (Φ(cnt s) − Φ 0),   cnt s = #{j : s+1 ≤ nⱼ}.
-- Only `Dec`-style monotonicity on [0,p) is assumed: the grades are first capped at p−1.
module HN.ThresholdBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_; _∸_; z≤n; s≤s) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties as ℕP using (≤-refl; ≤-trans; <-cmp; m⊓n≤m; m⊓n≤n; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ)
open import Data.Integer.Tactic.RingSolver
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Lattice.JointGrade using (sumN; rect)
open import HN.LayerCake
open Internal

-- Grades decreasing on [0,p).
DecOn : ℕ → (ℕ → ℕ) → Set
DecOn p n = ∀ k → suc k <ₙ p → n (suc k) ≤ₙ n k

-- capping at the last index
cap : ℕ → (ℕ → ℕ) → ℕ → ℕ
cap p n j = n (j ⊓ (p ∸ 1))

cap-agree : ∀ p n j → j <ₙ p → cap p n j ≡ n j
cap-agree (suc p) n j lt = PE.cong n (m≤n⇒m⊓n≡m (ℕP.≤-pred lt))

_|>_ : ∀ {A B : Set} → A → (A → B) → B
x |> f = f x

cap-dec : ∀ p n → DecOn p n → Dec (cap p n)
cap-dec p n d k with <-cmp (suc k) p
... | tri< lt _ _ = PE.subst₂ _≤ₙ_ (PE.sym (cap-agree p n (suc k) lt)) (PE.sym (cap-agree p n k (ℕP.<-trans (ℕP.n<1+n k) lt))) (d k lt)
... | tri≈ _ PE.refl _ = ℕP.≤-reflexive (PE.cong n (PE.trans (m≥n⇒m⊓n≡n (ℕP.n≤1+n k)) (PE.sym (m≥n⇒m⊓n≡n (≤-refl {k})))))
... | tri> _ _ gt = ℕP.≤-reflexive (PE.cong n (PE.trans (m≥n⇒m⊓n≡n (≤-trans (ℕP.m∸n≤m p 1) (≤-trans (ℕP.≤-pred gt) (ℕP.n≤1+n k)))) (PE.sym (m≥n⇒m⊓n≡n (≤-trans (ℕP.m∸n≤m p 1) (ℕP.≤-pred gt))))))

-- Abel summation over threshold pieces.
stair : ∀ p W (n : ℕ → ℕ) (Φ : ℕ → ℤ) → Dec n → (∀ j → j <ₙ p → n j ≤ₙ W) →
  sumZ p (λ j → + n j * (Φ (suc j) - Φ j)) ≡ sumZ W (λ s → Φ (cnt n (suc s) p) - Φ 0)
stair p W n Φ d nW =
  PE.trans (sumZ-cong p λ j j<p → PE.trans (PE.cong (_* δ j) (PE.sym (expand j j<p))) (PE.trans (comm (sumZ W (λ s → + b (suc s) (n j))) (δ j)) (PE.trans (PE.sym (sumZ-scale W (δ j) (λ s → + b (suc s) (n j)))) (sumZ-cong W λ s _ → comm (δ j) (+ b (suc s) (n j))))))
    (PE.trans (sumZ-swap p W (λ j s → + b (suc s) (n j) * δ j))
      (sumZ-cong W λ s _ → PE.trans (seg d (suc s) p δ) (tel Φ (cnt n (suc s) p))))
  where
  δ : ℕ → ℤ
  δ j = Φ (suc j) - Φ j
  comm : ∀ x y → x * y ≡ y * x
  comm = solve-∀
  expand : ∀ j → j <ₙ p → sumZ W (λ s → + b (suc s) (n j)) ≡ + n j
  expand j j<p = PE.trans (sumZ-pos W (λ s → b (suc s) (n j))) (PE.cong +_ (levels≤ W (n j) (nW j j<p)))

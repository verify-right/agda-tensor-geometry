{-# OPTIONS --safe --without-K #-}
-- Integer coefficient sequences of the fermionic contraction kernel.
--
-- After setting z = 1 and w = X, contracting a creation field with an
-- annihilation field gives a power of (1 - X)⁻¹. Its expansion at zero has
-- coefficient sequence F k : ℤ → ℤ,
--
--   F (k + 1) s = C(k + s, k)  for s ≥ 0, and 0 for s < 0,
--   F 0 s       = δ(s, 0),
--
-- and its expansion at infinity has coefficient sequence
--
--   R k s = (-1)^k · F k (-s - k).
--
-- Multiplication by 1 - X acts on coefficient sequences as the backward
-- difference Δ f s = f s - f (s - 1). Both families lower k by one under Δ
-- (`difference`, `reflected-difference`) and agree at k = 0 (`zero-equal`).
-- Hence clearing all L ≥ k poles makes the two expansions equal
-- (`partial-cancellation`), while clearing L of L + 1 poles leaves the formal
-- delta distribution Σₛ Xˢ, whose every coefficient is 1 (`full-delta`).
--
-- Source: constructive counterpart of `forwardKernel`, `reverseKernel`,
-- `difference_forwardKernel`, `difference_reverseKernel`, `kernel_zero_equal`,
-- `kernel_partial_cancellation` and `kernel_full_delta` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickKernel.lean
-- The Lean file defines F through the power series (1 - X)^(-k); here F is
-- defined directly by binomial coefficients (the Lean lemma
-- `forwardKernel_succ_nat`), so the difference law is Pascal's rule. The code
-- writes C(k + s, k) as `choose (s + k) k`, which makes Pascal's rule
-- definitional for the shifted index.
module Arithmetic.FermionKernel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
open import Data.Integer.Properties using (pos-+)
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≗_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Probability.FixedWeight using (choose; choose-above)

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

------------------------------------------------------------------------
-- The two expansions

F : ℕ → ℤ → ℤ
F zero    (+ zero)   = 1ℤ
F zero    (+ suc _)  = 0ℤ
F zero    -[1+ _ ]   = 0ℤ
F (suc k) (+ n)      = + choose (n ℕ.+ k) k
F (suc k) -[1+ _ ]   = 0ℤ

R : ℕ → ℤ → ℤ
R k s = -1ℤ ^ k * F k (- s - + k)

------------------------------------------------------------------------
-- The forward difference law is Pascal's rule

private
  -- Subtracting a natural summand inside ℤ.
  cancel : ∀ a b → + (a ℕ.+ b) - + b ≡ + a
  cancel a b = trans (cong (_- + b) (pos-+ a b))
    (solve 2 (λ x y → (x :+ y) :- y := x) refl (+ a) (+ b))

difference : ∀ k s → F (suc k) s - F (suc k) (s - 1ℤ) ≡ F k s
difference zero    (+ zero)    = refl
difference zero    (+ suc n)   = refl
difference zero    -[1+ n ]    = refl
difference (suc k) (+ zero)    = cong +_ (trans (ℕP.+-identityʳ _)
  (trans (cong (choose k k ℕ.+_) (choose-above k (suc k) (ℕP.n<1+n k))) (ℕP.+-identityʳ _)))
difference (suc k) (+ suc n)   =
  trans (cancel (choose (n ℕ.+ suc k) k) (choose (n ℕ.+ suc k) (suc k)))
        (cong (λ m → + choose m k) (ℕP.+-suc n k))
difference (suc k) -[1+ n ]    = refl

------------------------------------------------------------------------
-- Reflection s ↦ -s - k transfers the difference law to R

private
  -- The reflected index of s and of s - 1 at k + 1, with x = + k.
  index-down : ∀ s x → - s - (1ℤ + x) ≡ (- s - x) - 1ℤ
  index-down = solve 2 (λ s x → (:- s) :- (con 1ℤ :+ x) := ((:- s) :- x) :- con 1ℤ) refl

  index-up : ∀ s x → - (s - 1ℤ) - (1ℤ + x) ≡ - s - x
  index-up = solve 2 (λ s x → (:- (s :- con 1ℤ)) :- (con 1ℤ :+ x) := (:- s) :- x) refl

  -- (-1)^(k+1) a - (-1)^(k+1) b = (-1)^k (b - a), with p = (-1)^k.
  flip-sign : ∀ p a b → (-1ℤ * p) * a - (-1ℤ * p) * b ≡ p * (b - a)
  flip-sign = solve 3 (λ p a b → (con -1ℤ :* p) :* a :- (con -1ℤ :* p) :* b := p :* (b :- a)) refl

reflected-difference : ∀ k s → R (suc k) s - R (suc k) (s - 1ℤ) ≡ R k s
reflected-difference k s = begin
  -1ℤ ^ suc k * F (suc k) (- s - + suc k) - -1ℤ ^ suc k * F (suc k) (- (s - 1ℤ) - + suc k)
    ≡⟨ cong₂ (λ u v → -1ℤ ^ suc k * F (suc k) u - -1ℤ ^ suc k * F (suc k) v)
             (index-down s (+ k)) (index-up s (+ k)) ⟩
  -1ℤ ^ suc k * F (suc k) (t - 1ℤ) - -1ℤ ^ suc k * F (suc k) t
    ≡⟨ flip-sign (-1ℤ ^ k) (F (suc k) (t - 1ℤ)) (F (suc k) t) ⟩
  -1ℤ ^ k * (F (suc k) t - F (suc k) (t - 1ℤ))
    ≡⟨ cong (-1ℤ ^ k *_) (difference k t) ⟩
  -1ℤ ^ k * F k t ∎
  where
  open ≡-Reasoning
  t = - s - + k

-- Both expansions of (1 - X)⁰ = 1 are the delta sequence at 0.
zero-equal : ∀ s → F 0 s ≡ R 0 s
zero-equal (+ zero)  = refl
zero-equal (+ suc n) = refl
zero-equal -[1+ n ]  = refl

------------------------------------------------------------------------
-- Clearing poles: iterated backward differences

-- Multiplication by 1 - X on coefficient sequences.
Δ : (ℤ → ℤ) → ℤ → ℤ
Δ f s = f s - f (s - 1ℤ)

-- A family lowered by one under Δ, as F and R are.
Tower : (ℕ → ℤ → ℤ) → Set
Tower K = ∀ k s → Δ (K (suc k)) s ≡ K k s

private
  Δ-cong : ∀ {f g} → f ≗ g → Δ f ≗ Δ g
  Δ-cong e s = cong₂ _-_ (e s) (e (s - 1ℤ))

  iterate-cong : ∀ n {f g} → f ≗ g → iterate Δ f n ≗ iterate Δ g n
  iterate-cong zero    e = e
  iterate-cong (suc n) e = iterate-cong n (Δ-cong e)

  iterate-+ : ∀ m n f → iterate Δ f (m ℕ.+ n) ≡ iterate Δ (iterate Δ f m) n
  iterate-+ zero    n f = refl
  iterate-+ (suc m) n f = iterate-+ m n (Δ f)

-- k differences take a tower from K k down to K 0.
bottom : ∀ {K} → Tower K → ∀ k → iterate Δ (K k) k ≗ K 0
bottom t zero    s = refl
bottom t (suc k) s = trans (iterate-cong k (t k) s) (bottom t k s)

private
  -- Both expansions of 1 - X with one pole left; their difference is 1.
  one-pole : ∀ s → F 1 s - R 1 s ≡ 1ℤ
  one-pole (+ zero)  = refl
  one-pole (+ suc n) = refl
  one-pole -[1+ n ]  = refl

-- Clearing all L ≥ k poles gives identical coefficients in both expansions.
partial-cancellation : ∀ L k → k ≤ L → ∀ s → iterate Δ (F k) L s ≡ iterate Δ (R k) L s
partial-cancellation L k k≤L s with ℕP.m≤n⇒∃[o]m+o≡n k≤L
... | n , refl = begin
  iterate Δ (F k) (k ℕ.+ n) s        ≡⟨ cong (λ f → f s) (iterate-+ k n (F k)) ⟩
  iterate Δ (iterate Δ (F k) k) n s  ≡⟨ iterate-cong n lowered s ⟩
  iterate Δ (iterate Δ (R k) k) n s  ≡⟨ cong (λ f → f s) (sym (iterate-+ k n (R k))) ⟩
  iterate Δ (R k) (k ℕ.+ n) s        ∎
  where
  open ≡-Reasoning
  lowered : iterate Δ (F k) k ≗ iterate Δ (R k) k
  lowered s = trans (bottom difference k s)
    (trans (zero-equal s) (sym (bottom reflected-difference k s)))

-- Leaving one of L + 1 poles gives the formal delta distribution Σₛ Xˢ.
full-delta : ∀ L s → iterate Δ (F (suc L)) L s - iterate Δ (R (suc L)) L s ≡ 1ℤ
full-delta L s = trans
  (cong₂ _-_ (bottom (λ k → difference (suc k)) L s) (bottom (λ k → reflected-difference (suc k)) L s))
  (one-pole s)

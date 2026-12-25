{-# OPTIONS --safe --without-K #-}
-- Convolution of coefficient sequences and the product law of the forward kernels.
--
-- A power series over ℤ is its coefficient sequence ℕ → ℤ. Its product is the
-- Cauchy convolution `conv`; peeling off the lowest coefficient of the left
-- factor gives the recursion
--
--   conv f g 0       = f 0 · g 0
--   conv f g (n + 1) = f 0 · g (n + 1) + conv (f ∘ suc) g n.
--
-- `conv` is additive and homogeneous in each factor (`conv-add`, `conv-scaleˡ`,
-- `conv-scaleʳ`), and conv f g n reads f and g only at indices ≤ n (`conv-cong`).
-- Multiplying by X is the shift `shiftR` (`conv-shiftR`).
--
-- The forward kernels `Fs k n = F k (+ n)` are the coefficients of (1 − X)^(−k).
-- They obey the Pascal recursion Fs (j + 1) = Fs j + X · Fs (j + 1)
-- (`Fs-pascal`), the pole-free case Fs 0 = 1 (`conv-one`), and hence
--
--   conv (Fs k) (Fs l) = Fs (k + l)                    (`Fs-conv`),
--
-- the identity (1 − X)^(−k) (1 − X)^(−l) = (1 − X)^(−(k+l)). Proof: induction on k,
-- inner induction on n, using conv (shiftR f) g (n + 1) = conv f g n.
--
-- Source: constructive counterpart of `invOneSubPow_add` (Mathlib,
-- `Mathlib/RingTheory/PowerSeries/WellKnown.lean`) as used in `PoleApprox.mul` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickApproximation.lean
-- The Lean proof multiplies power series units; here the identity is proved on
-- coefficients from Pascal's rule, with no commutative-ring structure on sequences.
module Arithmetic.KernelConvolution where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (choose; choose-above)
open import Arithmetic.FermionKernel using (F; difference)

open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

Series : Set
Series = ℕ → ℤ

------------------------------------------------------------------------
-- Convolution

conv : Series → Series → Series
conv f g zero    = f 0 * g 0
conv f g (suc n) = f 0 * g (suc n) + conv (λ a → f (suc a)) g n

-- The series 1.
one : Series
one zero    = 1ℤ
one (suc _) = 0ℤ

-- The series X · f.
shiftR : Series → Series
shiftR f zero    = 0ℤ
shiftR f (suc a) = f a

zeroS : Series
zeroS _ = 0ℤ

addS : Series → Series → Series
addS f g n = f n + g n

scaleS : ℤ → Series → Series
scaleS c f n = c * f n

negS : Series → Series
negS f n = - f n

conv-add : ∀ f f′ g n → conv (addS f f′) g n ≡ conv f g n + conv f′ g n
conv-add f f′ g zero    = ℤP.*-distribʳ-+ (g 0) (f 0) (f′ 0)
conv-add f f′ g (suc n) = trans
  (cong₂ _+_ (ℤP.*-distribʳ-+ (g (suc n)) (f 0) (f′ 0)) (conv-add (λ a → f (suc a)) (λ a → f′ (suc a)) g n))
  (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl
     (f 0 * g (suc n)) (f′ 0 * g (suc n)) (conv (λ a → f (suc a)) g n) (conv (λ a → f′ (suc a)) g n))

conv-zero : ∀ g n → conv zeroS g n ≡ 0ℤ
conv-zero g zero    = ℤP.*-zeroˡ (g 0)
conv-zero g (suc n) = trans (cong₂ _+_ (ℤP.*-zeroˡ (g (suc n))) (conv-zero g n)) refl

conv-scaleˡ : ∀ c f g n → conv (scaleS c f) g n ≡ c * conv f g n
conv-scaleˡ c f g zero    = ℤP.*-assoc c (f 0) (g 0)
conv-scaleˡ c f g (suc n) = trans
  (cong₂ _+_ (ℤP.*-assoc c (f 0) (g (suc n))) (conv-scaleˡ c (λ a → f (suc a)) g n))
  (sym (ℤP.*-distribˡ-+ c (f 0 * g (suc n)) (conv (λ a → f (suc a)) g n)))

conv-scaleʳ : ∀ d f g n → conv f (scaleS d g) n ≡ d * conv f g n
conv-scaleʳ d f g zero    = solve 3 (λ d a b → a :* (d :* b) := d :* (a :* b)) refl d (f 0) (g 0)
conv-scaleʳ d f g (suc n) = trans
  (cong₂ _+_ (solve 3 (λ d a b → a :* (d :* b) := d :* (a :* b)) refl d (f 0) (g (suc n)))
             (conv-scaleʳ d (λ a → f (suc a)) g n))
  (sym (ℤP.*-distribˡ-+ d (f 0 * g (suc n)) (conv (λ a → f (suc a)) g n)))

-- conv f g n reads f and g only at indices ≤ n.
conv-cong : ∀ n {f f′ g g′} → (∀ a → a ≤ n → f a ≡ f′ a) → (∀ a → a ≤ n → g a ≡ g′ a) → conv f g n ≡ conv f′ g′ n
conv-cong zero    hf hg = cong₂ _*_ (hf 0 z≤n) (hg 0 z≤n)
conv-cong (suc n) hf hg = cong₂ _+_ (cong₂ _*_ (hf 0 z≤n) (hg (suc n) ℕP.≤-refl))
  (conv-cong n (λ a a≤n → hf (suc a) (s≤s a≤n)) (λ a a≤n → hg a (ℕP.m≤n⇒m≤1+n a≤n)))

conv-shiftR : ∀ f g n → conv (shiftR f) g (suc n) ≡ conv f g n
conv-shiftR f g n = trans (cong (_+ conv f g n) (ℤP.*-zeroˡ (g (suc n)))) (ℤP.+-identityˡ _)

-- (1)·g = g.
conv-one : ∀ g n → conv one g n ≡ g n
conv-one g zero    = ℤP.*-identityˡ (g 0)
conv-one g (suc n) = trans
  (cong₂ _+_ (ℤP.*-identityˡ (g (suc n))) (conv-zero g n)) (ℤP.+-identityʳ (g (suc n)))

------------------------------------------------------------------------
-- The forward kernels

Fs : ℕ → Series
Fs k n = F k (+ n)

choose-self : ∀ n → choose n n ≡ 1
choose-self zero    = refl
choose-self (suc n) = trans (cong₂ ℕ._+_ (choose-self n) (choose-above n (suc n) (ℕP.n<1+n n))) (ℕP.+-identityʳ 1)

Fs-zero : ∀ k → Fs k 0 ≡ 1ℤ
Fs-zero zero    = refl
Fs-zero (suc k) = cong +_ (choose-self k)

-- Pascal: Fs (j + 1) n = Fs j n + (X · Fs (j + 1)) n.
Fs-pascal : ∀ j n → Fs (suc j) n ≡ Fs j n + shiftR (Fs (suc j)) n
Fs-pascal j zero    = trans (Fs-zero (suc j)) (trans (sym (ℤP.+-identityʳ 1ℤ))
  (cong₂ _+_ (sym (Fs-zero j)) refl))
Fs-pascal j (suc n) = cancel _ _ (difference j (+ suc n))
  where
  cancel : ∀ a b → a - b ≡ Fs j (suc n) → a ≡ Fs j (suc n) + b
  cancel a b e = trans (solve 2 (λ x y → x := (x :- y) :+ y) refl a b) (cong (_+ b) e)

private
  Fs-one : ∀ n → Fs 0 n ≡ one n
  Fs-one zero    = refl
  Fs-one (suc n) = refl

-- (1 − X)^(−k) (1 − X)^(−l) = (1 − X)^(−(k+l)), coefficientwise.
Fs-conv : ∀ k l n → conv (Fs k) (Fs l) n ≡ Fs (k ℕ.+ l) n
Fs-conv zero l n = trans (conv-cong n (λ a _ → Fs-one a) (λ a _ → refl)) (conv-one (Fs l) n)
Fs-conv (suc k) l n = trans (conv-cong n (λ a _ → Fs-pascal k a) (λ a _ → refl)) (step n)
  where
  step : ∀ n → conv (addS (Fs k) (shiftR (Fs (suc k)))) (Fs l) n ≡ Fs (suc (k ℕ.+ l)) n
  step n = trans (conv-add (Fs k) (shiftR (Fs (suc k))) (Fs l) n) (go n)
    where
    go : ∀ n → conv (Fs k) (Fs l) n + conv (shiftR (Fs (suc k))) (Fs l) n ≡ Fs (suc (k ℕ.+ l)) n
    go zero = trans (cong₂ _+_ (Fs-conv k l 0) (ℤP.*-zeroˡ (Fs l 0)))
      (trans (ℤP.+-identityʳ _) (trans (Fs-zero (k ℕ.+ l)) (sym (Fs-zero (suc (k ℕ.+ l))))))
    go (suc m) = trans
      (cong₂ _+_ (Fs-conv k l (suc m)) (trans (conv-shiftR (Fs (suc k)) (Fs l) m) (Fs-conv (suc k) l m)))
      (sym (Fs-pascal (k ℕ.+ l) (suc m)))

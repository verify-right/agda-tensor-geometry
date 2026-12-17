{-# OPTIONS --safe --without-K #-}
-- Smith pivots as a vector, their product, and their p-adic valuations.
--   * `values s k` = dₖ − 1 for the k-th pivot dₖ of a Smith form s (pivots are positive);
--   * `index-prod`: index s = d₁⋯d_r;
--   * `valuation-prod`: for p prime, v_p(∏ⱼ dⱼ) = ∑ⱼ v_p(dⱼ) (from `valuation-mul`);
--   * `Comparison`: `AdelicComparison.Smith` with e_{p,j} = v_p(dⱼ) and E_p = v_p(d),
--     so the integer adelic comparison holds with no extra hypothesis.
module Arithmetic.SmithPivotValuation where

open import Data.Nat.Base as N using (ℕ; zero; suc; _+_; _*_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣1⇒≡1)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result)
open import Arithmetic.Saturation using (pivots)
open import Arithmetic.MatrixIndex using (index; smith-order)
open import Group.ExactIndex using (positive)
open import Arithmetic.PrimeBudget using (base; Primes)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithPrimeBudget using (module For)
open import Algebra.AMGM using (sum; prod)
open import Algebra.SelectedSum using (Injective)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
import Arithmetic.AdelicComparison as AC
import NumberTheory.Valuation as Val

values : ∀ {m n} {D : Matrix m n} (s : Smith D) → Fin (pivots s) → ℕ
values (pivot d _ _ _ s) zero = d
values (pivot d _ _ _ s) (suc k) = values s k

index-prod : ∀ {m n} {D : Matrix m n} (s : Smith D) → index s ≡ prod (suc ∘ values s)
index-prod (no-rows _) = refl
index-prod (no-cols _) = refl
index-prod (zeros _ _) = refl
index-prod (pivot d _ _ _ s) = cong (suc d *_) (index-prod s)

prod-nonzero : ∀ {k} (y : Fin k → ℕ) → NonZero (prod (suc ∘ y))
prod-nonzero {zero} y = _
prod-nonzero {suc k} y = NP.m*n≢0 (suc (y zero)) _ {{_}} {{prod-nonzero (y ∘ suc)}}

module _ (q : ℕ) where
  open Val q using (valuation; valuation-mul; exponent-unique; factorize; factorization)

  valuation-one : valuation 1 ≡ 0
  valuation-one = exponent-unique (factorize 1) (factorization 0 1 refl λ d → absurd (∣1⇒≡1 d))
    where
    absurd : suc (suc q) ≢ 1
    absurd ()

  valuation-cong : ∀ {a b} .{{_ : NonZero a}} .{{_ : NonZero b}} → a ≡ b → valuation a ≡ valuation b
  valuation-cong refl = refl

  valuation-prod : Prime (base q) → ∀ {k} (y : Fin k → ℕ) →
    valuation (prod (suc ∘ y)) {{prod-nonzero y}} ≡ sum (λ j → valuation (suc (y j)))
  valuation-prod pp {zero} y = valuation-one
  valuation-prod pp {suc k} y = trans
    (valuation-mul pp (suc (y zero)) (prod (suc ∘ y ∘ suc)) {{_}} {{prod-nonzero (y ∘ suc)}})
    (cong (_+_ (valuation (suc (y zero)))) (valuation-prod pp (y ∘ suc)))

module Comparison {m n} {A} (s : Result {m} {n} A) where
  open Certificate s using (r; d)
  open For s using (weight)

  private
    instance
      nz : NonZero d
      nz = positive (smith-order s)

  -- e_{p,j} = v_p(dⱼ).
  e : ℕ → Fin r → ℕ
  e q j = Val.valuation q (suc (values (Result.normal s) j))

  splits : ∀ q → Prime (base q) → sum (e q) ≡ weight q
  splits q pp = trans (sym (valuation-prod q pp (values (Result.normal s))))
    (valuation-cong q {{prod-nonzero (values (Result.normal s))}} (sym (index-prod (Result.normal s))))

  bounded : ∀ q j → e q j ≤ sum (e q)
  bounded q j = term≤sum (e q) j
    where
    term≤sum : ∀ {k} (x : Fin k → ℕ) j → x j ≤ sum x
    term≤sum x zero = NP.m≤m+n (x zero) _
    term≤sum x (suc j) = NP.≤-trans (term≤sum (x ∘ suc) j) (NP.m≤n+m _ (x zero))

  module _ (i : Fin r → Fin m) (j : Fin r → Fin n) (inj-i : Injective i) (inj-j : Injective j)
    (ne : det (λ a b → A (i a) (j b)) ≢ + 0) (ℓ : ℕ) where
    L S : ℕ → ℕ
    L = AC.Smith.L s i j inj-i inj-j ne ℓ (λ q → sum (e q)) e bounded splits
    S = AC.Smith.S s i j inj-i inj-j ne ℓ (λ q → sum (e q)) e bounded splits

    -- Theorem 13.3 at scale ℓ, squared, over the primes in ps.
    adelic-comparison = AC.Smith.adelic-comparison s i j inj-i inj-j ne ℓ (λ q → sum (e q)) e bounded splits

{-# OPTIONS --safe --without-K #-}
-- Dimension of the finite jet of the image of a polynomial matrix: the numerical profile formula.
--
-- For an m × n matrix A over K[t] with profile (R, σ) (`Algebra.SpecializationProfile`) and L ≥ 0 put
--     jetDim A L = Σ_{i<R} (L ∸ σ i),    cokerLen A L = Σ_{i<R} min (σ i, L).
-- If these are read as the K-dimension of the image of A mod t^L and of the cokernel's R-part, the formulas of
-- `Algebra.TruncatedSeriesLayerLength.length-aug` (length of M/t^L M = Σ min (val dᵢ, L)) apply. This module proves the
-- arithmetic of the formula only; it does not identify `jetDim` with a K-dimension of a subspace.
--   * `jet-complement`:  jetDim + cokerLen = R·L, each pivot contributing (L ∸ σ) + min (σ, L) = L;
--   * `jet-zero`, `jet-mono`: jetDim A 0 = 0 and jetDim A is nondecreasing in L;
--   * `jet-one`:  jetDim A 1 = z0 A, the rank of A(0) (`Algebra.SpecializationProfile.Evaluation.rank0-is`);
--   * `jet-eventual`: if L ≥ every σ i, then jetDim A L + δ R = R·L, the torsion length δ R of the cokernel
--     (`Algebra.SpecializationProfile`).
-- Not proved here (see the notes of the batch): that `jetDim A L` is the dimension of im (A mod t^L), a K-basis of that
-- image, and the identification of δ R with the length of the t-primary torsion of coker A.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 (modules over principal rings); for the cokernel length over
--   K[t]/(t^L) see `Algebra.TruncatedSeriesLayerLength`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetImage {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.SpecializationProfile.Evaluation isField _≟_ inverse 1≢0 using (z0; ind)
open import Algebra.UniformizerValuation polyRing using (valuation)
import Algebra.SmithShape polyRing as S
open S using (Smith)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _⊓_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as P

private
  variable m n : ℕ

-- Σ_{i<R} (L ∸ σ i).
jetDim : ∀ {m n} {B : Matrix m n} → Smith B → ℕ → ℕ
jetDim (S.pivot d _ nz _ _ s) L = (L ∸ valuation T d nz) + jetDim s L
jetDim (S.no-rows _) _ = 0
jetDim (S.no-cols _) _ = 0
jetDim (S.zeros _ _) _ = 0

-- Σ_{i<R} min (σ i, L).
cokerLen : ∀ {m n} {B : Matrix m n} → Smith B → ℕ → ℕ
cokerLen (S.pivot d _ nz _ _ s) L = (valuation T d nz ⊓ L) + cokerLen s L
cokerLen (S.no-rows _) _ = 0
cokerLen (S.no-cols _) _ = 0
cokerLen (S.zeros _ _) _ = 0

private
  split : ∀ v L → (L ∸ v) + (v ⊓ L) ≡ L
  split v L with ℕP.≤-total v L
  ... | inj₁ v≤L = P.trans (P.cong ((L ∸ v) +_) (ℕP.m≤n⇒m⊓n≡m v≤L)) (ℕP.m∸n+n≡m v≤L)
  ... | inj₂ L≤v = P.trans (P.cong₂ _+_ (ℕP.m≤n⇒m∸n≡0 L≤v) (ℕP.m≥n⇒m⊓n≡n L≤v)) P.refl

-- Each pivot contributes L.
jet-complement : ∀ {m n} {B : Matrix m n} (s : Smith B) L → jetDim s L + cokerLen s L ≡ rk s * L
jet-complement (S.pivot d _ nz _ _ s) L =
  P.trans (solve 4 (λ a p b q → (a :+ p) :+ (b :+ q) := (a :+ b) :+ (p :+ q)) P.refl
    (L ∸ v) (jetDim s L) (v ⊓ L) (cokerLen s L))
  (P.cong₂ _+_ (split v L) (jet-complement s L))
  where v = valuation T d nz
jet-complement (S.no-rows _) L = P.refl
jet-complement (S.no-cols _) L = P.refl
jet-complement (S.zeros _ _) L = P.refl

jet-zero : ∀ {m n} {B : Matrix m n} (s : Smith B) → jetDim s 0 ≡ 0
jet-zero (S.pivot d _ nz _ _ s) = P.cong₂ _+_ (ℕP.0∸n≡0 (valuation T d nz)) (jet-zero s)
jet-zero (S.no-rows _) = P.refl
jet-zero (S.no-cols _) = P.refl
jet-zero (S.zeros _ _) = P.refl

jet-mono : ∀ {m n} {B : Matrix m n} (s : Smith B) {L L′} → L ≤ L′ → jetDim s L ≤ jetDim s L′
jet-mono (S.pivot d _ nz _ _ s) le = ℕP.+-mono-≤ (ℕP.∸-monoˡ-≤ (valuation T d nz) le) (jet-mono s le)
jet-mono (S.no-rows _) le = z≤n
jet-mono (S.no-cols _) le = z≤n
jet-mono (S.zeros _ _) le = z≤n

-- L = 1: the number of pivots of order 0, that is the rank of A(0).
jet-one : ∀ {m n} {B : Matrix m n} (s : Smith B) → jetDim s 1 ≡ z0 s
jet-one (S.pivot d _ nz _ _ s) = P.cong₂ _+_ (one-∸ (valuation T d nz)) (jet-one s)
  where
  one-∸ : ∀ v → 1 ∸ v ≡ ind v
  one-∸ zero = P.refl
  one-∸ (suc v) = ℕP.0∸n≡0 v
jet-one (S.no-rows _) = P.refl
jet-one (S.no-cols _) = P.refl
jet-one (S.zeros _ _) = P.refl

-- For L at least every order, the jet dimension is R·L − δ R.
jet-eventual : ∀ {m n} {B : Matrix m n} (s : Smith B) L → (∀ i → i ℕ.< rk s → σ s i ≤ L) →
  jetDim s L + δ s (rk s) ≡ rk s * L
jet-eventual (S.pivot d _ nz _ _ s) L h =
  P.trans (solve 4 (λ a p v q → (a :+ p) :+ (v :+ q) := (a :+ v) :+ (p :+ q)) P.refl
    (L ∸ v) (jetDim s L) v (δ s (rk s)))
  (P.cong₂ _+_ (ℕP.m∸n+n≡m (h 0 (s≤s z≤n))) (jet-eventual s L (λ i lt → h (suc i) (s≤s lt))))
  where v = valuation T d nz
jet-eventual (S.no-rows _) L h = P.refl
jet-eventual (S.no-cols _) L h = P.refl
jet-eventual (S.zeros _ _) L h = P.refl

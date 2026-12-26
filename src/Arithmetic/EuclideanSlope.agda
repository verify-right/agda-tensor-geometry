{-# OPTIONS --safe --without-K #-}
-- Multiplicative slopes of integral Euclidean lattices, without logarithms.
--
-- Setting. An integral Euclidean lattice E of rank n has a Gram matrix H (n × n over ℤ, symmetric, positive
-- definite) and covolume² det H > 0. A saturated sublattice F ⊆ E of rank r has covolume² D(F) = det of its Gram
-- matrix, again a positive integer. The Arakelov degree is deg F = −½ log D(F), so the slope is
--     μ(F) = deg F / r = −log D(F) / (2 r).
-- Comparing μ(F₁) ≤ μ(F₂) means D₁^(1/r₁) ≥ D₂^(1/r₂), i.e. D₁^r₂ ≥ D₂^r₁ after raising to the power r₁r₂.
-- We take this integer inequality as the definition. A larger covolume gives a smaller slope.
--
-- Contents.
--   * `Slope`, `_≤ₛ_`: pairs (r , D), r ≥ 1, D ≥ 1; `≤ₛ-total` and `≤ₛ-trans` (a total preorder, no reals).
--   * `_⊕_` and `seesaw`: the mediant (r₁ + r₂ , D₁ D₂) of an extension lies between its two slopes. This is the
--     multiplicative counterpart of the seesaw of `HN.Mediant`, where degrees add and covolumes multiply.
--   * `Semistable`: for a family of saturated sublattices with rank and covolume², `D(F)^n ≥ (det H)^r`,
--     equivalently μ(F) ≤ μ(E) for every F (`semistable-slope`).
--   * `semistable-dec`: decidability relative to a finite list that contains every member of the family.
--     Each single slope comparison is decidable, but quantification over an infinite family is not decided by that.
--   * `tensor-degree`: if det H_E = a and det H_F = b, then det (H_E ⊗ H_F) = a^n · b^m for ranks m, n.
--     (The exponent of a is the rank of the other factor; this is `Matrix.KroneckerDeterminant.det-⊗`.)
--
-- Positive definiteness enters only through det H > 0, recorded in `GramData`; the Sylvester criterion is not
-- formalised here. The enumeration of saturated sublattices (Plücker) is outside this module: the family and its
-- covolume² function are parameters.
--
-- Source: Chen–Yuan, arXiv:2611.28474v2 (slopes and semistability of Euclidean lattices). For the classical
-- notion see U. Stuhler, "Eine Bemerkung zur Reduktionstheorie quadratischer Formen", Arch. Math. 27 (1976), and
-- J.-B. Bost, "Périodes et isogénies des variétés abéliennes sur les corps de nombres", Séminaire Bourbaki 795 (1995).
module Arithmetic.EuclideanSlope where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Arithmetic.EnergyCertificate using (pow-reflect)

------------------------------------------------------------------------
-- Power laws on ℕ

^-distrib-* : ∀ a b k → (a * b) ^ k ≡ a ^ k * b ^ k
^-distrib-* a b zero = refl
^-distrib-* a b (suc k) = trans (cong ((a * b) *_) (^-distrib-* a b k)) (swap a b (a ^ k) (b ^ k))
  where
  swap : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  swap = solve-∀

^-swap : ∀ a r s → (a ^ r) ^ s ≡ (a ^ s) ^ r
^-swap a r s = trans (NP.^-*-assoc a r s) (trans (cong (a ^_) (NP.*-comm r s)) (sym (NP.^-*-assoc a s r)))

------------------------------------------------------------------------
-- Slopes

-- (rank , covolume²), both positive.
record Slope : Set where
  constructor slope
  field
    rank : ℕ
    covol : ℕ
    rank-pos : 0 < rank
    covol-pos : 0 < covol

open Slope

-- s₁ ≤ₛ s₂  iff  D₂^r₁ ≤ D₁^r₂ : the slope order, reversed relative to covolume.
_≤ₛ_ : Slope → Slope → Set
s₁ ≤ₛ s₂ = covol s₂ ^ rank s₁ ≤ covol s₁ ^ rank s₂

≤ₛ-refl : ∀ s → s ≤ₛ s
≤ₛ-refl s = NP.≤-refl

≤ₛ-total : ∀ s₁ s₂ → s₁ ≤ₛ s₂ ⊎ s₂ ≤ₛ s₁
≤ₛ-total s₁ s₂ = NP.≤-total (covol s₂ ^ rank s₁) (covol s₁ ^ rank s₂)

-- Transitivity: raise both hypotheses to the powers r₃, r₁ and cancel the r₂-th power.
≤ₛ-trans : ∀ {s₁ s₂ s₃} → s₁ ≤ₛ s₂ → s₂ ≤ₛ s₃ → s₁ ≤ₛ s₃
≤ₛ-trans {s₁} {s₂} {s₃} h₁₂ h₂₃ = pow-reflect r₂ (D₃ ^ r₁) (D₁ ^ r₃) (rank-pos s₂) final
  where
  r₁ = rank s₁; r₂ = rank s₂; r₃ = rank s₃
  D₁ = covol s₁; D₂ = covol s₂; D₃ = covol s₃
  step₁ : (D₃ ^ r₂) ^ r₁ ≤ (D₂ ^ r₃) ^ r₁
  step₁ = NP.^-monoˡ-≤ r₁ h₂₃
  step₂ : (D₂ ^ r₁) ^ r₃ ≤ (D₁ ^ r₂) ^ r₃
  step₂ = NP.^-monoˡ-≤ r₃ h₁₂
  final : (D₃ ^ r₁) ^ r₂ ≤ (D₁ ^ r₃) ^ r₂
  final = P.subst₂ _≤_ (^-swap D₃ r₂ r₁) (^-swap D₁ r₂ r₃)
    (NP.≤-trans step₁ (P.subst (_≤ (D₁ ^ r₂) ^ r₃) (^-swap D₂ r₁ r₃) step₂))

------------------------------------------------------------------------
-- Mediant of an extension: ranks add, covolumes multiply

_⊕_ : Slope → Slope → Slope
s₁ ⊕ s₂ = slope (rank s₁ + rank s₂) (covol s₁ * covol s₂)
  (NP.<-≤-trans (rank-pos s₁) (NP.m≤m+n _ _))
  (NP.*-mono-< (covol-pos s₁) (covol-pos s₂))

-- Seesaw: if s₁ ≤ s₂ then s₁ ≤ s₁ ⊕ s₂ ≤ s₂.
seesaw-left : ∀ {s₁ s₂} → s₁ ≤ₛ s₂ → s₁ ≤ₛ (s₁ ⊕ s₂)
seesaw-left {s₁} {s₂} h =
  P.subst₂ _≤_ (sym (^-distrib-* D₁ D₂ r₁)) (sym (NP.^-distribˡ-+-* D₁ r₁ r₂)) (NP.*-monoʳ-≤ (D₁ ^ r₁) h)
  where
  r₁ = rank s₁; r₂ = rank s₂; D₁ = covol s₁; D₂ = covol s₂

seesaw-right : ∀ {s₁ s₂} → s₁ ≤ₛ s₂ → (s₁ ⊕ s₂) ≤ₛ s₂
seesaw-right {s₁} {s₂} h =
  P.subst₂ _≤_ (sym (NP.^-distribˡ-+-* D₂ r₁ r₂)) (sym (^-distrib-* D₁ D₂ r₂)) (NP.*-monoˡ-≤ (D₂ ^ r₂) h)
  where
  r₁ = rank s₁; r₂ = rank s₂; D₁ = covol s₁; D₂ = covol s₂

------------------------------------------------------------------------
-- Semistability relative to a family of saturated sublattices

module Semistability (n detH : ℕ) {Sub : Set} (rk D : Sub → ℕ) where

  -- D(F)^n ≥ (det H)^rank F for every saturated F.
  Semistable : Set
  Semistable = ∀ F → detH ^ rk F ≤ D F ^ n

  -- Semistability is μ(F) ≤ μ(E) for all F, with E = (n , det H).
  semistable⇒slope : (n-pos : 0 < n) (detH-pos : 0 < detH) → Semistable →
    ∀ F (rk-pos : 0 < rk F) (D-pos : 0 < D F) → slope (rk F) (D F) rk-pos D-pos ≤ₛ slope n detH n-pos detH-pos
  semistable⇒slope _ _ ss F _ _ = ss F

  slope⇒semistable : (n-pos : 0 < n) (detH-pos : 0 < detH) →
    (∀ F (rk-pos : 0 < rk F) (D-pos : 0 < D F) → slope (rk F) (D F) rk-pos D-pos ≤ₛ slope n detH n-pos detH-pos) →
    (∀ F → 0 < rk F) → (∀ F → 0 < D F) → Semistable
  slope⇒semistable n-pos detH-pos h rk-pos D-pos F = h F (rk-pos F) (D-pos F)

  -- Decidable when a finite list contains every sublattice.
  module _ (enum : List Sub) (complete : ∀ F → F ∈ enum) where

    semistable-dec : Dec Semistable
    semistable-dec with All.all? (λ F → detH ^ rk F NP.≤? D F ^ n) enum
    ... | yes all = yes (λ F → All.lookup all (complete F))
    ... | no ¬all = no (λ ss → ¬all (All.tabulate (λ {F} _ → ss F)))

------------------------------------------------------------------------
-- Degree of a tensor product

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Integer.Properties as ℤP using (+-*-commutativeRing; pos-*)
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring +-*-commutativeRing) as Exp using ()
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix)
open import Matrix.Determinant +-*-commutativeRing using (det)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring +-*-commutativeRing) using (_⊗_)
import Matrix.KroneckerDeterminant +-*-commutativeRing as KD

-- Gram matrix with its covolume², a positive natural equal to the determinant.
-- Symmetry and positive definiteness imply covol² > 0 but are not used.
record GramData (n : ℕ) : Set where
  field
    H : Matrix n n
    covol² : ℕ
    covol²-pos : 0 < covol²
    det-eq : det H ≡ + covol²

pos-^ : ∀ a k → + (a ^ k) ≡ (+ a) Exp.^ k
pos-^ a zero = refl
pos-^ a (suc k) = trans (pos-* a (a ^ k)) (cong (+ a ℤ.*_) (pos-^ a k))

-- D(E ⊗ F) = D(E)^(rank F) · D(F)^(rank E).
tensor : ∀ {m n} → GramData m → GramData n → GramData (m * n)
tensor {m} {n} E F = record
  { H = E.H ⊗ F.H
  ; covol² = E.covol² ^ n * F.covol² ^ m
  ; covol²-pos = NP.*-mono-< (NP.m^n>0 E.covol² {{>-nonZero E.covol²-pos}} n) (NP.m^n>0 F.covol² {{>-nonZero F.covol²-pos}} m)
  ; det-eq = trans (KD.det-⊗ E.H F.H)
      (trans (cong₂ ℤ._*_ (P.cong (Exp._^ n) E.det-eq) (P.cong (Exp._^ m) F.det-eq))
        (sym (trans (pos-* (E.covol² ^ n) (F.covol² ^ m)) (cong₂ ℤ._*_ (pos-^ E.covol² n) (pos-^ F.covol² m)))))
  }
  where
  module E = GramData E
  module F = GramData F
  cong₂ = P.cong₂

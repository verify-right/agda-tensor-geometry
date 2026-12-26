{-# OPTIONS --safe --without-K #-}

-- Irreducibility of the standard polytabloid span over ℚ.
--
-- Setting.  The standard polytabloids b₀,…,b_{m−1} of the a × k rectangle
-- (`Arithmetic.StandardTableauList.Standard`) are integer functions on words
-- of length d = size (rect a k).  Embed them into the ℚ-module of word
-- functions (`Algebra.PointwiseModule`) with the form ⟨x,y⟩ = Σ_w x(w)y(w)
-- (`Algebra.WordForm`).  The hypotheses of
-- `Algebra.RankOneIrreducible.irreducible-char0` hold:
--   * ⟨ιb_s, ιb_t⟩ = ι⟨b_s,b_t⟩ (`Tensor.WordFormIntegerCast.pair-cast`);
--   * det G = ι(det G_ℤ) with det G_ℤ = n+1 > 0
--     (`Arithmetic.SpechtStandardSort.std-det-G-positive`,
--      `Matrix.Determinant.Hom.det-hom`);
--   * the graph {G(t,u) ≠ 0} is connected: it contains the image of the
--     integer graph of `Arithmetic.StandardTableauConnected.connectedℤ`,
--     because ι reflects zero;
--   * ℚ has characteristic 0 and inverses of nonzero elements.
-- Result (`specht-irreducible`).  Let W be a predicate on word functions
-- over ℚ that is closed under equality, scalars and the rank-one maps
-- κ_t x = ⟨b_t,x⟩ b_t.  If W contains Σ c_s b_s with some c_j ≠ 0, then W
-- contains every b_u.
-- Source context: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).

open import Data.Nat.Base as ℕ using (ℕ)

module Arithmetic.SpechtRational (a k : ℕ) where

open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; 1/_; ≢-nonZero)
import Data.Rational.Properties as QP
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Algebra.Bundles using (CommutativeRing)

open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring QP.+-*-commutativeRing) using (_×_)
open import Arithmetic.IntegerRational using (ι; isRingHomomorphism; injective)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism using (det-hom)
import Matrix.Determinant Z.+-*-commutativeRing as DZ
import Matrix.Determinant QP.+-*-commutativeRing as DQ
open import Tensor.SpechtColumns using (size)
open import Tensor.WordBasis using (inner)
open import Arithmetic.SpechtVector using (rect)
open import Arithmetic.SpechtStandardSort using (std-det-G-positive)
open import Arithmetic.StandardTableauList using (standardTableaux; distinct; module Standard)
open import Arithmetic.StandardTableauConnected using (Edgeℤ; connectedℤ)

private
  d : ℕ
  d = size (rect a k)

  module S = Standard a k

import Algebra.PointwiseModule QP.+-*-commutativeRing (Vec (Fin a) d) as P
import Algebra.WordForm QP.+-*-commutativeRing a d as Q
open import Tensor.WordFormIntegerCast a d using (cast; pair-cast; pair-zero; ι-nat)
open import Arithmetic.RationalDeterminant using (det-image)
open import Algebra.RankOneIrreducible P.pointwise
  using (NonzeroUnit; Char0; Invariant; irreducible-char0; Connected; comb)

-- The polytabloids in the rational module.
vec : Fin S.m → Vec (Fin a) d → ℚ
vec i = cast (S.b i)

private
  Gℤ : Fin S.m → Fin S.m → ℤ
  Gℤ i j = inner (S.b i) (S.b j)

  Gℚ : Fin S.m → Fin S.m → ℚ
  Gℚ i j = Q.wordPair (vec i) (vec j)

  Gℚ≡ι : ∀ i j → Gℚ i j ≡ ι (Gℤ i j)
  Gℚ≡ι i j = pair-cast (S.b i) (S.b j)

------------------------------------------------------------------------
-- Connectivity over ℚ

  edge : ∀ i j → Edgeℤ a k i j → ¬ Gℚ j i ≡ 0ℚ
  edge i j ne z = ne (pair-zero (S.b j) (S.b i) z)

  walk : ∀ {i j} → Star (Edgeℤ a k) i j → Star (λ x y → ¬ Gℚ y x ≡ 0ℚ) i j
  walk ε = ε
  walk {i} (_◅_ {j = j} e es) = edge i j e ◅ walk es

connectedℚ : Connected Q.wordForm vec
connectedℚ i j = walk (connectedℤ a k i j)

------------------------------------------------------------------------
-- Scalars: ℚ has inverses and characteristic 0

nonzero-unit : NonzeroUnit
nonzero-unit {x} ne = 1/_ x {{≢-nonZero ne}} , QP.*-inverseˡ x {{≢-nonZero ne}}

char0 : Char0
char0 n e = go (injective (trans (ι-nat (ℕ.suc n)) e))
  where
  go : ¬ (+ ℕ.suc n) ≡ + 0
  go ()

------------------------------------------------------------------------
-- Determinant transport

private
  det-ℚ : ∃ λ n → DQ.det Gℚ ≡ ℕ.suc n × 1ℚ
  det-ℚ = det-image Gℤ Gℚ Gℚ≡ι pos
    where
    pos : + 0 ZB.< DZ.det Gℤ
    pos = std-det-G-positive a k (standardTableaux a k) (distinct a k)

-- The abstract theorem for an arbitrary family over ℚ (kept separate from the large Specht terms).
rational-irreducible : ∀ {m} (v : Fin m → Vec (Fin a) d → ℚ) {ℓw} {W : (Vec (Fin a) d → ℚ) → Set ℓw} →
  Invariant Q.wordForm v W → ∀ {n} →
  DQ.det (λ i j → Q.wordPair (v i) (v j)) ≡ ℕ.suc n × 1ℚ → Connected Q.wordForm v →
  ∀ (c : Fin m → ℚ) {j} → ¬ c j ≡ 0ℚ → W (comb c v) → ∀ u → W (v u)
rational-irreducible {m} v {W = W} inv {n} hd conn c {j} cj wc u =
  irreducible-char0 Q.wordForm {m} v nonzero-unit {W = W} inv QP._≟_ char0 {n} hd conn c {j} cj wc u

-- Core instance: an invariant predicate containing a nonzero combination contains every polytabloid.
specht-irreducible : ∀ {ℓw} {W : (Vec (Fin a) d → ℚ) → Set ℓw} →
  Invariant Q.wordForm vec W →
  ∀ (c : Fin S.m → ℚ) {j} → ¬ c j ≡ 0ℚ → W (comb c vec) → ∀ u → W (vec u)
specht-irreducible {W = W} inv = rational-irreducible {S.m} vec {W = W} inv {proj₁ det-ℚ} (proj₂ det-ℚ) connectedℚ

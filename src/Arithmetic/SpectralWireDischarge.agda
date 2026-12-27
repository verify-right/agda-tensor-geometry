{-# OPTIONS --safe --without-K #-}
-- Corollary 3.3 for general cuts as a source of the summand bound used by
-- `Arithmetic.SpectralCertificate.NetworkFactorization`.
--
-- Cor 3.3 (`cor-3-3-general-length`) gives, for a tensor T with Scalars 0 (rankCut N T),
-- legs i (selected) and j (unselected) and m with T ≼ EprM (pairF fs i j) m.
-- This is an UPPER bound on the price of T, so it can only feed `wire-upper`
-- (for a `NetWire` pair), never `wire-lower`.  `wire-lower`, and the base value
-- `E (k * dist) ≤ φ (wire a b k)` of a Diagonal pair, are not consequences of any restriction.
--
-- Everything is CONDITIONAL on the hypotheses of `WireRealization`:
--   * obj sends tensors to the objects priced by φ and respects restriction;
--   * each EprM (pairF fs i j) m is realized below a wire of exponent k
--     (the 2^k = m dimension bookkeeping and the distance are supplied, not derived);
--   * every pair of sites is a NetWire pair.
-- No existence of a certificate and no lower bound is claimed.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.SpectralWireDischarge {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _^_)
open import Data.List.Base using (length)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; _*_; _-_; 0ℚ)

import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape using (Sel; Unsel; maskAt)
open import Arithmetic.PriceGap
open import Arithmetic.SpectralCertificate

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Arithmetic.PairwiseFill Field _≟_ (λ {x} nz → inverse x nz) using (Scalars)
open import Arithmetic.CutExtractionGeneral isField inverse nontrivial using (Ne)
open import Arithmetic.CutExtractionGeneralLength isField inverse nontrivial using (cor-3-3-general-length)

module _ (P : Price) (X : Exp) (C : SpectralCertificate P X) (fs : _) where
  open Price P
  open Exp X
  open SpectralCertificate C

  record WireRealization : Set where
    field
      obj      : ∀ {ds} → Tensor ds → T
      obj-restricts : ∀ {ds es} {A : Tensor ds} {B : Tensor es} → Restricts A B → obj A ≼ obj B
      site     : Fin (length fs) → Site
      -- EprM (pairF fs i j) m is realized below a wire between the two sites
      epr-wire : ∀ i j m → Σ ℕ λ k → obj (EprM (pairF fs i j) m) ≼ wire (site i) (site j) k
      netwire  : ∀ i j → NetWire (site i) (site j)

  -- Cor 3.3 discharges the summand bound of NetworkFactorization (one side).
  module _ (W : WireRealization) where
   open WireRealization W
   summand-bound : ∀ (N : Mask fs) → Ne (Sel fs N) → Ne (Unsel fs N) →
    (A : Tensor fs) → Scalars 0 (rankCut N A) →
    Σ (Fin (length fs)) λ i → Σ (Fin (length fs)) λ j → Σ ℕ λ k →
      φ (obj A) ℚ.≤ E (natℚ k * dist (site i) (site j))
   summand-bound N ne₁ ne₂ A sc with cor-3-3-general-length fs N ne₁ ne₂ A sc
   ... | i , j , m , _ , _ , w , _ = i , j , proj₁ ew ,
        Q.≤-trans (mono (obj-restricts w))
          (Q.≤-trans (mono (proj₂ ew)) (wire-upper (netwire i j) (proj₁ ew)))
     where ew = epr-wire i j m

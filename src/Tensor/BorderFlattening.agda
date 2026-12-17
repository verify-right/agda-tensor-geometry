{-# OPTIONS --safe --without-K #-}
-- Border rank bound from leading coefficients (matrix form).
--
-- Let P be a polynomial ring over R with coefficient laws `Tensor.Coefficients.Laws`, and 1 ≠ 0 in R. If polynomial
-- matrices X : d × k and Y : k × d satisfy: every entry of X · Y has leading coefficient (degree h) equal to the
-- identity entry, then d ≤ k (`border-identity`): a polynomial degeneration of the d × d identity through inner
-- dimension k needs k ≥ d.
-- Proof: if k < d then det (X · Y) = 0 over P (`Tensor.RectangularDeterminant`), but its coefficient at degree d·h is
-- det I = 1 (`Tensor.LeadDeterminant.det-lead`), so 1 = 0.
-- Classical counterpart: border rank is at least flattening rank (lower semicontinuity of matrix rank).
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.BorderFlattening {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

open CommutativeRing R hiding (zero)
private module S = CommutativeRing P
open Tensor.Coefficients (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P)
open Laws L
open Leading L
open import Data.Nat.Base as N using (ℕ)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
import Matrix.Base
open Matrix.Base S.semiring using () renaming (Matrix to MatrixP; _·_ to _·P_)
open Matrix.Base semiring using (I)
open import Tensor.LeadDeterminant R P L using (det-lead)
open import Tensor.RectangularDeterminant P using (det-product-vanishes)
open import Matrix.Determinant R using (det-identity) renaming (det to detR)
import Matrix.Determinant
module DP = Matrix.Determinant P

border-identity : ∀ {d k h} (X : MatrixP d k) (Y : MatrixP k d) → (∀ i j → Lead h ((X ·P Y) i j) (I i j)) → d N.≤ k
border-identity {d} {k} {h} X Y lead with d NP.≤? k
... | yes le = le
... | no gt = ⊥-elim (nontrivial (trans (sym (det-identity d)) (trans (sym (proj₂ zero-lead′)) (nil (d N.* h)))))
  where
  lead-det : Lead (d N.* h) (DP.det (X ·P Y)) (detR (I {d}))
  lead-det = det-lead {h = h} {d = d} (X ·P Y) I lead
  zero-lead′ : Lead (d N.* h) S.0# (detR (I {d}))
  zero-lead′ = change (S.sym (det-product-vanishes X Y (NP.≰⇒> gt))) refl lead-det

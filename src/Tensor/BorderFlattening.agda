{-# OPTIONS --safe --without-K #-}
-- Border rank bound from leading coefficients (matrix form).
--
-- Let P be a polynomial ring over R with coefficient laws `Tensor.Coefficients.Laws`, and 1 ≠ 0 in R. If polynomial
-- matrices X : d × k and Y : k × d satisfy: every entry of X · Y has leading coefficient (degree h) equal to the
-- identity entry, then d ≤ k (`border-identity`): a polynomial degeneration of the d × d identity through inner
-- dimension k needs k ≥ d.
-- Proof: if k < d then det (X · Y) = 0 over P (`Tensor.RectangularDeterminant`), but its coefficient at degree d·h is
-- det I = 1 (`Tensor.LeadDeterminant.det-lead`), so 1 = 0.
-- Tensor form (`border-cut`): if `Tensor.Degeneration.Approx T h r` (Codex) and T has an r′ × r′ identity block across
-- a cut ds | es (indices u, v; as in `Tensor.CutLowerBound`), then r′ ≤ r. With X, Y the left and right factors of the
-- r polynomial terms at u, v (`left`, `right`, `value-cat`), every entry of X · Y has leading coefficient T(u, v) = δ.
-- This is a constructive obstruction to degeneration: flattening (cut) rank lower-bounds border rank.
-- Classical counterpart: border rank ≥ flattening rank, by lower semicontinuity of matrix rank (e.g. J. M. Landsberg,
-- Tensors: Geometry and Applications, AMS 2012, §3.2; exact proposition number still to be checked).
-- `cat` restates `Tensor.CutLowerBound.cat` (finite-field module) over any coefficients.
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
open import Data.Fin.Base using (Fin)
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

------------------------------------------------------------------------
-- Tensor form: an identity block across a cut bounds the number of terms of any polynomial degeneration.

open import Tensor.Index using (Index; Shape)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Unit.Base using (tt)
import Tensor.Degeneration
import Tensor.Decomposition
private
  module DP′ = Tensor.Decomposition S.commutativeSemiring
  module Deg = Tensor.Degeneration (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P) L
  open import Relation.Binary.PropositionalEquality using (_≡_; refl) renaming (sym to ≡-sym; trans to ≡-trans; cong to ≡-cong)

-- Concatenating indices across a cut.
cat : ∀ {ds es} → Index ds → Index es → Index (ds ++ es)
cat {[]} tt j = j
cat {d ∷ ds} (i , is) j = i , cat is j

-- Splitting a pure tensor across the cut.
left : ∀ {ds es} → DP′.Pure (ds ++ es) → DP′.Pure ds
left {[]} p = DP′.[]
left {d ∷ ds} (u DP′.∷ p) = u DP′.∷ left {ds} p

right : ∀ {ds es} → DP′.Pure (ds ++ es) → DP′.Pure es
right {[]} p = p
right {d ∷ ds} (u DP′.∷ p) = right {ds} p

value-cat : ∀ {ds es} (p : DP′.Pure (ds ++ es)) i j →
  DP′.value p (cat i j) S.≈ DP′.value (left {ds} p) i S.* DP′.value (right {ds} p) j
value-cat {[]} p tt j = S.sym (S.*-identityˡ _)
value-cat {d ∷ ds} (u DP′.∷ p) (i , is) j = S.trans (S.*-congˡ (value-cat {ds} p is j)) (S.sym (S.*-assoc _ _ _))

border-cut : ∀ {ds es h r r′} {T : Index (ds ++ es) → Carrier} → Deg.Approx T h r →
  (u : Fin r′ → Index ds) (v : Fin r′ → Index es) → (∀ k l → T (cat (u k) (v l)) ≈ I k l) → r′ N.≤ r
border-cut {ds} {es} {h} {r} {r′} {T} a u v idb = border-identity Xm Ym lead
  where
  open Deg.Approx a
  Xm : MatrixP r′ r
  Xm k m = DP′.value (left {ds} (terms m)) (u k)
  Ym : MatrixP r r′
  Ym m l = DP′.value (right {ds} (terms m)) (v l)
  lead : ∀ k l → Lead h ((Xm ·P Ym) k l) (I k l)
  lead k l = change (S.sym (sum-cong (λ m → value-cat {ds} (terms m) (u k) (v l)))) (idb k l) (sound (cat (u k) (v l)))
    where open import Algebra.Properties.CommutativeMonoid.Sum S.+-commutativeMonoid using () renaming (sum-cong-≋ to sum-cong)

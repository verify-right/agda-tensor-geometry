{-# OPTIONS --safe --without-K #-}
-- Complete converse of `Tensor.LocalSubrank.local-subrank-easy` for unit-minored supports.
--
-- Suppose restriction maps (L_A, M, L_B) send T_w = Σ_e w_e a_e ⊗ e_e ⊗ b_e to πᵇ·Δ_d, each w_e has order ≤ b or is
-- divisible by πᵇ⁺¹, and every d × d minor of A and of B is 0 or a unit (for instance an oriented incidence matrix,
-- `Matrix.IncidenceUnitMinored`).  Then there is a d-word K of columns with
--   * a left inverse of the r × d matrix A restricted to the columns K, and one of B restricted to K,
--   * π-order(w_e) ≤ b for the columns e of K                                            (`converse-unit`).
-- That is the common independent set of size d that `local-subrank-easy` consumes.
-- Proof: `Tensor.LocalSubrankConverseTw.converse` gives K with nonzero minors of L_A·A and L_B·B on K;
-- `Matrix.UnitMinorInverse.left-inverse` turns a nonzero minor of L·A into a left inverse of A on K when A is unit-minored
-- (nonzero minor extracted by Cauchy–Binet, then the transposed adjugate).
-- Without unit minors the statement fails: A = [2], B = [1], w = [1], p = 2, b = 0 satisfies the conclusion of `converse`
-- but T_w ≱ Δ₁ over ℤ₍₂₎.
-- Source: Chen–Yuan, arXiv:2611.28474v2, local subrank theorem; this module replaces its matroid-intersection step.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (Dec)
module Tensor.LocalSubrankConverseUnit {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (π≉0 : CommutativeRing._≈_ R π (CommutativeRing.0# R) → ⊥)
  (nonunit : ∀ x → CommutativeRing._≈_ R (CommutativeRing._*_ R π x) (CommutativeRing.1# R) → ⊥)
  (domain : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R)
          → CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R))
  (zero? : ∀ x → Dec (CommutativeRing._≈_ R x (CommutativeRing.0# R))) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup; allFin)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.List.Base using (_∷_; [])
open import Tensor.Finite (CommutativeRing.commutativeSemiring R)
open import Matrix.Compound R using (Word; minor)
open import Relation.Nullary using (¬_)
import Matrix.Selection semiring as Sel
open import Matrix.UnitMinorInverse R using (UnitMinored; left-inverse)
open import Tensor.PowerWeightedDiagonal R π using (pow; OrderLe)
import Tensor.WeightedDiagonal R as WD
import Tensor.LocalSubrankConverseTw R π π≉0 nonunit domain zero? as Tw

module _ {r s k d : ℕ} (b : ℕ) (A : Matrix r k) (B : Matrix s k) (w : Fin k → Carrier)
  (UA : UnitMinored A) (UB : UnitMinored B)
  (cls : ∀ e → OrderLe b (w e) ⊎ Σ[ z ∈ Carrier ] w e ≈ pow (suc b) * z)
  (LA : Matrix d r) (M : Matrix d k) (LB : Matrix d s) where

  converse-unit : act (LA ∷ M ∷ LB ∷ []) (WD.Tw A B w) ≈ᵗ WD.Δ₃ {d} (pow b)
    → Σ[ K ∈ Word k d ]
        (Σ[ NA ∈ Matrix d r ] (NA · (A · Sel.colsAt (lookup K))) ≋ I)
      × (Σ[ NB ∈ Matrix d s ] (NB · (B · Sel.colsAt (lookup K))) ≋ I)
      × (∀ i → OrderLe b (w (lookup K i)))
  private
    finish : Σ[ K ∈ Word k d ] (¬ minor (LA · A) (allFin d) K ≈ 0#) × (¬ minor (LB · B) (allFin d) K ≈ 0#)
        × (∀ i → OrderLe b (w (lookup K i))) →
      Σ[ K ∈ Word k d ]
        (Σ[ NA ∈ Matrix d r ] (NA · (A · Sel.colsAt (lookup K))) ≋ I)
      × (Σ[ NB ∈ Matrix d s ] (NB · (B · Sel.colsAt (lookup K))) ≋ I)
      × (∀ i → OrderLe b (w (lookup K i)))
    finish (K , nA , nB , ord) = K , left-inverse zero? {r} {k} {d} A UA LA K nA , left-inverse zero? {s} {k} {d} B UB LB K nB , ord

  converse-unit t = finish (Tw.converse {r} {s} {k} {d} b A B w cls LA M LB t)

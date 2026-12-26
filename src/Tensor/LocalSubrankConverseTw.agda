{-# OPTIONS --safe --without-K #-}
-- Converse of `local-subrank-easy` for weighted diagonal tensors, up to the choice of unimodular minors.
--
-- If restriction maps (L_A, M, L_B) send T_w = Σ_e w_e a_e ⊗ e_e ⊗ b_e to πᵇ·Δ_d, and each w_e either has
-- π-order ≤ b or is divisible by πᵇ⁺¹, then some d-word K of columns has
--   minor (L_A A) K ≠ 0,  minor (L_B B) K ≠ 0,  and π-order(w_e) ≤ b for e ∈ K        (`converse`).
-- It combines `Tensor.DiagonalContraction.contraction` (A′ diag(m·w) B′ᵗ = πᵇ I) with
-- `Tensor.LocalSubrankConverse.core`, taking v = m·w.  The hypothesis on w is the dichotomy
-- decided over ℤ₍ₚ₎ by `Arithmetic.LocalValuation.classify`.
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology, Thm 6.2 (converse, "N.2").
-- The paper then applies matroid intersection; here nonvanishing of minors is derived directly,
-- which gives column independence of A′ and B′ over the fraction field but not left inverses over R
-- unless the minors are units.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; ¬_)
module Tensor.LocalSubrankConverseTw {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (π≉0 : CommutativeRing._≈_ R π (CommutativeRing.0# R) → ⊥)
  (nonunit : ∀ x → CommutativeRing._≈_ R (CommutativeRing._*_ R π x) (CommutativeRing.1# R) → ⊥)
  (domain : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R)
          → CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R))
  (zero? : ∀ x → Dec (CommutativeRing._≈_ R x (CommutativeRing.0# R))) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (lookup; allFin)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) 
open import Matrix.Compound R using (Word; minor)
open import Tensor.PowerWeightedDiagonal R π using (pow; OrderLe)
import Tensor.WeightedDiagonal R as WD
open import Tensor.DiagonalContraction R using (contraction)
open import Tensor.LocalSubrankConverse R π π≉0 nonunit domain zero? using (core)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

module _ {r s k d : ℕ} (b : ℕ) (A : Matrix r k) (B : Matrix s k) (w : Fin k → Carrier)
  (cls : ∀ e → OrderLe b (w e) ⊎ Σ[ z ∈ Carrier ] w e ≈ pow (suc b) * z)
  (LA : Matrix d r) (M : Matrix d k) (LB : Matrix d s) where

  converse : act (LA ∷ M ∷ LB ∷ []) (WD.Tw A B w) ≈ᵗ WD.Δ₃ {d} (pow b)
    → Σ[ K ∈ Word k d ] (¬ minor (LA · A) (allFin d) K ≈ 0#) × (¬ minor (LB · B) (allFin d) K ≈ 0#)
        × (∀ i → OrderLe b (w (lookup K i)))
  converse t = core (LA · A) (LB · B) (λ e → sum (λ b′ → M b′ e) * w e) b (λ e → OrderLe b (w e)) cls′
    (contraction A B w LA M LB t)
    where
    cls′ : ∀ e → OrderLe b (w e) ⊎ Σ[ z ∈ Carrier ] sum (λ b′ → M b′ e) * w e ≈ pow (suc b) * z
    cls′ e with cls e
    ... | inj₁ o = inj₁ o
    ... | inj₂ (z , h) = inj₂ (sum (λ b′ → M b′ e) * z ,
          trans (*-congˡ h) (solve 3 (λ m p z′ → m :* (p :* z′) := p :* (m :* z′)) refl (sum (λ b′ → M b′ e)) (pow (suc b)) z))

{-# OPTIONS --safe --without-K #-}
-- Surjectivity of bounded-degree evaluation at unit-separated nodes: more coefficients than nodes.
--
-- `Arithmetic.VandermondeInverse` inverts the square Vandermonde matrix V i k = aᵢᵏ at d unit-separated nodes
-- (`Polynomial.UnitNodeVanishing.Sep`: every difference aⱼ − aᵢ, i < j, is a unit; over a field this holds exactly when the
-- nodes are distinct). Here the polynomial has d + k coefficients, so the evaluation matrix is d × (d + k):
--   Vw i κ = aᵢ^κ.
-- It has the explicit right inverse N_w = [N ; 0] (`Vw·Nw = I`, `right-inverse`): every table of d values is the
-- evaluation of a polynomial with d + k coefficients, namely the interpolant padded with zero coefficients
-- (`surjective`). So the evaluation map K^{d+k} → K^d is onto with an explicit section; no counting or choice is used.
-- With `VandermondeInverse.V-inj` (injectivity on d coefficients) and the root bound `Polynomial.Roots.roots-bound`
-- (injectivity when nodes ≥ coefficients), this gives the surjective/injective dichotomy used for SmallWood masks
-- (`SmallWood.PaddedInterpolation`, which proves the counting form).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.RectangularVandermonde {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; _≈_; refl; sym; trans; semiring; zeroʳ; +-identityʳ; +-cong; *-cong)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; toℕ; splitAt)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; length)
open import Data.Sum.Base using ([_,_]′)
open import Data.Product.Base using (Σ; _,_)
import Relation.Binary.PropositionalEquality as ≡
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Matrix.Base semiring using (Matrix; _·_; I; sum; sum-cong-≋; sum-zero; _≋_; ·-assoc; ·-cong; ·-identityˡ)
open import Freyd.Cokernel semiring using (sum-split)
open import Arithmetic.VandermondeInverse R using (pw; V; N; VN; node)

module _ (as : List Carrier) (sep : Sep as) (k : ℕ) where
  private
    d = length as

  -- Evaluation at the nodes of polynomials with d + k coefficients.
  Vw : Matrix d (d ℕ.+ k)
  Vw i κ = pw (node as sep i) (toℕ κ)

  -- The interpolation matrix padded with zero rows.
  Nw : Matrix (d ℕ.+ k) d
  Nw κ j = [ (λ k′ → N as sep k′ j) , (λ _ → 0#) ]′ (splitAt d κ)

  private
    Nw-left : ∀ k′ j → Nw (k′ ↑ˡ k) j ≡.≡ N as sep k′ j
    Nw-left k′ j = ≡.cong [ (λ k″ → N as sep k″ j) , (λ _ → 0#) ]′ (FP.splitAt-↑ˡ d k′ k)

    Nw-right : ∀ l j → Nw (d ↑ʳ l) j ≡.≡ 0#
    Nw-right l j = ≡.cong [ (λ k″ → N as sep k″ j) , (λ _ → 0#) ]′ (FP.splitAt-↑ʳ d k l)

    Vw-left : ∀ i k′ → Vw i (k′ ↑ˡ k) ≡.≡ V as sep i k′
    Vw-left i k′ = ≡.cong (pw (node as sep i)) (FP.toℕ-↑ˡ k′ k)

  right-inverse : Vw · Nw ≋ I
  right-inverse i j = trans (sum-split d k _)
    (trans (+-cong (sum-cong-≋ {d} (λ k′ → ≡.subst₂ (λ a b → (Vw i (k′ ↑ˡ k) * Nw (k′ ↑ˡ k) j) ≈ (a * b)) (Vw-left i k′) (Nw-left k′ j) refl)) (trans (sum-cong-≋ {k} (λ l → trans (*-cong refl (≡.subst (_≈ 0#) (≡.sym (Nw-right l j)) refl)) (zeroʳ _))) (sum-zero k)))
      (trans (+-identityʳ _) (VN as sep i j)))
    where open CommutativeRing R using ()

  -- Every table of d values is the evaluation of a polynomial with d + k coefficients.
  surjective : ∀ (f : Fin d → Carrier) → Σ (Fin (d ℕ.+ k) → Carrier) λ c → ∀ i → sum (λ κ → Vw i κ * c κ) ≈ f i
  surjective f = (λ κ → (Nw · F) κ Data.Fin.Base.zero) ,
    λ i → trans (sym (·-assoc Vw Nw F i Data.Fin.Base.zero))
      (trans (·-cong {A = Vw · Nw} {A′ = I} {B = F} {B′ = F} right-inverse (λ _ _ → refl) i Data.Fin.Base.zero)
             (·-identityˡ F i Data.Fin.Base.zero))
    where
    F : Matrix d 1
    F j _ = f j

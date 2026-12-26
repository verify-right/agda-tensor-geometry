{-# OPTIONS --safe --without-K #-}
-- The GL-action g^{⊗d} commutes with the permutation action on tensors.
--
-- A tensor is a coefficient function x : Word a d → ℤ. Positions act by (σ·x)(w) = x(σ·w)
-- (`Tensor.WordBasis.act`) and a matrix g by (g^{⊗d} x)(w) = Σ_v ∏ᵢ g(wᵢ,vᵢ) x(v)
-- (`Tensor.DeterminantTensor.act-power`).
--   * `term-act`: ∏ᵢ g(w_{p i}, vᵢ) = ∏ⱼ g(wⱼ, v_{p⁻¹ j}), reindexing a product over positions
--     (the product is a `sum` in the multiplicative monoid, permuted by `sum-permute`);
--   * `act-power-act`: g^{⊗d}(σ·x) = (g^{⊗d} x)∘(σ·), from `term-act` and the invariance
--     `Tensor.WordPermutation.box-act` of the word sum;
--   * `tableau-vector-act`: σ·v_τ = v_{τ∘σ} for the permuted-tableau vector v_τ = v∘(τ·), by `act-∘`.
-- Covariance of the column vector v itself under g (unequal heights) is not covered.
module Tensor.WordCovariance where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Function.Bundles using (mk↔ₛ′)
open import Data.Integer.Base as ZB using (ℤ)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (box; box-cong; term)
open import Matrix.Base R.semiring using (Matrix)
open import Algebra.Properties.CommutativeMonoid.Sum R.*-commutativeMonoid using (sum; sum-permute; sum-cong-≋)
open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordPermutation using (box-act; inv; act-inv)
open import Tensor.WordActionCompose using (_∘ₚ_; act-∘)
open import Tensor.DeterminantTensor using (act-power)
open import Tensor.SpechtColumns using (Shape; size; column-vector; tableau-vector)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

-- term (map g w) v = ∏ᵢ g(wᵢ, vᵢ)
term-prod : ∀ {a d} (g : Matrix a a) (w v : Word a d) →
  term (map g w) v ≡ sum {d} (λ i → g (lookup w i) (lookup v i))
term-prod g [] [] = refl
term-prod g (x ∷ w) (y ∷ v) = cong (g x y ⊗_) (term-prod g w v)

perm↔ : ∀ {d} → Perm d → Permutation d d
perm↔ p = mk↔ₛ′ (Perm.π p) (Perm.π⁻¹ p) (Perm.ππ⁻¹ p) (Perm.π⁻¹π p)

-- term (map g (p·w)) v = term (map g w) (p⁻¹·v)
term-act : ∀ {a d} (g : Matrix a a) (p : Perm d) (w v : Word a d) →
  term (map g (act p w)) v ≡ term (map g w) (act (inv p) v)
term-act {a} {d} g p w v =
  trans (term-prod g (act p w) v)
  (trans (sum-cong-≋ {d} pt)
  (trans (sym (sum-permute {d} f (perm↔ p)))
         (sym (term-prod g w (act (inv p) v)))))
  where
  open Perm p
  f : Fin d → ℤ
  f j = g (lookup w j) (lookup (act (inv p) v) j)
  pt : ∀ i → g (lookup (act p w) i) (lookup v i) ≡ f (π i)
  pt i = cong₂ g (lookup∘tabulate (λ j → lookup w (π j)) i)
    (sym (trans (lookup∘tabulate (λ j → lookup v (π⁻¹ j)) (π i)) (cong (lookup v) (π⁻¹π i))))

-- g^{⊗d}(σ·x) = (g^{⊗d} x)∘(σ·)
act-power-act : ∀ {a d} (g : Matrix a a) (p : Perm d) (x : Word a d → ℤ) (w : Word a d) →
  act-power g (λ v → x (act p v)) w ≡ act-power g x (act p w)
act-power-act {a} {d} g p x w =
  trans (box-cong {d = d} step) (box-act p (λ u → x u ⊗ term (map g (act p w)) u))
  where
  step : ∀ v → x (act p v) ⊗ term (map g w) v ≡ x (act p v) ⊗ term (map g (act p w)) (act p v)
  step v = cong (x (act p v) ⊗_)
    (sym (trans (term-act g p w (act p v)) (cong (term (map g w)) (act-inv p v))))

-- σ·v_τ = v_{τ∘σ}  (σ·x = x∘(σ·), v_τ = column-vector ∘ (τ·))
tableau-vector-act : ∀ a hs (τ σ : Perm (size hs)) (w : Word a (size hs)) →
  tableau-vector a hs τ (act σ w) ≡ tableau-vector a hs (τ ∘ₚ σ) w
tableau-vector-act a hs τ σ w = cong (column-vector a hs) (act-∘ τ σ w)

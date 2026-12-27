{-# OPTIONS --safe --without-K #-}
-- The tensor-power action of GL_a(ℤ) and SL_a(ℤ) on (ℤ^a)^{⊗d}.
--
-- A matrix g acts on a tensor x : Word a d → ℤ by (g^{⊗d} x)(w) = Σ_v (∏ᵢ g(wᵢ,vᵢ)) x(v)
-- (`Tensor.DeterminantTensor.act-power`). This module proves that it is a left action of the
-- multiplicative monoid of matrices:
--   * `act-id`:    I^{⊗d} x = x;
--   * `act-comp`:  (g·h)^{⊗d} x = g^{⊗d} (h^{⊗d} x), from
--     `Tensor.Presheaf.power-presheaf`;
--   * `act-cong`:  the action is a function of the coefficient function pointwise.
-- Matrices of determinant 1 form the submonoid `SL a`; `_·ₛₗ_` and `Iₛₗ` use `det-mul` and
-- `det-identity`. Over ℤ this is the group SL_a(ℤ) in the sense that the inverse exists whenever
-- an integer inverse does; no inverse is needed for the laws here.
-- Link with the determinant: `act-comp-Δpow` shows that the scalars det(g)^k of
-- `Tensor.DeterminantTensorPower.covariance-Δpow` multiply along composition, i.e.
-- det(g·h)^k = det(g)^k · det(h)^k, which is `det-mul` raised to the k-th power.
-- Source: tensor-power action of GL(V) in Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Tensor.SLAction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; map)
open import Data.Vec.Properties using (map-∘)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing
  using (box; box-cong; box-scale; term; term-expansion; det; det-mul; det-identity)
open import Matrix.Base R.semiring using (Matrix; _·_; I)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:*_)
open import Shape.Category using (IsPresheaf)
open import Tensor.Presheaf Z.+-*-commutativeRing using (power-presheaf)
open import Tensor.WordBasis using (Word)
open import Tensor.DeterminantTensor using (act-power)
open import Tensor.DeterminantTensorPower using (Δpow; powZ; covariance-Δpow)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

Tensor : ℕ → ℕ → Set
Tensor a d = Word a d → ℤ

------------------------------------------------------------------------
-- Action laws

-- `act-power` is `Tensor.Presheaf.power` over ℤ, so its laws are those of the presheaf of tensors,
-- restricted to one matrix repeated on every leg.
module Power {d} = IsPresheaf (power-presheaf d)

act-cong : ∀ {a d} (g : Matrix a a) {x y : Tensor a d} → (∀ v → x v ≡ y v) → ∀ w → act-power g x w ≡ act-power g y w
act-cong g = Power.act-cong {f = g} {g} (λ _ _ → refl)

act-id : ∀ {a d} (x : Tensor a d) (w : Word a d) → act-power I x w ≡ x w
act-id = Power.act-id

act-comp : ∀ {a d} (g h : Matrix a a) (x : Tensor a d) (w : Word a d) →
  act-power (g · h) x w ≡ act-power g (act-power h x) w
act-comp = Power.act-⨾

-- term (map (g·h) w) v = Σ_u term (map g w) u · term (map h u) v
term-comp : ∀ {a d} (g h : Matrix a a) (w v : Word a d) →
  term (map (g · h) w) v ≡ box (λ u → term (map g w) u ⊗ term (map h u) v)
rowsum : ∀ {a} → (Fin a → ℤ) → Matrix a a → Fin a → ℤ
rowsum r h j = sum (λ l → r l ⊗ h l j)

term-comp g h w v = trans (cong (λ rs → term rs v) (map-∘ (λ r j → rowsum r h j) g w)) (term-expansion (map g w) h v)

------------------------------------------------------------------------
-- The special linear monoid

SL : ℕ → Set
SL a = Σ (Matrix a a) (λ g → det g ≡ + 1)

_·ₛₗ_ : ∀ {a} → SL a → SL a → SL a
(g , dg) ·ₛₗ (h , dh) = g · h , trans (det-mul g h) (trans (cong₂ _⊗_ dg dh) refl)

Iₛₗ : ∀ {a} → SL a
Iₛₗ {a} = I , det-identity a

-- g ∈ SL fixes Δ_a^{⊗k}
Δpow-fixed : ∀ {a} k (g : SL a) (w : Word a (k * a)) → act-power (proj₁ g) (Δpow a k) w ≡ Δpow a k w
Δpow-fixed k (g , dg) w = trans (covariance-Δpow g k w) (trans (cong (λ x → Δpow _ k w ⊗ powZ x k) dg) (trans (cong (Δpow _ k w ⊗_) (powZ-one k)) (Z.*-identityʳ _)))
  where
  powZ-one : ∀ k → powZ (+ 1) k ≡ + 1
  powZ-one zero = refl
  powZ-one (suc k) = trans (Z.*-identityˡ (powZ (+ 1) k)) (powZ-one k)

-- the scalars of covariance multiply along composition
act-comp-Δpow : ∀ {a} (g h : Matrix a a) k (w : Word a (k * a)) →
  act-power g (act-power h (Δpow a k)) w ≡ Δpow a k w ⊗ (powZ (det g) k ⊗ powZ (det h) k)
act-comp-Δpow {a} g h k w =
  trans (act-cong g (covariance-Δpow h k) w)
  (trans (box-cong {d = k * a} (λ v → solve 3 (λ d c t → (d :* c) :* t := c :* (d :* t)) refl (Δpow a k v) (powZ (det h) k) (term (map g w) v)))
  (trans (box-scale {d = k * a} (powZ (det h) k) (λ v → Δpow a k v ⊗ term (map g w) v))
  (trans (cong (powZ (det h) k ⊗_) (covariance-Δpow g k w))
    (solve 3 (λ ch d cg → ch :* (d :* cg) := d :* (cg :* ch)) refl (powZ (det h) k) (Δpow a k w) (powZ (det g) k)))))

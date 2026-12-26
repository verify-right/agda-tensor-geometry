{-# OPTIONS --safe --without-K #-}
-- The restriction algebra of tensors with a fixed number n = k+1 of legs over a commutative
-- semiring R with Carrier and equivalence in Set.
--
-- Objects are a vector of leg dimensions together with a tensor of that shape.  The preorder is
-- Strassen's restriction: x ≲ y when x is obtained from y by a matrix on each leg
-- (`Tensor.Restriction.Restricts`; the larger tensor is the second argument of `Restricts`).
-- The product ⊠ is the legwise Kronecker product (`Arithmetic.TensorKronLaws.K`), monotone by
-- `restricts-K`.  The diagonal tensor ⟨m⟩ has all legs of dimension m and entry 1 when all
-- indices agree; it is `Arithmetic.CopyRestriction.unit` relabelled to the shape (m,…,m).
-- The laws ⟨m⟩ ≲ ⟨n⟩ (m ≤ n) and ⟨m⟩ ⊠ ⟨n⟩ ≈ ⟨m·n⟩ are
-- `Arithmetic.UnitReindex.restricts-unit-inject` and `restricts-unit-kron(⁻)`, transported along
-- the equality of shapes labels m (1,…,1) ≡ (m,…,m).  At least one leg is needed: on zero legs
-- ⟨m⟩ = m·1.
-- Source of the notions: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384
-- (1988), doi:10.1515/crll.1988.384.102.  The instance is new bookkeeping, not new mathematics.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.RestrictionAlgebraConcrete (R : CommutativeSemiring lzero lzero) where

open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_) renaming (_*_ to _×ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_; toList; replicate; zipWith)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Function.Base using (const)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst)
open import Tensor.Finite R using (Tensor; Shape)
open import Tensor.Legwise using (Zip; end; leg)
open import Tensor.Restriction R using (Restricts; restricts-refl; restricts-trans)
open import Arithmetic.LegZip using (zipV)
open import Arithmetic.CopyRestriction R using (unit; labels)
open import Arithmetic.UnitReindex R using (restricts-unit-inject; restricts-unit-kron; restricts-unit-kron⁻)
open import Arithmetic.KroneckerMaps R using (restricts-kron)
open import Arithmetic.TensorKronLaws R using (K; restricts-K)
open import Tensor.RestrictionSpectrum using (RestrictionAlgebra)

-- Objects: n legs, a vector of dimensions and a tensor of that shape.
Obj : ℕ → Set
Obj n = Σ (Vec ℕ n) (λ v → Tensor (toList v))

private
  -- Restriction is invariant under transport along an equality of shapes.
  cast→ : ∀ {es fs} (p : es ≡ fs) (X : Tensor es) → Restricts X (subst Tensor p X)
  cast→ refl X = restricts-refl X

  cast← : ∀ {es fs} (p : es ≡ fs) (X : Tensor es) → Restricts (subst Tensor p X) X
  cast← refl X = restricts-refl X

  -- The legs of ⟨m⟩ on n legs: all of dimension m.
  labels-replicate : ∀ n m x → labels m (toList (replicate n x)) ≡ toList (replicate n m)
  labels-replicate zero    m x = refl
  labels-replicate (suc n) m x = cong (m ∷_) (labels-replicate n m x)

  -- Shape (1,…,1) with n = suc k legs, on which `unit` is defined.
  base : ∀ k → Shape
  base k = toList (replicate (suc k) 1)

  Δ : ∀ k m → Tensor (toList (replicate (suc k) m))
  Δ k m = subst Tensor (labels-replicate (suc k) m 1) (unit m (base k))

  -- Zip of two alphabet-labelled shapes: every leg has dimension m·n.
  zL : ∀ m n ds → Zip _×ₙ_ (labels m ds) (labels n ds) (labels (m ×ₙ n) ds)
  zL m n []       = end
  zL m n (d ∷ ds) = leg (zL m n ds)

  -- `unit` shapes ds are nonempty: labels m (1 ∷ _) matches the pattern of `UnitReindex`.
  Δ-mono : ∀ k {m n} → m ≤ n → Restricts (Δ k n) (Δ k m)
  Δ-mono k {m} {n} p =
    restricts-trans (cast← (labels-replicate (suc k) n 1) (unit n (base k)))
      (restricts-trans (restricts-unit-inject p 1 (toList (replicate k 1)))
                       (cast→ (labels-replicate (suc k) m 1) (unit m (base k))))

  Δ-mul : ∀ k m n → Restricts (Δ k (m ×ₙ n)) (K (replicate (suc k) m) (replicate (suc k) n) (Δ k m) (Δ k n))
  Δ-mul k m n =
    restricts-trans (cast← (labels-replicate (suc k) (m ×ₙ n) 1) (unit (m ×ₙ n) (base k)))
      (restricts-trans (restricts-unit-kron {m} {n} (base k) (zL m n (base k)))
        (restricts-kron (zL m n (base k)) (zipV _×ₙ_ (replicate (suc k) m) (replicate (suc k) n))
          (cast→ (labels-replicate (suc k) m 1) (unit m (base k)))
          (cast→ (labels-replicate (suc k) n 1) (unit n (base k)))))

  Δ-mul⁻ : ∀ k m n → Restricts (K (replicate (suc k) m) (replicate (suc k) n) (Δ k m) (Δ k n)) (Δ k (m ×ₙ n))
  Δ-mul⁻ k m n =
    restricts-trans
      (restricts-kron (zipV _×ₙ_ (replicate (suc k) m) (replicate (suc k) n)) (zL m n (base k))
        (cast← (labels-replicate (suc k) m 1) (unit m (base k)))
        (cast← (labels-replicate (suc k) n 1) (unit n (base k))))
      (restricts-trans (restricts-unit-kron⁻ {m} {n} (base k) (zL m n (base k)))
                       (cast→ (labels-replicate (suc k) (m ×ₙ n) 1) (unit (m ×ₙ n) (base k))))

-- Tensors on k+1 legs under restriction, Kronecker product and diagonal tensors.
tensorAlgebra : ℕ → RestrictionAlgebra
tensorAlgebra k = record
  { Tensor    = Obj (suc k)
  ; _≲_       = λ x y → Restricts (proj₂ y) (proj₂ x)
  ; ≲-refl    = λ {x} → restricts-refl (proj₂ x)
  ; ≲-trans   = λ p q → restricts-trans q p
  ; ⟨_⟩       = λ m → replicate (suc k) m , Δ k m
  ; _⊠_       = λ x y → zipWith _×ₙ_ (proj₁ x) (proj₁ y) , K (proj₁ x) (proj₁ y) (proj₂ x) (proj₂ y)
  ; unit-mono = Δ-mono k
  ; unit-mul  = Δ-mul k
  ; unit-mul⁻ = Δ-mul⁻ k
  ; ⊠-mono    = λ p q → restricts-K p q
  }

{-# OPTIONS --safe --without-K #-}
-- Direct sums in the restriction algebra of tensors, and additive spectra.
--
-- On `Obj n` (a vector of leg dimensions with a tensor of that shape; see
-- `Tensor.RestrictionAlgebraConcrete`) the direct sum adds the dimensions leg by leg and places
-- the two tensors in diagonal blocks.  Results, for n = k+1 legs over a commutative semiring:
--   `⊕-mono`      S ≲ S′ and T ≲ T′ imply S ⊕ T ≲ S′ ⊕ T′     (`Tensor.DirectSumRestriction`);
--   `⊕-unit`, `⊕-unit⁻`
--                 ⟨m⟩ ⊕ ⟨n⟩ and ⟨m+n⟩ restrict to each other     (`Tensor.DirectSumUnit`);
--   `F-unit-count`  an additive spectrum satisfies F⟨m+1⟩ = 1 + ⋯ + 1 (m+1 summands).
-- An `AdditiveSpectrum` is a spectrum (monotone, multiplicative, F⟨1⟩ = 1) that is also additive
-- on direct sums, with values in an abstract ordered monoid that carries a further operation
-- `_+ᵥ_`.  This is the definition of a spectral point in Strassen, "The asymptotic spectrum of
-- tensors", J. reine angew. Math. 384 (1988), doi:10.1515/crll.1988.384.102, §2.
-- No law relating `_+ᵥ_` to `_·_` or the order is assumed.
-- Not covered: distributivity of ⊠ over ⊕, and the transport of additivity along the grouping
-- and wire-appending maps of Chen–Yuan (arXiv:2611.28474v2).
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.RestrictionAdditive (R : CommutativeSemiring lzero lzero) where

open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Vec.Base using (Vec; zipWith; replicate)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Tensor.Restriction R using (Restricts; restricts-refl; restricts-trans; restricts-congʳ)
open import Tensor.RestrictionSpectrum
open import Tensor.RestrictionAlgebraConcrete R
open import Tensor.DirectSumRestriction R using (restricts-direct)
open import Tensor.DirectSumUnit R using (zlab; unit-direct)
open import Arithmetic.LegZip using (zipV)
open import Arithmetic.CopyRestriction R using (unit)
open import Tensor.Legwise using (Zip)
open Tensor.Legwise.Ops R using (direct)

------------------------------------------------------------------------
-- The direct sum of tensors with n legs

infixl 6 _⊕_
_⊕_ : ∀ {n} → Obj n → Obj n → Obj n
x ⊕ y = zipWith _+ₙ_ (proj₁ x) (proj₁ y) , direct (zipV _+ₙ_ (proj₁ x) (proj₁ y)) (proj₂ x) (proj₂ y)

-- Restriction is monotone for ⊕ (x ≲ x′ means that x is a restriction of x′).
⊕-mono : ∀ {n} {x x′ y y′ : Obj n} →
  Restricts (proj₂ x′) (proj₂ x) → Restricts (proj₂ y′) (proj₂ y) →
  Restricts (proj₂ (x′ ⊕ y′)) (proj₂ (x ⊕ y))
⊕-mono {x = x} {x′} {y} {y′} p q =
  restricts-direct (zipV _+ₙ_ (proj₁ x) (proj₁ y)) (zipV _+ₙ_ (proj₁ x′) (proj₁ y′)) p q

------------------------------------------------------------------------
-- ⟨m⟩ ⊕ ⟨n⟩ ≈ ⟨m+n⟩ for tensors with k+1 legs

-- The diagonal tensor ⟨m⟩ with its shape, as an element of `Obj (suc k)`.
⟨_⟩ᵏ : ∀ k → ℕ → Obj (suc k)
⟨ k ⟩ᵏ m = replicate (suc k) m , Δ k m

⊕-unit : ∀ k m n → Restricts (Δ k (m +ₙ n)) (proj₂ (⟨ k ⟩ᵏ m ⊕ ⟨ k ⟩ᵏ n))
⊕-unit k m n =
  restricts-trans (cast← (labels-replicate (suc k) (m +ₙ n) 1) (unit (m +ₙ n) (base k)))
    (restricts-trans (restricts-congʳ (unit-direct m n (base k)) (restricts-refl _))
      (restricts-direct (zipV _+ₙ_ (replicate (suc k) m) (replicate (suc k) n)) (zlab m n (base k))
        (cast→ (labels-replicate (suc k) m 1) (unit m (base k)))
        (cast→ (labels-replicate (suc k) n 1) (unit n (base k)))))

⊕-unit⁻ : ∀ k m n → Restricts (proj₂ (⟨ k ⟩ᵏ m ⊕ ⟨ k ⟩ᵏ n)) (Δ k (m +ₙ n))
⊕-unit⁻ k m n =
  restricts-trans
    (restricts-direct (zlab m n (base k)) (zipV _+ₙ_ (replicate (suc k) m) (replicate (suc k) n))
      (cast← (labels-replicate (suc k) m 1) (unit m (base k)))
      (cast← (labels-replicate (suc k) n 1) (unit n (base k))))
    (restricts-trans (restricts-congʳ (λ x → CommutativeSemiring.sym R (unit-direct m n (base k) x)) (restricts-refl _))
      (cast→ (labels-replicate (suc k) (m +ₙ n) 1) (unit (m +ₙ n) (base k))))

------------------------------------------------------------------------
-- Restriction algebras with a direct sum

record AdditiveRestrictionAlgebra : Set₁ where
  field
    algebra : RestrictionAlgebra
  open RestrictionAlgebra algebra public
  field
    _⊕ᴬ_      : Tensor → Tensor → Tensor
    ⊕ᴬ-mono   : ∀ {x x′ y y′} → x ≲ x′ → y ≲ y′ → (x ⊕ᴬ y) ≲ (x′ ⊕ᴬ y′)
    unit-add  : ∀ m n → (⟨ m ⟩ ⊕ᴬ ⟨ n ⟩) ≲ ⟨ m +ₙ n ⟩
    unit-add⁻ : ∀ m n → ⟨ m +ₙ n ⟩ ≲ (⟨ m ⟩ ⊕ᴬ ⟨ n ⟩)

-- Tensors with k+1 legs: restriction, ⊠, ⊕ and diagonal tensors.
tensorAdditiveAlgebra : ℕ → AdditiveRestrictionAlgebra
tensorAdditiveAlgebra k = record
  { algebra   = tensorAlgebra k
  ; _⊕ᴬ_      = _⊕_
  ; ⊕ᴬ-mono   = ⊕-mono
  ; unit-add  = ⊕-unit k
  ; unit-add⁻ = ⊕-unit⁻ k
  }

-- A spectral point: a spectrum that is additive on direct sums.
record AdditiveSpectrum (A : AdditiveRestrictionAlgebra) (M : OrderedMonoid) : Set where
  open AdditiveRestrictionAlgebra A
  open OrderedMonoid M
  field
    spectrum : Spectrum algebra M
    _+ᵥ_     : V → V → V
  open Spectrum spectrum public
  field
    F-⊕ : ∀ x y → F (x ⊕ᴬ y) ≡ F x +ᵥ F y

  -- m+1 copies of 𝟏, added.
  count : ℕ → V
  count zero    = 𝟏
  count (suc m) = 𝟏 +ᵥ count m

  -- F⟨m+1⟩ = 1 + ⋯ + 1: an additive spectrum is determined on the diagonal tensors.
  F-unit-count : ∀ m → F ⟨ suc m ⟩ ≡ count m
  F-unit-count zero    = F-one
  F-unit-count (suc m) =
    trans (F-cong (unit-add⁻ 1 (suc m)) (unit-add 1 (suc m)))
      (trans (F-⊕ ⟨ 1 ⟩ ⟨ suc m ⟩) (trans (cong (_+ᵥ F ⟨ suc m ⟩) F-one) (cong (𝟏 +ᵥ_) (F-unit-count m))))

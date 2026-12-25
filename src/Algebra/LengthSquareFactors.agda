{-# OPTIONS --safe --without-K #-}
-- Square-ification of a rectangular relation matrix.
-- For P : g × b, the padded matrix [0; P] : (b+g) × b has a Smith form whose first b rows give a square
-- matrix P′ : b × b (`Algebra.SmithTopRows`). The row spaces of P and P′ coincide:
--     Q · P ≋ P′  and  W · P′ ≋ P   for suitable Q : b × g, W : g × b.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthSquareFactors {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R using (Carrier; _≈_; 0#; semiring; refl; sym; trans; +-identityˡ; zeroʳ)
open import Data.Nat.Base as ℕ using (ℕ)
import Relation.Binary.PropositionalEquality as P
open import Data.Fin.Base using (Fin; _↑ʳ_)
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; sum-cong-≋; sum-zero)
open import Matrix.BlockCat semiring
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithTopRows R using (top-rows; through-top; top-through; smith-zero-rows)

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  ≡⇒≈ : ∀ {x y : Carrier} → x P.≡ y → x ≈ y
  ≡⇒≈ P.refl = refl

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

-- The padded matrix and its Smith result.
pad : ∀ {g b} → Matrix g b → Matrix (b ℕ.+ g) b
pad P = vcat Zm P

module _ {g b : ℕ} (P : Matrix g b) (rp : S.Result (pad P)) where
  private
    s = S.Result.normal rp
    e = S.Result.equivalent rp

  square : Matrix b b
  square = top-rows e (smith-zero-rows s)

  -- Q · P ≋ P′
  square-from : ∃ λ (Q : Matrix b g) → (Q · P) ≋ square
  square-from = rcols b g X , ≋-sym (≋-trans (≋-sym eq) (≋-trans (·-cong {B = pad P} (hcat-eta b g X) ≋-refl)
    (≋-trans (hcat-vcat (lcols b g X) (rcols b g X) Zm P)
      (≋-trans (⊞-cong {B = rcols b g X · P} (zr (lcols b g X)) ≋-refl) (λ i j → +-identityˡ _)))))
    where X = proj₁ (through-top e (smith-zero-rows s))
          eq = proj₂ (through-top e (smith-zero-rows s))

  -- W · P′ ≋ P
  square-to : ∃ λ (W : Matrix g b) → (W · square) ≋ P
  square-to = (λ i j → W (b ↑ʳ i) j) ,
    λ i j → trans (eq (b ↑ʳ i) j) (≡⇒≈ (vcat-↑ʳ {b} {g} (Zm {b} {b}) P i j))
    where W = proj₁ (top-through e (smith-zero-rows s))
          eq = proj₂ (top-through e (smith-zero-rows s))

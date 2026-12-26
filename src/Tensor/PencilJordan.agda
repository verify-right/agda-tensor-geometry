{-# OPTIONS --safe --without-K #-}
-- The Jordan pencil (I, lI + E) with E = e₀⊗e₁ (matrix unit E₀₁) is a restriction of W,
-- hence has border rank at most 2 with order 1 (`Tensor.WBorderTwo.W-border`).
--
-- W is the pencil (σ, E₀₀) on its first leg, where σ is the antidiagonal matrix.  Permuting the
-- last leg by the swap of Fin 2 turns σ into I and E₀₀ into E₀₁:
--   A₀ j k = I j (swap k),   A₁ j k = E j (swap k),   pencil A₀ A₁ ≈ W.
-- Then a unipotent change of the pencil basis, with matrix M = [[1,0],[l,1]], replaces the second
-- slice by l·(first slice) + (second slice) = lI + E.
-- The identity matrix on leg 2 and the swap on leg 3 are applied by `delta-left`; the pencil basis
-- change is a sum over two terms.
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.PencilJordan {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

open CommutativeRing R hiding (zero)
private
  RS = CommutativeRing.commutativeSemiring R
  PS = CommutativeRing.commutativeSemiring P
open import Tensor.Finite RS using (Tensor; Maps; _∷_; []; act; sum; sum-cong-≋; _≈ᵗ_)
open import Tensor.Restriction RS using (Restricts; restricts; restricts-congˡ)
open import Matrix.Base semiring using (Matrix; I; delta-left)
open import Tensor.PencilExact RS using (pencil)
open import Tensor.WBorderTwo R P L nontrivial using (W; W-border)
open import Tensor.Degeneration RS PS L using (Approx; restrict)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; ∃)
open import Data.Unit.Base using (tt)

swap : Fin 2 → Fin 2
swap zero = suc zero
swap (suc zero) = zero

-- The matrix unit E₀₁.
E : Matrix 2 2
E zero (suc zero) = 1#
E _ _ = 0#

-- Jordan block with eigenvalue l.
J : Carrier → Matrix 2 2
J l j k = l * I j k + E j k

-- The permutation matrix of swap: P k' k = I (swap k') k.
private
  Π : Matrix 2 2
  Π k′ k = I (swap k′) k

  B₀ B₁ : Matrix 2 2
  B₀ j k = I j (swap k)
  B₁ j k = E j (swap k)

  W≈pencil : ∀ x → pencil B₀ B₁ x ≈ W x
  W≈pencil (zero , zero , zero , tt) = refl
  W≈pencil (zero , zero , suc zero , tt) = refl
  W≈pencil (zero , suc zero , zero , tt) = refl
  W≈pencil (zero , suc zero , suc zero , tt) = refl
  W≈pencil (suc zero , zero , zero , tt) = refl
  W≈pencil (suc zero , zero , suc zero , tt) = refl
  W≈pencil (suc zero , suc zero , zero , tt) = refl
  W≈pencil (suc zero , suc zero , suc zero , tt) = refl

  -- Identity on leg 2 and the permutation on leg 3 act on a slice by A ↦ A ∘ swap.
  slice : ∀ (A : Matrix 2 2) j k → act (I ∷ (Π ∷ [])) (λ { (j , k , tt) → A j k }) (j , k , tt) ≈ A j (swap k)
  inner : ∀ (A : Matrix 2 2) j k → sum {2} (λ k′ → Π k k′ * A j k′) ≈ A j (swap k)
  inner A j k = delta-left (swap k) (λ k′ → A j k′)

  slice A j k = trans (sum-cong-≋ {2} {λ j′ → I j j′ * sum {2} (λ k′ → Π k k′ * A j′ k′)} {λ j′ → I j j′ * A j′ (swap k)} (λ j′ → *-cong refl (inner A j′ k)))
    (delta-left j (λ j′ → A j′ (swap k)))

  B₀swap : ∀ j k → B₀ j (swap k) ≈ I j k
  B₀swap j zero = refl
  B₀swap j (suc zero) = refl

  B₁swap : ∀ j k → B₁ j (swap k) ≈ E j k
  B₁swap j zero = refl
  B₁swap j (suc zero) = refl

  -- Unipotent basis change of the pencil.
  M : Carrier → Matrix 2 2
  M l zero zero = 1#
  M l zero (suc zero) = 0#
  M l (suc zero) zero = l
  M l (suc zero) (suc zero) = 1#

  comb₀ : ∀ x y → 1# * x + (0# * y + 0#) ≈ x
  comb₀ x y = trans (+-cong (*-identityˡ x) (trans (+-identityʳ _) (zeroˡ y))) (+-identityʳ x)

  comb₁ : ∀ l x y → l * x + (1# * y + 0#) ≈ l * x + y
  comb₁ l x y = +-cong refl (trans (+-identityʳ _) (*-identityˡ y))

  jordan-act : ∀ l → act (M l ∷ (I ∷ (Π ∷ []))) (pencil B₀ B₁) ≈ᵗ pencil I (J l)
  jordan-act l (zero , j , k , tt) = trans (+-cong (*-cong refl (trans (slice B₀ j k) (B₀swap j k)))
    (+-cong (*-cong refl (trans (slice B₁ j k) (B₁swap j k))) refl)) (comb₀ (I j k) (E j k))
  jordan-act l (suc zero , j , k , tt) = trans (+-cong (*-cong refl (trans (slice B₀ j k) (B₀swap j k)))
    (+-cong (*-cong refl (trans (slice B₁ j k) (B₁swap j k))) refl)) (comb₁ l (I j k) (E j k))

jordan-restricts : ∀ l → Restricts W (pencil I (J l))
jordan-restricts l = restricts-congˡ W≈pencil (restricts (M l ∷ (I ∷ (Π ∷ []))) (jordan-act l))

jordan-border : ∀ l → Approx (pencil I (J l)) 1 2
jordan-border l = restrict (jordan-restricts l) W-border

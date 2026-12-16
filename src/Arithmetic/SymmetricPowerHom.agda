{-# OPTIONS --safe --without-K #-}
-- Symmetric powers commute with ring homomorphisms: f (Symⁿ A)ᵢⱼ = (Symⁿ (f ∘ A))ᵢⱼ.
-- The entries are coefficients of products of powers of the linear forms ℓx, ℓy, so the claim follows from
-- `Polynomial.Map` (the coefficientwise image of polynomials is multiplicative).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Arithmetic.SymmetricPowerHom {c₁ ℓ₁ c₂ ℓ₂} (R : CommutativeRing c₁ ℓ₁) (S : CommutativeRing c₂ ℓ₂)
  (f : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing S) f) where

import Polynomial.ListRing R as PR
import Polynomial.ListRing S as PS
open import Polynomial.Map R S f hom
import Arithmetic.HomogeneousSubstitution R as HR
import Arithmetic.HomogeneousSubstitution S as HS
import Arithmetic.SymmetricPower R as YR
import Arithmetic.SymmetricPower S as YS
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_∸_ to _∸ₙ_)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.List.Base using (_∷_; [])
open IsRingHomomorphism hom using (⟦⟧-cong; 0#-homo; 1#-homo)

map-pw : ∀ F k → mapP (HR.pw F k) PS.≈ₚ HS.pw (mapP F) k
map-pw F zero = PS.cons-cong 1#-homo PS.≈-refl
map-pw F (suc k) = PS.≈-trans (map-* F (HR.pw F k)) (PS.*-cong {mapP F} {mapP F} {mapP (HR.pw F k)} {HS.pw (mapP F) k} PS.≈-refl (map-pw F k))

-- The matrix f ∘ M.
fM : ∀ {m n} → (Fin m → Fin n → CommutativeRing.Carrier R) → Fin m → Fin n → CommutativeRing.Carrier S
fM M i j = f (M i j)

map-ℓx : ∀ M → mapP (YR.ℓx M) PS.≈ₚ YS.ℓx (fM M)
map-ℓx M = PS.≈-refl

map-ℓy : ∀ M → mapP (YR.ℓy M) PS.≈ₚ YS.ℓy (fM M)
map-ℓy M = PS.≈-refl

map-column : ∀ n M j → mapP (YR.column n M j) PS.≈ₚ YS.column n (fM M) j
map-column n M j = PS.≈-trans (map-* (HR.pw (YR.ℓx M) (n ∸ₙ j)) (HR.pw (YR.ℓy M) j))
  (PS.*-cong (PS.≈-trans (map-pw (YR.ℓx M) (n ∸ₙ j)) (pw-cong′ (n ∸ₙ j) (map-ℓx M)))
             (PS.≈-trans (map-pw (YR.ℓy M) j) (pw-cong′ j (map-ℓy M))))
  where
  pw-cong′ : ∀ {F G} k → F PS.≈ₚ G → HS.pw F k PS.≈ₚ HS.pw G k
  pw-cong′ zero e = PS.≈-refl
  pw-cong′ (suc k) e = PS.*-cong e (pw-cong′ k e)

-- f (Symⁿ M)ᵢⱼ = (Symⁿ (f ∘ M))ᵢⱼ.
sym-hom : ∀ n M (i j : Fin (suc n)) → f (YR.sym n M i j) S.≈ YS.sym n (fM M) i j
sym-hom n M i j = S.sym (S.trans (PS.at (PS.≈-sym (map-column n M (toℕ j))) (toℕ i)) (map-coeff (YR.column n M (toℕ j)) (toℕ i)))

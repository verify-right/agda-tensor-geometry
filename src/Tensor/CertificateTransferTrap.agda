{-# OPTIONS --safe --without-K #-}
-- The trap: one power of a decomposition does not bound rates without the term count.
--
-- Take ⟨2⟩ = e₁⊗e₁⊗e₁ + e₂⊗e₂⊗e₂ and cut its legs as {1} | {2,3}.  Its flattening is the
-- 2 × 4 matrix T over 𝔽₂ with entries T(0,0) = T(1,3) = 1 and 0 elsewhere.  It is the sum
-- of two rank-one matrices S₁ = T(0,0) and S₂ = T(1,3), so
--
--   mass = F S₁ + F S₂ = 1 + 1 = 2,       maxᵢ F Sᵢ = 1.
--
-- (`Tensor.CertificateTransfer.transfer-list`) gives F(T^⊗m) ≤ 2^m, and this is an
-- equality (`power-rank`): the flattening rank of the m-th power is exactly 2^m.  The
-- tempting shortcut
--
--      F(T^⊗m) ≤ (maxᵢ F Sᵢ)^m = 1                       (pay once per type of factor)
--
-- is therefore false already for m = 1 (`shortcut-false`), and the bound with the sum
-- of the masses is tight (`transfer-tight`).  The reason: F values of the permuted
-- products S_{i₁} ⊗ … ⊗ S_{i_m} are equal (`perm`), but the tensors are distinct, and
-- subadditivity (`add`) charges every term of the expansion of T^⊗m separately.
-- A decomposition at a single power determines a rate bound only through its mass, with
-- the p^(1/n) overhead for p terms (arXiv:2411.15789v2, §2).
module Tensor.CertificateTransferTrap where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; *-monoʳ-≤; m^n>0; 1+n≰n)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Empty using (⊥)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Freyd.F2 as F2
open import Tensor.AdmissibleFunctional
open import Tensor.AdmissibleFlattening F2.isField F2.inverse F2.nontrivial 2 4
open AdmissibleFunctional flattening
open import Tensor.CertificateTransfer flattening

-- The flattening of ⟨2⟩ and its two rank-one summands.
one zero′ : F2.F
one = fs fz
zero′ = fz

T S₁ S₂ : Pow 1
T  fz        fz                   = one
T  (fs fz)   (fs (fs (fs fz)))    = one
T  _         _                    = zero′
S₁ fz        fz                   = one
S₁ _         _                    = zero′
S₂ (fs fz)   (fs (fs (fs fz)))    = one
S₂ _         _                    = zero′

private
  nz : one ≡ zero′ → ⊥
  nz ()

  decomposition : _≈_ {1} T (_⊞_ {1} (_•_ {1} one S₁) (_•_ {1} one S₂))
  decomposition fz fz = refl
  decomposition fz (fs fz) = refl
  decomposition fz (fs (fs fz)) = refl
  decomposition fz (fs (fs (fs fz))) = refl
  decomposition (fs fz) fz = refl
  decomposition (fs fz) (fs fz) = refl
  decomposition (fs fz) (fs (fs fz)) = refl
  decomposition (fs fz) (fs (fs (fs fz))) = refl

-- T^⊗m
Tᵐ : ∀ m → Pow (1 ⊛ m)
Tᵐ m = _⊗^_ {1} T m

terms₁ terms₂ : Term 1
terms₁ = term′ one nz S₁
terms₂ = term′ one nz S₂

rank-T : F {1} T ≡ 2
rank-T = refl

rank-S₁ : F {1} S₁ ≡ 1
rank-S₁ = refl

rank-S₂ : F {1} S₂ ≡ 1
rank-S₂ = refl

rank-unit : F {0} unit ≡ 1
rank-unit = refl

-- Mass of the decomposition.
mass-two : mass terms₁ (terms₂ ∷ []) ≡ 2
mass-two = refl

-- The m-th power has F-value exactly 2^m (equality in `mul`, since flattening rank is
-- multiplicative on Kronecker products).
power-rank : ∀ m → F {1 ⊛ m} (Tᵐ m) ≡ 2 ^ m
power-rank zero    = rank-unit
power-rank (suc m) =
  trans (rank-kron {1} {1 ⊛ m} T (Tᵐ m)) (cong (2 *_) (power-rank m))

-- The certified bound of `transfer-list`, for the decomposition T = S₁ + S₂ …
transfer-bound : ∀ m → F {1 ⊛ m} (Tᵐ m) ≤ mass terms₁ (terms₂ ∷ []) ^ m
transfer-bound = transfer-list terms₁ (terms₂ ∷ []) decomposition

-- … is attained: the sum of the masses cannot be replaced by the maximum.
transfer-tight : ∀ m → F {1 ⊛ m} (Tᵐ m) ≡ mass terms₁ (terms₂ ∷ []) ^ m
transfer-tight = power-rank

-- The shortcut F(T^⊗(m+1)) ≤ (max F Sᵢ)^(m+1) = 1 fails for every m.
shortcut-false : ∀ m → ¬ (F {1 ⊛ suc m} (Tᵐ (suc m)) ≤ 1)
shortcut-false m h = 1+n≰n {1} (≤-trans two≤ h)
  where
  two≤ : 2 ≤ F {1 ⊛ suc m} (Tᵐ (suc m))
  two≤ = ≤-trans (*-monoʳ-≤ 2 (m^n>0 2 m)) (≤-reflexive (sym (power-rank (suc m))))

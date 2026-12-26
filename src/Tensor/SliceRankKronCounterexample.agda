{-# OPTIONS --safe --without-K #-}
-- Slice rank is not submultiplicative for the Kronecker product.
--
-- Let T(x,y,z) = δ(y,z) on 1×2×2 and S(x,y,z) = δ(x,z) on 2×1×2. T is one x-slice and S is one y-slice, so both
-- have slice rank ≤ 1 (`slice-T`, `slice-S`). Their Kronecker product T ⊠ S, of shape 2×2×4, has slice rank ≥ 2
-- (`¬slice-kron`): restricting its legs along x ↦ x, y ↦ y, z ↦ (z,z) gives the diagonal tensor Δ₂, and
-- srk Δ₂ = 2 (`Tensor.SliceRankLower.diagonal-lower`). Hence srk(T⊠S) ≥ 2 > 1·1 ≥ srk T · srk S.
-- Reason: a product of an x-slice and a y-slice is not a slice after the legs are grouped.
-- Same-leg products of slices are slices, so the failure needs slices on different legs.
-- Assumptions as in `Tensor.SliceRankLower`: a commutative ring with decidable zero, inverses and 1 ≠ 0.
-- Python check of the supports: `examples/python/subrank_w_slice_product.py`.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; ¬_)
open import Data.Product.Base using (Σ; _,_; _×_)
module Tensor.SliceRankKronCounterexample {c ℓ} (CR : CommutativeRing c ℓ)
  (dec0 : ∀ x → Dec (CommutativeRing._≈_ CR x (CommutativeRing.0# CR)))
  (inv : ∀ x → ¬ (CommutativeRing._≈_ CR x (CommutativeRing.0# CR))
       → Σ (CommutativeRing.Carrier CR) λ y → CommutativeRing._≈_ CR (CommutativeRing._*_ CR x y) (CommutativeRing.1# CR))
  (nt : ¬ (CommutativeRing._≈_ CR (CommutativeRing.1# CR) (CommutativeRing.0# CR))) where

open import Data.Nat.Base using (ℕ; _*_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-antisym)
open import Data.Fin.Base using (Fin; remQuot; combine) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (_∷_; [])
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_)
open CommutativeRing CR renaming (Carrier to C; _*_ to _·_)
open import Tensor.SliceRank (CommutativeRing.semiring CR)
open import Tensor.SliceRankLower CR dec0 inv nt using (diagonal-lower)

-- Kronecker product of 3-tensors: legs are indexed by pairs, encoded in Fin (m·n).
kron : ∀ {a b c a′ b′ c′} → Tensor a b c → Tensor a′ b′ c′ → Tensor (a * a′) (b * b′) (c * c′)
kron {a′ = a′} {b′} {c′} T S X Y Z with remQuot a′ X | remQuot b′ Y | remQuot c′ Z
... | (x , x′) | (y , y′) | (z , z′) = T x y z · S x′ y′ z′

T : Tensor 1 2 2
T _ y z = δ y z

S : Tensor 2 1 2
S x _ z = δ x z

slice-T : SliceRank≤ T 1
slice-T = sx (λ _ → 1#) (λ y z → δ y z) ∷ [] , λ x y z → sym (trans (+-identityʳ _) (*-identityˡ _))

slice-S : SliceRank≤ S 1
slice-S = sy (λ _ → 1#) (λ x z → δ x z) ∷ [] , λ x y z → sym (trans (+-identityʳ _) (*-identityˡ _))

private
  zp : ∀ a b c d → (a ≈ 0# ⊎ b ≈ 0#) → (c ≈ 0# ⊎ d ≈ 0#) → (a · b) ≈ (c · d)
  zp a b c d p q = trans (z p) (sym (z q))
    where
    z : ∀ {a b} → (a ≈ 0# ⊎ b ≈ 0#) → (a · b) ≈ 0#
    z {a} {b} (inj₁ e) = trans (*-cong e refl) (zeroˡ b)
    z {a} {b} (inj₂ e) = trans (*-cong refl e) (zeroʳ a)

  γ : Fin 2 → Fin (2 * 2)
  γ z = combine z z

  -- the restriction of T ⊠ S is Δ₂
  restrict≈Δ : ∀ x y z → restrict {1 * 2} {2 * 1} {2 * 2} {2} {2} {2} (λ x → x) (λ y → y) γ (kron T S) x y z ≈ Δ 2 x y z
  restrict≈Δ fz fz fz = refl
  restrict≈Δ fz fz (fs fz) = zp _ _ _ _ (inj₁ refl) (inj₂ refl)
  restrict≈Δ fz (fs fz) fz = zp _ _ _ _ (inj₁ refl) (inj₁ refl)
  restrict≈Δ fz (fs fz) (fs fz) = zp _ _ _ _ (inj₂ refl) (inj₁ refl)
  restrict≈Δ (fs fz) fz fz = zp _ _ _ _ (inj₂ refl) (inj₁ refl)
  restrict≈Δ (fs fz) fz (fs fz) = zp _ _ _ _ (inj₁ refl) (inj₁ refl)
  restrict≈Δ (fs fz) (fs fz) fz = zp _ _ _ _ (inj₁ refl) (inj₂ refl)
  restrict≈Δ (fs fz) (fs fz) (fs fz) = refl

¬slice-kron : ¬ SliceRank≤ (kron T S) 1
¬slice-kron r with restrict-slice {mx = 2} {my = 2} {mz = 2} (λ x → x) (λ y → y) γ r
... | (ss , p) with diagonal-lower 1 2 (ss , λ x y z → trans (sym (restrict≈Δ x y z)) (p x y z))
... | s≤s ()

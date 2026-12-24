{-# OPTIONS --safe --without-K #-}
-- The seam price of a pair of sites is the length of their difference.
--
-- If δ (pair p q) is the width of the mask {p,q} (WidthMask.wMask), then the hull of
-- the two sites is the segment [pts p, pts q], so wMask-flat gives the length of
-- pts q − pts p. This is the field `price` of EuclideanPriceLaws.
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthPriceLaw {n : ℕ} (pts : Fin n → Point)
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.PathHull {n} using (pair)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.WidthMask pts using (wMask; wMask-flat)
open import Arithmetic.ClipWidthCut using () renaming (sites to msites)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Subset using (Subset; ⁅_⁆; Nonempty; _∪_; _∈_)
open import Data.Fin.Subset.Properties using (x∈⁅x⁆; x∈p∪q⁺; x∈p∪q⁻; x∈⁅y⁆⇒x≡y)
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; ∃)
open import Data.Sum.Base using (inj₁; inj₂; _⊎_)
open import Data.List.Membership.Propositional renaming (_∈_ to _∈ˡ_) using ()
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

open Calc QPlane using (conv-mono)

-- The width of a pair of sites is the length of the difference of their positions.
wMask-pair : ∀ p q {l} → LengthLaws.IsLen L (diff (pts q) (pts p)) l →
  wMask G L S D H ℓ isℓ (pair p q) ≡ l
wMask-pair p q le = wMask-flat G L S D H ℓ isℓ ne (pts p) (pts q)
  (conv-mono (λ { (j , j∈ , refl) → mem j j∈ }))
  (conv-mono (λ { (here refl) → p , x∈p∪q⁺ (inj₁ (x∈⁅x⁆ p)) , refl
               ; (there (here refl)) → q , x∈p∪q⁺ (inj₂ (x∈⁅x⁆ q)) , refl }))
  le
  where
  ne : Nonempty (pair p q)
  ne = p , x∈p∪q⁺ (inj₁ (x∈⁅x⁆ p))
  mem : ∀ j → j ∈ pair p q → pts j ∈ˡ (pts p ∷ pts q ∷ [])
  mem j j∈ = mem′ j (x∈p∪q⁻ ⁅ p ⁆ ⁅ q ⁆ j∈)
    where
    mem′ : ∀ j → (j ∈ ⁅ p ⁆) ⊎ (j ∈ ⁅ q ⁆) → pts j ∈ˡ (pts p ∷ pts q ∷ [])
    mem′ j (inj₁ e) = here (cong pts (x∈⁅y⁆⇒x≡y p e))
    mem′ j (inj₂ e) = there (here (cong pts (x∈⁅y⁆⇒x≡y q e)))

-- Field `price` of EuclideanPriceLaws for any seam price δ that agrees with wMask on pairs.
price-of : (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (δ : Subset n → OrderedAbelianGroup.Carrier G) →
  (∀ p q → δ (pair p q) ≡ wMask G L S D H ℓ isℓ (pair p q)) →
  ∀ p q → LengthLaws.IsLen L (diff (pts q) (pts p)) (δ (pair p q))
price-of total δ agree p q = go (total (diff (pts q) (pts p)))
  where
  go : (r : ∃ λ a → LengthLaws.IsLen L (diff (pts q) (pts p)) a) →
    LengthLaws.IsLen L (diff (pts q) (pts p)) (δ (pair p q))
  go (a , le) = subst (LengthLaws.IsLen L (diff (pts q) (pts p)))
    (sym (trans (agree p q) (wMask-pair p q le))) le

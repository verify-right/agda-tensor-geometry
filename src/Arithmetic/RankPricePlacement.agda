{-# OPTIONS --safe --without-K #-}
-- Placements of legs at sites as selections of legs.
--
-- A placement y : Fin (length ds) → Site puts each leg at a site.  The legs placed at the site s form the
-- selection `selS ds s y` (row legs of the flattening T_{G_s | rest}).  A placement family
-- pl : ∀ n → Fin n → Site is used at the length of each shape, so a map of tensors, a zip or an
-- adjoined leg relates the placements at different lengths only through `Data.Fin.cast`.  The lemmas
-- below show that the selections computed from `pl` are carried along `Maps` (`selM`) and
-- `Zip` (`selZ₂`, `selZ₃`) by `retarget`, `zsel₂`, `zsel₃`.
module Arithmetic.RankPricePlacement where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin; zero; suc; cast)
open import Data.Fin.Properties using (cast-is-id)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Shape)
open import Tensor.Legwise using (Zip; end; leg)
open import Arithmetic.TensorFlattening using (QS; Sel; retarget)
open import Arithmetic.TensorFlatteningKron using (zsel₂; zsel₃)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Tensor.Finite QS using (Maps; []; _∷_)

isS : Site → Site → Bool
isS a a = true
isS a′ a′ = true
isS b b = true
isS b′ b′ = true
isS O O = true
isS _ _ = false

selS : ∀ ds → Site → (Fin (length ds) → Site) → Sel ds
selS [] s y = tt
selS (d ∷ ds) s y = isS (y zero) s , selS ds s (λ k → y (suc k))

selS-cong : ∀ ds s {y y′ : Fin (length ds) → Site} → (∀ k → y k ≡ y′ k) → selS ds s y ≡ selS ds s y′
selS-cong [] s e = refl
selS-cong (d ∷ ds) s e = cong₂ _,_ (cong (λ t → isS t s) (e zero)) (selS-cong ds s (λ k → e (suc k)))

lenM : ∀ {es ds} → Maps es ds → length es ≡ length ds
lenM [] = refl
lenM (A ∷ As) = cong suc (lenM As)

selM : ∀ {es ds} (As : Maps es ds) s (y : Fin (length ds) → Site) (y₂ : Fin (length es) → Site) →
  (∀ k → y₂ k ≡ y (cast (lenM As) k)) → selS es s y₂ ≡ retarget As (selS ds s y)
selM [] s y y₂ h = refl
selM (A ∷ As) s y y₂ h = cong₂ _,_ (cong (λ t → isS t s) (h zero))
  (selM As s (λ k → y (suc k)) (λ k → y₂ (suc k)) (λ k → h (suc k)))

lenZ₂ : ∀ {op ds es fs} → Zip op ds es fs → length es ≡ length ds
lenZ₂ end = refl
lenZ₂ (leg z) = cong suc (lenZ₂ z)

lenZ₃ : ∀ {op ds es fs} → Zip op ds es fs → length fs ≡ length ds
lenZ₃ end = refl
lenZ₃ (leg z) = cong suc (lenZ₃ z)

selZ₂ : ∀ {op ds es fs} (z : Zip op ds es fs) s (y : Fin (length ds) → Site) (y₂ : Fin (length es) → Site) →
  (∀ k → y₂ k ≡ y (cast (lenZ₂ z) k)) → selS es s y₂ ≡ zsel₂ z (selS ds s y)
selZ₂ end s y y₂ h = refl
selZ₂ (leg z) s y y₂ h = cong₂ _,_ (cong (λ t → isS t s) (h zero))
  (selZ₂ z s (λ k → y (suc k)) (λ k → y₂ (suc k)) (λ k → h (suc k)))

selZ₃ : ∀ {op ds es fs} (z : Zip op ds es fs) s (y : Fin (length ds) → Site) (y₃ : Fin (length fs) → Site) →
  (∀ k → y₃ k ≡ y (cast (lenZ₃ z) k)) → selS fs s y₃ ≡ zsel₃ z (selS ds s y)
selZ₃ end s y y₃ h = refl
selZ₃ (leg z) s y y₃ h = cong₂ _,_ (cong (λ t → isS t s) (h zero))
  (selZ₃ z s (λ k → y (suc k)) (λ k → y₃ (suc k)) (λ k → h (suc k)))

-- A placement family at two equal lengths.
castPl : ∀ {n m} (e : n ≡ m) (pl : ∀ k → Fin k → Site) k → pl n k ≡ pl m (cast e k)
castPl refl pl k = cong (pl _) (sym (cast-is-id refl k))

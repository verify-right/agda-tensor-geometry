{-# OPTIONS --safe --without-K #-}

-- Termination of straightening over a setoid.
--
-- Same statement and proof as Arithmetic.StraighteningTermination, with the module laws
-- holding up to an equivalence ≈ instead of ≡.  This applies to function-space modules
-- (pointwise equality) without function extensionality.
-- References: James, LNM 682, Thm 8.4 and 8.1-8.3.

module Arithmetic.StraighteningSetoid where

open import Data.Integer.Base using (ℤ; _*_) renaming (+_ to pos)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Relation.Binary.Bundles using (Setoid)
open import Level using (Level; suc; _⊔_)

record ZModuleₛ (c ℓ : Level) : Set (suc (c ⊔ ℓ)) where
  field
    setoid : Setoid c ℓ
  open Setoid setoid public renaming (Carrier to V)
  field
    _⊕_  : V → V → V
    0v   : V
    _∙_  : ℤ → V → V
    ⊕-cong  : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x ⊕ y) ≈ (x′ ⊕ y′)
    ∙-cong  : ∀ c {x y} → x ≈ y → (c ∙ x) ≈ (c ∙ y)
    ⊕-assoc : ∀ x y z → ((x ⊕ y) ⊕ z) ≈ (x ⊕ (y ⊕ z))
    ⊕-idˡ   : ∀ x → (0v ⊕ x) ≈ x
    ⊕-idʳ   : ∀ x → (x ⊕ 0v) ≈ x
    ∙-dist  : ∀ c x y → (c ∙ (x ⊕ y)) ≈ ((c ∙ x) ⊕ (c ∙ y))
    ∙-zero  : ∀ c → (c ∙ 0v) ≈ 0v
    ∙-mul   : ∀ c d x → ((c * d) ∙ x) ≈ (c ∙ (d ∙ x))
    ∙-one   : ∀ x → ((pos 1) ∙ x) ≈ x

module _ {c ℓ} (M : ZModuleₛ c ℓ) {T : Set} (e : T → ZModuleₛ.V M) where
  open ZModuleₛ M

  Comb : Set
  Comb = List (ℤ × T)

  ⟦_⟧ : Comb → V
  ⟦ [] ⟧ = 0v
  ⟦ (c , t) ∷ l ⟧ = (c ∙ e t) ⊕ ⟦ l ⟧

  scale : ℤ → Comb → Comb
  scale c = map (λ p → c * proj₁ p , proj₂ p)

  ⟦++⟧ : ∀ l m → ⟦ l ++ m ⟧ ≈ (⟦ l ⟧ ⊕ ⟦ m ⟧)
  ⟦++⟧ [] m = sym (⊕-idˡ _)
  ⟦++⟧ ((c , t) ∷ l) m =
    trans (⊕-cong refl (⟦++⟧ l m)) (sym (⊕-assoc _ _ _))

  ⟦scale⟧ : ∀ c l → ⟦ scale c l ⟧ ≈ (c ∙ ⟦ l ⟧)
  ⟦scale⟧ c [] = sym (∙-zero c)
  ⟦scale⟧ c ((d , t) ∷ l) =
    trans (⊕-cong (∙-mul c d (e t)) (⟦scale⟧ c l)) (sym (∙-dist c _ _))

  module _ (Std : T → Set) (_≺_ : T → T → Set) where

    Straight : T → Set _
    Straight t = ∃ λ l → All (λ p → Std (proj₂ p)) l × e t ≈ ⟦ l ⟧

    Step : T → Set _
    Step t = ∃ λ s → All (λ p → proj₂ p ≺ t) s × e t ≈ ⟦ s ⟧

    private
      single : ∀ {t} → Std t → Straight t
      single {t} st =
        (pos 1 , t) ∷ [] , (st ∷ []) ,
        sym (trans (⊕-cong (∙-one (e t)) refl) (⊕-idʳ _))

      AllAppend : ∀ c (a b : Comb) → All (λ p → Std (proj₂ p)) a → All (λ p → Std (proj₂ p)) b →
                  All (λ p → Std (proj₂ p)) (scale c a ++ b)
      AllAppend c [] b _ ok = ok
      AllAppend c (_ ∷ a) b (x ∷ oka) ok = x ∷ AllAppend c a b oka ok

    straighten-comb : (s : Comb) → All (λ p → Straight (proj₂ p)) s →
      ∃ λ l → All (λ p → Std (proj₂ p)) l × ⟦ s ⟧ ≈ ⟦ l ⟧
    straighten-comb [] [] = [] , [] , refl
    straighten-comb ((c , u) ∷ s) ((lu , oku , equ) ∷ ih) with straighten-comb s ih
    ... | ls , oks , eqs =
      scale c lu ++ ls , AllAppend c lu ls oku oks ,
      trans (⊕-cong (∙-cong c equ) eqs)
            (sym (trans (⟦++⟧ (scale c lu) ls) (⊕-cong (⟦scale⟧ c lu) refl)))

    straighten : WellFounded _≺_ → (∀ t → Std t ⊎ Step t) → ∀ t → Straight t
    straighten wf step t₀ = go t₀ (wf t₀)
      where
        mutual
          go : ∀ t → Acc _≺_ t → Straight t
          go t (acc rs) with step t
          ... | inj₁ st = single st
          ... | inj₂ (s , small , eq) with straighten-comb s (liftAll s small rs)
          ...   | l , ok , eql = l , ok , trans eq eql

          liftAll : ∀ {t} (s : Comb) → All (λ p → proj₂ p ≺ t) s →
                    (∀ {y} → y ≺ t → Acc _≺_ y) → All (λ p → Straight (proj₂ p)) s
          liftAll [] [] _ = []
          liftAll (p ∷ s) (x ∷ xs) r = go (proj₂ p) (r x) ∷ liftAll s xs r

{-# OPTIONS --safe --without-K #-}
-- The ring of additive endomorphisms of an abelian group: pointwise sum and negation, composition as product,
-- pointwise equality (`End`). Used with `Algebra.NoncommutativeSolver` for operator identities.
open import Algebra.Bundles using (AbelianGroup; Ring)
module Algebra.EndomorphismRing {a ℓ} (M : AbelianGroup a ℓ) where

open import Level using (_⊔_)
open import Data.Product.Base using (_,_)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; hom-ε)
open import Algebra.Properties.AbelianGroup M using (⁻¹-∙-comm)

private module M = AbelianGroup M

_≈E_ : AddMap M M → AddMap M M → Set (a ⊔ ℓ)
f ≈E g = ∀ x → f ⟨$⟩ x M.≈ g ⟨$⟩ x

_+E_ _*E_ : AddMap M M → AddMap M M → AddMap M M
f +E g = record { _⟨$⟩_ = λ x → (f ⟨$⟩ x) M.∙ (g ⟨$⟩ x) ; cong = λ e → M.∙-cong (AddMap.cong f e) (AddMap.cong g e)
                ; hom = λ x y → M.trans (M.∙-cong (AddMap.hom f x y) (AddMap.hom g x y)) (swap _ _ _ _) }
  where
  swap : ∀ p q r s → (p M.∙ q) M.∙ (r M.∙ s) M.≈ (p M.∙ r) M.∙ (q M.∙ s)
  swap p q r s = M.trans (M.assoc p q (r M.∙ s)) (M.trans (M.∙-congˡ (M.trans (M.sym (M.assoc q r s))
    (M.trans (M.∙-congʳ (M.comm q r)) (M.assoc r q s)))) (M.sym (M.assoc p r (q M.∙ s))))
f *E g = record { _⟨$⟩_ = λ x → f ⟨$⟩ (g ⟨$⟩ x) ; cong = λ e → AddMap.cong f (AddMap.cong g e)
                ; hom = λ x y → M.trans (AddMap.cong f (AddMap.hom g x y)) (AddMap.hom f _ _) }

-E_ : AddMap M M → AddMap M M
-E f = record { _⟨$⟩_ = λ x → (f ⟨$⟩ x) M.⁻¹ ; cong = λ e → M.⁻¹-cong (AddMap.cong f e)
              ; hom = λ x y → M.trans (M.⁻¹-cong (AddMap.hom f x y)) (M.sym (M.trans (⁻¹-∙-comm _ _) refl′)) }
  where refl′ = M.refl

0E 1E : AddMap M M
0E = record { _⟨$⟩_ = λ _ → M.ε ; cong = λ _ → M.refl ; hom = λ _ _ → M.sym (M.identityˡ M.ε) }
1E = record { _⟨$⟩_ = λ x → x ; cong = λ e → e ; hom = λ _ _ → M.refl }

End : Ring (a ⊔ ℓ) (a ⊔ ℓ)
End = record
  { Carrier = AddMap M M ; _≈_ = _≈E_ ; _+_ = _+E_ ; _*_ = _*E_ ; -_ = -E_ ; 0# = 0E ; 1# = 1E
  ; isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = λ _ → M.refl ; sym = λ e x → M.sym (e x) ; trans = λ e f x → M.trans (e x) (f x) }
              ; ∙-cong = λ e f x → M.∙-cong (e x) (f x) }
            ; assoc = λ f g h x → M.assoc _ _ _ }
          ; identity = (λ f x → M.identityˡ _) , (λ f x → M.identityʳ _) }
        ; inverse = (λ f x → M.inverseˡ _) , (λ f x → M.inverseʳ _)
        ; ⁻¹-cong = λ e x → M.⁻¹-cong (e x) }
      ; comm = λ f g x → M.comm _ _ }
    ; *-cong = λ {f} {f′} {g} {g′} e e′ x → M.trans (AddMap.cong f (e′ x)) (e (g′ ⟨$⟩ x))
    ; *-assoc = λ f g h x → M.refl
    ; *-identity = (λ f x → M.refl) , (λ f x → M.refl)
    ; distrib = (λ f g h x → AddMap.hom f _ _) , (λ f g h x → M.refl) } }

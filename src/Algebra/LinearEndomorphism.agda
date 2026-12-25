{-# OPTIONS --safe --without-K #-}
-- The ring of R-linear endomorphisms of the functions X → R, as a K-algebra.
--
-- For a commutative ring R and a set X, an endomorphism of `X → R` is
-- linear when it respects pointwise equality, pointwise sums and scalar
-- multiples. These form a ring `End` under pointwise sum and composition,
-- and `scalar : R → End` is a ring homomorphism into its centre
-- (`centralEmbedding`), so End is an R-algebra in the sense of
-- `Algebra.Wick.CentralEmbedding`. Equality is extensional: S ≈ T when
-- S f x ≈ T f x for all f and x.
--
-- For a finite X this is the matrix ring Mat_X(R) acting on column vectors;
-- the encoding by functions lets operators be given by their action on
-- coefficient functions (as in `Arithmetic.FermionOperators`), and avoids
-- finite sums.
open import Algebra.Bundles using (CommutativeRing; Ring)
module Algebra.LinearEndomorphism {c ℓ} (R : CommutativeRing c ℓ) (X : Set) where

open import Algebra.Structures using (IsRing; IsAbelianGroup)
open import Algebra.Properties.Ring (CommutativeRing.ring R) using (-‿distribʳ-*)
open import Algebra.Properties.AbelianGroup (CommutativeRing.+-abelianGroup R) using (⁻¹-∙-comm)
open import Algebra.Wick using (CentralEmbedding)
open import Level using (_⊔_)
open import Data.Product.Base using (_,_)
open CommutativeRing R renaming (Carrier to K; _≈_ to _≈ᴷ_)

Fun : Set c
Fun = X → K

record Lin : Set (c ⊔ ℓ) where
  field
    ap      : Fun → Fun
    ap-cong : ∀ {f g} → (∀ y → f y ≈ᴷ g y) → ∀ x → ap f x ≈ᴷ ap g x
    ap-+    : ∀ f g x → ap (λ y → f y + g y) x ≈ᴷ ap f x + ap g x
    ap-•    : ∀ s f x → ap (λ y → s * f y) x ≈ᴷ s * ap f x

open Lin public

infix 4 _≈ᴸ_
_≈ᴸ_ : Lin → Lin → Set (c ⊔ ℓ)
S ≈ᴸ T = ∀ f x → ap S f x ≈ᴷ ap T f x

private variable S T U : Lin

ap-0 : ∀ T x → ap T (λ _ → 0#) x ≈ᴷ 0#
ap-0 T x = trans (ap-cong T (λ y → sym (zeroˡ 0#)) x)
                 (trans (ap-• T 0# (λ _ → 0#) x) (zeroˡ _))

------------------------------------------------------------------------
-- Operations

0ᴸ : Lin
0ᴸ = record { ap = λ _ _ → 0# ; ap-cong = λ _ _ → refl
            ; ap-+ = λ _ _ _ → sym (+-identityˡ 0#) ; ap-• = λ s _ _ → sym (zeroʳ s) }

1ᴸ : Lin
1ᴸ = record { ap = λ f → f ; ap-cong = λ h → h ; ap-+ = λ _ _ _ → refl ; ap-• = λ _ _ _ → refl }

_+ᴸ_ : Lin → Lin → Lin
S +ᴸ T = record
  { ap = λ f x → ap S f x + ap T f x
  ; ap-cong = λ h x → +-cong (ap-cong S h x) (ap-cong T h x)
  ; ap-+ = λ f g x → trans (+-cong (ap-+ S f g x) (ap-+ T f g x))
      (trans (+-assoc _ _ _) (trans (+-congˡ (sym (+-assoc _ _ _)))
        (trans (+-congˡ (+-congʳ (+-comm _ _))) (trans (+-congˡ (+-assoc _ _ _)) (sym (+-assoc _ _ _))))))
  ; ap-• = λ s f x → trans (+-cong (ap-• S s f x) (ap-• T s f x)) (sym (distribˡ s _ _))
  }

-ᴸ_ : Lin → Lin
-ᴸ T = record
  { ap = λ f x → - ap T f x
  ; ap-cong = λ h x → -‿cong (ap-cong T h x)
  ; ap-+ = λ f g x → trans (-‿cong (ap-+ T f g x)) (sym (⁻¹-∙-comm _ _))
  ; ap-• = λ s f x → trans (-‿cong (ap-• T s f x)) (-‿distribʳ-* s _)
  }

_*ᴸ_ : Lin → Lin → Lin
S *ᴸ T = record
  { ap = λ f → ap S (ap T f)
  ; ap-cong = λ h → ap-cong S (ap-cong T h)
  ; ap-+ = λ f g x → trans (ap-cong S (ap-+ T f g) x) (ap-+ S _ _ x)
  ; ap-• = λ s f x → trans (ap-cong S (ap-• T s f) x) (ap-• S s _ x)
  }

-- Multiplication by a scalar.
scalar : K → Lin
scalar s = record
  { ap = λ f x → s * f x
  ; ap-cong = λ h x → *-congˡ (h x)
  ; ap-+ = λ f g x → distribˡ s _ _
  ; ap-• = λ t f x → trans (sym (*-assoc s t _)) (trans (*-congʳ (*-comm s t)) (*-assoc t s _))
  }

------------------------------------------------------------------------
-- Ring structure

+ᴸ-isAbelianGroup : IsAbelianGroup _≈ᴸ_ _+ᴸ_ 0ᴸ -ᴸ_
+ᴸ-isAbelianGroup = record
  { isGroup = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record
            { refl = λ _ _ → refl ; sym = λ e f x → sym (e f x) ; trans = λ e e' f x → trans (e f x) (e' f x) }
          ; ∙-cong = λ e e' f x → +-cong (e f x) (e' f x) }
        ; assoc = λ S T U f x → +-assoc _ _ _ }
      ; identity = (λ S f x → +-identityˡ _) , (λ S f x → +-identityʳ _) }
    ; inverse = (λ S f x → -‿inverseˡ _) , (λ S f x → -‿inverseʳ _)
    ; ⁻¹-cong = λ e f x → -‿cong (e f x) }
  ; comm = λ S T f x → +-comm _ _ }

isRingᴸ : IsRing _≈ᴸ_ _+ᴸ_ _*ᴸ_ -ᴸ_ 0ᴸ 1ᴸ
isRingᴸ = record
  { +-isAbelianGroup = +ᴸ-isAbelianGroup
  ; *-cong = λ {S} {S'} {T} {T'} e e' f x → trans (ap-cong S (e' f) x) (e (ap T' f) x)
  ; *-assoc = λ S T U f x → refl
  ; *-identity = (λ S f x → refl) , (λ S f x → refl)
  ; distrib = (λ S T U f x → ap-+' S T U f x) , (λ S T U f x → refl)
  }
  where
    ap-+' : ∀ S T U f x → ap (S *ᴸ (T +ᴸ U)) f x ≈ᴷ ap ((S *ᴸ T) +ᴸ (S *ᴸ U)) f x
    ap-+' S T U f x = ap-+ S (ap T f) (ap U f) x

End : Ring (c ⊔ ℓ) (c ⊔ ℓ)
End = record
  { Carrier = Lin ; _≈_ = _≈ᴸ_ ; _+_ = _+ᴸ_ ; _*_ = _*ᴸ_ ; -_ = -ᴸ_ ; 0# = 0ᴸ ; 1# = 1ᴸ
  ; isRing = isRingᴸ }

-- R acts by scalars, centrally.
centralEmbedding : CentralEmbedding R End
centralEmbedding = record
  { ι = scalar
  ; ι-cong = λ e f x → *-cong e refl
  ; ι-+ = λ s t f x → distribʳ _ s t
  ; ι-* = λ s t f x → *-assoc s t _
  ; ι-0 = λ f x → zeroˡ _
  ; ι-1 = λ f x → *-identityˡ _
  ; central = λ s T f x → sym (ap-• T s f x)
  }

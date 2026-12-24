{-# OPTIONS --safe --without-K #-}
-- Points of the rational plane under `ConvexSplit.add` form an abelian group, up to ≡.
--
-- The structure is the direct product of two copies of (ℚ, +), `Algebra.Construct.DirectProduct` of the standard
-- library. Its equality is componentwise; `≡×≡⇒≡` turns it into ≡.
module Arithmetic.PointGroup where

open import Algebra.Bundles using (AbelianGroup; CommutativeMonoid)
import Algebra.Construct.DirectProduct as Product
open import Arithmetic.ConvexSplit using (Point; add)
open import Data.Product.Base using (_,_)
open import Data.Product.Relation.Binary.Pointwise.NonDependent using (≡×≡⇒≡)
open import Data.Rational.Base using (ℚ; 0ℚ; -_)
import Data.Rational.Properties as Q
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; cong₂; cong; isEquivalence)

private module P = AbelianGroup (Product.abelianGroup Q.+-0-abelianGroup Q.+-0-abelianGroup)

opposite : Point → Point
opposite (x , y) = - x , - y

add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
add-assoc u v w = ≡×≡⇒≡ (P.assoc u v w)

add-comm : ∀ u v → add u v ≡ add v u
add-comm u v = ≡×≡⇒≡ (P.comm u v)

add-identityˡ : ∀ v → add (0ℚ , 0ℚ) v ≡ v
add-identityˡ v = ≡×≡⇒≡ (P.identityˡ v)

add-identityʳ : ∀ v → add v (0ℚ , 0ℚ) ≡ v
add-identityʳ v = ≡×≡⇒≡ (P.identityʳ v)

add-abelianGroup : AbelianGroup 0ℓ 0ℓ
add-abelianGroup = record { Carrier = Point ; _≈_ = _≡_ ; _∙_ = add ; ε = 0ℚ , 0ℚ ; _⁻¹ = opposite ; isAbelianGroup = record
  { isGroup = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ add }
        ; assoc = add-assoc }
      ; identity = add-identityˡ , add-identityʳ }
    ; inverse = (λ v → ≡×≡⇒≡ (P.inverseˡ v)) , (λ v → ≡×≡⇒≡ (P.inverseʳ v))
    ; ⁻¹-cong = cong opposite }
  ; comm = add-comm } }

add-commutativeMonoid : CommutativeMonoid 0ℓ 0ℓ
add-commutativeMonoid = AbelianGroup.commutativeMonoid add-abelianGroup

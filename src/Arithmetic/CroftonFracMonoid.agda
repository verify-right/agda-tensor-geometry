{-# OPTIONS --safe --without-K #-}
-- The fractions over K under ⊞ form a commutative monoid (Arithmetic.CroftonSum),
-- up to the cross-multiplication equality ≈. Hence Algebra.Solver.CommutativeMonoid
-- decides every identity between ⊞-expressions in finitely many fractions.
module Arithmetic.CroftonFracMonoid where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Structures using (IsCommutativeMonoid)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.Product.Base using (_,_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (refl)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (0#)

  fracCM : CommutativeMonoid 0ℓ 0ℓ
  fracCM = record
    { Carrier = CP.Frac K E
    ; _≈_ = CP._≈_ K E
    ; _∙_ = CP._⊞_ K E
    ; ε = CP.fr K E 0#
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record
              { refl = λ {x} → CP.≈-refl K E {x}
              ; sym = λ {x} {y} → CP.≈-sym K E {x} {y}
              ; trans = λ {x} {y} {z} → CP.≈-trans K E {x} {y} {z} }
            ; ∙-cong = λ {x} {x′} {y} {y′} → CS.⊞F-cong K E {x} {x′} {y} {y′} }
          ; assoc = CS.⊞F-assoc K E }
        ; identity = (λ x → CP.≈-trans K E {(CP._⊞_ K E) (CP.fr K E 0#) x} {(CP._⊞_ K E) x (CP.fr K E 0#)} {x} (CS.⊞F-comm K E (CP.fr K E 0#) x) (CS.⊞F-zeroʳ K E x)) , CS.⊞F-zeroʳ K E }
      ; comm = CS.⊞F-comm K E }
    }

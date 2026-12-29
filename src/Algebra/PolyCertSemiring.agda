{-# OPTIONS --safe --without-K #-}
-- The semiring of natural polynomials in n variables over a commutative semiring R, with equality
-- "equal evaluations at every point of Rⁿ" (so no quotient by coefficient tables is needed), and the
-- bound of an evaluation by the polynomial evaluated at M, when every variable is below M.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (bounds z, v by substituting M for each variable).
module Algebra.PolyCertSemiring where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Structures using (IsCommutativeSemiring; IsSemiring; IsSemiringWithoutAnnihilatingZero; IsCommutativeMonoid; IsMonoid; IsSemigroup; IsMagma)
open import Algebra.StrassenPreorder using (natCast; pow; IsStrassenPreorder)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Algebra.PolyCertSyntax
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Level using (Level; _⊔_; 0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) (n : ℕ) where
  private module R = CommutativeSemiring R
  open R using (Carrier; 0#; 1#; _+_; _*_) renaming (_≈_ to _≈ᴿ_)

  infix 4 _≈ₚ_
  _≈ₚ_ : Rel (Poly n) (c ⊔ ℓ)
  p ≈ₚ q = ∀ ρ → ev R p ρ ≈ᴿ ev R q ρ

  private
    open import Relation.Binary.Reasoning.Setoid R.setoid
    ev1 : ∀ (ρ : Vec Carrier n) → ev R (constₚ {n} 1) ρ ≈ᴿ 1#
    ev1 ρ = R.trans (ev-const R 1 ρ) (R.+-identityʳ 1#)

  polySemiring : CommutativeSemiring 0ℓ (c ⊔ ℓ)
  polySemiring = record
    { Carrier = Poly n ; _≈_ = _≈ₚ_ ; _+_ = _++_ ; _*_ = mulₚ ; 0# = [] ; 1# = constₚ 1
    ; isCommutativeSemiring = record
      { isSemiring = record
        { isSemiringWithoutAnnihilatingZero = record
          { +-isCommutativeMonoid = record
            { isMonoid = record
              { isSemigroup = record
                { isMagma = record
                  { isEquivalence = record { refl = λ _ → R.refl ; sym = λ h ρ → R.sym (h ρ) ; trans = λ h k ρ → R.trans (h ρ) (k ρ) }
                  ; ∙-cong = λ {p} {q} {u} {v} h k ρ → R.trans (ev-++ R p u ρ) (R.trans (R.+-cong (h ρ) (k ρ)) (R.sym (ev-++ R q v ρ))) }
                ; assoc = λ p q r ρ → R.trans (ev-++ R (p ++ q) r ρ) (R.trans (R.+-cong (ev-++ R p q ρ) R.refl)
                    (R.trans (R.+-assoc _ _ _) (R.trans (R.+-cong R.refl (R.sym (ev-++ R q r ρ))) (R.sym (ev-++ R p (q ++ r) ρ))))) }
              ; identity = (λ p ρ → R.refl) , (λ p ρ → R.trans (ev-++ R p [] ρ) (R.+-identityʳ _)) }
            ; comm = λ p q ρ → R.trans (ev-++ R p q ρ) (R.trans (R.+-comm _ _) (R.sym (ev-++ R q p ρ))) }
          ; *-cong = λ {p} {q} {u} {v} h k ρ → R.trans (ev-mul R p u ρ) (R.trans (R.*-cong (h ρ) (k ρ)) (R.sym (ev-mul R q v ρ)))
          ; *-assoc = λ p q r ρ → R.trans (ev-mul R (mulₚ p q) r ρ) (R.trans (R.*-cong (ev-mul R p q ρ) R.refl)
              (R.trans (R.*-assoc _ _ _) (R.trans (R.*-cong R.refl (R.sym (ev-mul R q r ρ))) (R.sym (ev-mul R p (mulₚ q r) ρ)))))
          ; *-identity = (λ p ρ → R.trans (ev-mul R (constₚ 1) p ρ) (R.trans (R.*-cong (ev1 ρ) R.refl) (R.*-identityˡ _)))
                       , (λ p ρ → R.trans (ev-mul R p (constₚ 1) ρ) (R.trans (R.*-cong R.refl (ev1 ρ)) (R.*-identityʳ _)))
          ; distrib = (λ p q r ρ → R.trans (ev-mul R p (q ++ r) ρ) (R.trans (R.*-cong R.refl (ev-++ R q r ρ))
                         (R.trans (R.distribˡ _ _ _) (R.trans (R.+-cong (R.sym (ev-mul R p q ρ)) (R.sym (ev-mul R p r ρ))) (R.sym (ev-++ R (mulₚ p q) (mulₚ p r) ρ))))))
                    , (λ p q r ρ → R.trans (ev-mul R (q ++ r) p ρ) (R.trans (R.*-cong (ev-++ R q r ρ) R.refl)
                         (R.trans (R.distribʳ _ _ _) (R.trans (R.+-cong (R.sym (ev-mul R q p ρ)) (R.sym (ev-mul R r p ρ))) (R.sym (ev-++ R (mulₚ q p) (mulₚ r p) ρ))))))
          }
        ; zero = (λ p ρ → R.trans (ev-mul R [] p ρ) (R.zeroˡ _)) , (λ p ρ → R.trans (ev-mul R p [] ρ) (R.zeroʳ _)) }
      ; *-comm = λ p q ρ → R.trans (ev-mul R p q ρ) (R.trans (R.*-comm _ _) (R.sym (ev-mul R q p ρ))) } }

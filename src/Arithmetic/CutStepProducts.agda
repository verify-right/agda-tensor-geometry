{-# OPTIONS --safe --without-K #-}
-- The family of exponents `Qfam` for the induction step on ds ++ (ls ++ [b]) with cut N = ds | ls ++ [b], assembled from
--   Q₂   for the pairs (i, j) with j in ls, on the legs of the contraction S₂ of the last leg (cut Nk), and
--   Q₁   for the pairs (i, b), on the legs ds ++ [b] of a slice at the middle legs (cut Kp).
-- `Qfam i j` is Q₂ for surviving legs and, for the last leg, Q₁ at the leg of i.  The product of the crossing factors splits:
--   `product-split`   ∏ᵢ ∏ⱼ cross N Qfam i j  ≡  (∏ᵢ′ ∏ⱼ′ cross Nk Q₂ i′ j′) · (∏ᵢ′ ∏ⱼ′ cross Kp Q₁ i′ j′).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutStepProducts {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_*_)
open import Data.Nat.Properties using (*-identityʳ)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Tensor.MaskShape
open import Tensor.PartitionMask using (Mask)
open import Arithmetic.FinProductPower using (∏; ∏-*)
open import Arithmetic.PositionProducts
open import Arithmetic.PositionSplit
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm; K; Uk; Nk; maskAt-pm)
open import Arithmetic.SliceBridge isField inverse nontrivial using (lsMask; Kp)
open import Arithmetic.CutStepMasks isField inverse nontrivial
open import Arithmetic.CutExtraction isField inverse nontrivial using (cross)
open import Arithmetic.CutExtractionRot isField inverse nontrivial using (∏-cong′)

cross-cong : ∀ {fs gs} {N : Mask fs} {M : Mask gs} {Q : Fin (length fs) → Fin (length fs) → ℕ} {Q′ : Fin (length gs) → Fin (length gs) → ℕ}
  {i j : Fin (length fs)} {i′ j′ : Fin (length gs)} →
  maskAt fs N i ≡ maskAt gs M i′ → maskAt fs N j ≡ maskAt gs M j′ → Q i j ≡ Q′ i′ j′ → cross N Q i j ≡ cross M Q′ i′ j′
cross-cong {N = N} {M} {Q} {Q′} {i} {j} {i′} {j′} ei ej eq =
  trans (cong₂ (λ x y → if x ∧ not y then Q i j else 1) ei ej) (cong (λ v → if maskAt _ M i′ ∧ not (maskAt _ M j′) then v else 1) eq)

cross-false : ∀ {fs} (N : Mask fs) Q (i j : Fin (length fs)) → maskAt fs N i ≡ false → cross N Q i j ≡ 1
cross-false N Q i j e = cong (λ x → if x ∧ not (maskAt _ N j) then Q i j else 1) e

cross-true : ∀ {fs} (N : Mask fs) Q (i j : Fin (length fs)) → maskAt fs N j ≡ true → cross N Q i j ≡ 1
cross-true N Q i j e = trans (cong (λ y → if maskAt _ N i ∧ not y then Q i j else 1) e) (and-false (maskAt _ N i))
  where
  and-false : ∀ x → (if x ∧ false then Q i j else 1) ≡ 1
  and-false true  = refl
  and-false false = refl

∏-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → ∏ f ≡ ∏ g
∏-cong {ℕ.zero}  h = refl
∏-cong {ℕ.suc n} h = cong₂ _*_ (h zero) (∏-cong (λ i → h (suc i)))

module _ (ds ls : List ℕ) (b : ℕ) where
  private
    F = ds ++ (ls ++ (b ∷ []))
    N = pm ds (ls ++ (b ∷ []))

  module _ (Q₂ : Fin (length (Unsel F (Uk ds ls b))) → Fin (length (Unsel F (Uk ds ls b))) → ℕ)
           (Q₁ : Fin (length (Unsel F (lsMask ds ls b))) → Fin (length (Unsel F (lsMask ds ls b))) → ℕ) where

    A : Fin (length F) → ℕ
    A = ext (lsMask ds ls b) (λ _ → 1) (λ i′ → Q₁ i′ (Bp ds ls b))

    Qfam : Fin (length F) → Fin (length F) → ℕ
    Qfam i j = ext (Uk ds ls b) (λ _ → A i) (λ j′ → ext (Uk ds ls b) (λ _ → 1) (λ i′ → Q₂ i′ j′) i) j

    Qfam-lift : ∀ i′ j′ → Qfam (liftPos (Uk ds ls b) i′) (liftPos (Uk ds ls b) j′) ≡ Q₂ i′ j′
    Qfam-lift i′ j′ = trans (ext-lift (Uk ds ls b) _ _ j′) (ext-lift (Uk ds ls b) (λ _ → 1) (λ i″ → Q₂ i″ j′) i′)

    Qfam-K : ∀ i → Qfam i (K ds ls b) ≡ A i
    Qfam-K i = ext-marked (Uk ds ls b) _ _ (K ds ls b) (maskAt-Uk-K ds ls b)

    A-lift : ∀ i′ → A (liftPos (lsMask ds ls b) i′) ≡ Q₁ i′ (Bp ds ls b)
    A-lift i′ = ext-lift (lsMask ds ls b) _ _ i′

    cross-lsK : ∀ i′ → cross N Qfam (liftPos (lsMask ds ls b) i′) (K ds ls b) ≡ cross (Kp ds ls b) Q₁ i′ (Bp ds ls b)
    cross-lsK i′ = cross-cong {N = N} {M = Kp ds ls b} {Q = Qfam} {Q′ = Q₁} (sym (maskAt-kept N (lsMask ds ls b) i′))
      (trans (maskAt-pm ds ls b) (sym (maskAt-Bp ds ls b))) (trans (Qfam-K _) (A-lift i′))

    private
      contra : ∀ x y → (x ≡ true → y ≡ false) → y ≡ true → x ≡ false
      contra true  y f m with trans (sym m) (f refl)
      ... | ()
      contra false y f m = refl

      aux : ∀ (i′ j : Fin (length (Unsel F (lsMask ds ls b)))) (x : Bool) → maskAt _ (Kp ds ls b) j ≡ x →
        Bp ds ls b ≡ j ⊎ cross (Kp ds ls b) Q₁ i′ j ≡ 1
      aux i′ j true  e = inj₂ (cross-true (Kp ds ls b) Q₁ i′ j e)
      aux i′ j false e = inj₁ (unique-Bp ds ls b j e)

    col-K : ∏ (λ i → cross N Qfam i (K ds ls b)) ≡ ∏ (λ i′ → ∏ (λ j′ → cross (Kp ds ls b) Q₁ i′ j′))
    col-K = trans (∏-split (lsMask ds ls b) (λ i → cross N Qfam i (K ds ls b)))
      (trans (cong₂ _*_ (∏-cong cross-lsK) marked1) (trans (*-identityʳ _) (sym rows)))
      where
      marked1 : ∏-marked (lsMask ds ls b) (λ i → cross N Qfam i (K ds ls b)) ≡ 1
      marked1 = ∏-marked-one (lsMask ds ls b) (λ i → cross N Qfam i (K ds ls b)) (λ i mi → cross-false N Qfam i (K ds ls b)
        (contra (maskAt F N i) (maskAt F (lsMask ds ls b) i) (N-Ls ds ls b i) mi))
      rows : ∏ (λ i′ → ∏ (λ j′ → cross (Kp ds ls b) Q₁ i′ j′)) ≡ ∏ (λ i′ → cross (Kp ds ls b) Q₁ i′ (Bp ds ls b))
      rows = ∏-cong (λ i′ → ∏-single (Bp ds ls b) (cross (Kp ds ls b) Q₁ i′) (λ j → aux i′ j _ refl))

    product-split :
      ∏ (λ i → ∏ (λ j → cross N Qfam i j))
      ≡ (∏ (λ i′ → ∏ (λ j′ → cross (Nk ds ls b) Q₂ i′ j′))) * (∏ (λ i′ → ∏ (λ j′ → cross (Kp ds ls b) Q₁ i′ j′)))
    product-split = trans (∏-cong row) (trans (∏-* X (λ i → cross N Qfam i (K ds ls b))) (cong₂ _*_ ∏X col-K))
      where
      X : Fin (length F) → ℕ
      X i = ∏ (λ j′ → cross N Qfam i (liftPos (Uk ds ls b) j′))
      row : ∀ i → ∏ (λ j → cross N Qfam i j) ≡ X i * cross N Qfam i (K ds ls b)
      row i = trans (∏-split (Uk ds ls b) (λ j → cross N Qfam i j)) (cong (X i *_) (∏-marked-unit F (K ds ls b) (λ j → cross N Qfam i j)))
      X-lift : ∀ i′ → X (liftPos (Uk ds ls b) i′) ≡ ∏ (λ j′ → cross (Nk ds ls b) Q₂ i′ j′)
      X-lift i′ = ∏-cong (λ j′ → cross-cong {N = N} {M = Nk ds ls b} {Q = Qfam} {Q′ = Q₂} (sym (maskAt-kept N (Uk ds ls b) i′))
        (sym (maskAt-kept N (Uk ds ls b) j′)) (Qfam-lift i′ j′))
      X-K : X (K ds ls b) ≡ 1
      X-K = ∏-ones (λ j′ → cross N Qfam (K ds ls b) (liftPos (Uk ds ls b) j′)) (λ j′ → cross-false N Qfam (K ds ls b) (liftPos (Uk ds ls b) j′) (maskAt-pm ds ls b))
      ∏X : ∏ X ≡ ∏ (λ i′ → ∏ (λ j′ → cross (Nk ds ls b) Q₂ i′ j′))
      ∏X = trans (∏-split (Uk ds ls b) X) (trans (cong₂ _*_ (∏-cong X-lift) (trans (∏-marked-unit F (K ds ls b) X) X-K)) (*-identityʳ _))

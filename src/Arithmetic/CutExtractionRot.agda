{-# OPTIONS --safe --without-K #-}
-- Rotation step of the cut extraction.  Rotating the last leg b of a prefix cut ds | [b] to the front turns the cut
-- into the cut [b] | ds of the same rank (`rankCut-rot`), with the marked and unmarked legs exchanged.  Hence
--   rot-thm   Thm (b ∷ ds) (headMask ds) (rotT (snocOf ds b) T) → Thm (ds ++ [b]) (pm ds [b]) T.
-- A witness for the crossing pair (j, i) of the rotated cut is a witness for the crossing pair (i, j), since the pair masks
-- are symmetric (`pairF-sym`) and rotate by `rot-pairF`; the products over crossing pairs agree by `∏-rot` and `∏-swap`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionRot {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_*_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-identityʳ)
open import Data.Nat.Properties using (*-comm)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.Properties using (∨-comm)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Data.Fin.Base using (zero; suc)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegRotation S using (Snoc; rotT; snocOf)
open import Tensor.LegRotationMask S using (restricts-unrotE; rotMask)
open import Tensor.LegRotationPairs S
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Tensor.LegRotationRank isField inverse nontrivial using (headMask; rankCut-rot)
open import Arithmetic.FinProductPower using (∏; ∏-*)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtraction isField inverse nontrivial using (Thm; cross)

∏-swap : ∀ {m n} (f : Fin m → Fin n → ℕ) → ∏ (λ i → ∏ (λ j → f i j)) ≡ ∏ (λ j → ∏ (λ i → f i j))
∏-swap {ℕ.zero}  {n} f = sym (∏-one n)
  where
  ∏-one : ∀ n → ∏ {n} (λ _ → 1) ≡ 1
  ∏-one ℕ.zero    = refl
  ∏-one (ℕ.suc n) = trans (+-identityʳ _) (∏-one n)
∏-swap {ℕ.suc m} {n} f =
  trans (cong (∏ (f zero) *_) (∏-swap (λ i → f (suc i))))
        (sym (∏-* (f zero) (λ j → ∏ (λ i → f (suc i) j))))

or-comm : ∀ fs (P Q : Mask fs) → orMask fs P Q ≡ orMask fs Q P
or-comm []       _       _       = refl
or-comm (d ∷ fs) (a , P) (c , Q) = cong₂ _,_ (∨-comm a c) (or-comm fs P Q)

pairF-sym : ∀ fs (i j : Fin (length fs)) → pairF fs i j ≡ pairF fs j i
pairF-sym fs i j = trans (pairF-or fs i j) (trans (or-comm fs _ _) (sym (pairF-or fs j i)))

private
  bump-mask : ∀ {d ds b} (r : Fin (ℕ.suc (length ds))) →
    maskAt (b ∷ d ∷ ds) (true , noMask (d ∷ ds)) (bump r) ≡ maskAt (b ∷ ds) (true , noMask ds) r
  bump-mask zero    = refl
  bump-mask (suc r) = refl

-- The rotation exchanges marked and unmarked legs.
maskAt-rot : ∀ ds b (i : Fin (length (ds ++ (b ∷ [])))) →
  maskAt (ds ++ (b ∷ [])) (pm ds (b ∷ [])) i ≡ not (maskAt (b ∷ ds) (headMask {b} ds) (rotPos (snocOf ds b) i))
maskAt-rot []       b zero    = refl
maskAt-rot (d ∷ ds) b zero    = refl
maskAt-rot (d ∷ ds) b (suc i) = trans (maskAt-rot ds b i) (cong not (sym (bump-mask {d} {ds} {b} (rotPos (snocOf ds b) i))))

private
  cond-flip : ∀ (x y : Bool) (v : ℕ) → (if not x ∧ not (not y) then v else 1) ≡ (if y ∧ not x then v else 1)
  cond-flip true  true  v = refl
  cond-flip true  false v = refl
  cond-flip false true  v = refl
  cond-flip false false v = refl

  not-true : ∀ {x} → not x ≡ true → x ≡ false
  not-true {false} _ = refl

  not-false : ∀ {x} → not x ≡ false → x ≡ true
  not-false {true} _ = refl

module _ (ds : List ℕ) (b : ℕ) where
  s = snocOf ds b
  fs = ds ++ (b ∷ [])
  N = pm ds (b ∷ [])
  H = headMask {b} ds

  cross-rot : ∀ (Q : Fin (ℕ.suc (length ds)) → Fin (ℕ.suc (length ds)) → ℕ) (i j : Fin (length fs)) →
    cross {fs} N (λ i j → Q (rotPos s j) (rotPos s i)) i j ≡ cross {b ∷ ds} H Q (rotPos s j) (rotPos s i)
  cross-rot Q i j =
    trans (cong₂ (λ x y → if x ∧ not y then Q (rotPos s j) (rotPos s i) else 1) (maskAt-rot ds b i) (maskAt-rot ds b j))
          (cond-flip (maskAt (b ∷ ds) H (rotPos s i)) (maskAt (b ∷ ds) H (rotPos s j)) _)

  ∏∏-rot : ∀ (G : Fin (ℕ.suc (length ds)) → Fin (ℕ.suc (length ds)) → ℕ) →
    ∏ (λ i → ∏ (λ j → G (rotPos s j) (rotPos s i))) ≡ ∏ (λ x → ∏ (λ y → G x y))
  ∏∏-rot G = trans (∏-swap (λ i j → G (rotPos s j) (rotPos s i)))
    (trans (∏-rot s (λ y → ∏ (λ i → G y (rotPos s i))) )
           (∏-cong (λ y → ∏-rot s (G y))))

  rot-thm : ∀ (T : Tensor fs) → Thm (b ∷ ds) H (rotT s T) → Thm fs N T
  rot-thm T h R sc 1≤ ≤R = (λ i j → Q′ (rotPos s j) (rotPos s i)) , wit , bound
    where
    e : rankCut N T ≡ rankCut H (rotT s T)
    e = rankCut-rot ds b T
    r = h R sc (subst (1 ≤_) e 1≤) (subst (_≤ R) e ≤R)
    Q′ = proj₁ r
    wit : ∀ i j → maskAt fs N i ≡ true → maskAt fs N j ≡ false →
      Restricts T (EprM (pairF fs i j) (Q′ (rotPos s j) (rotPos s i)))
    wit i j mi mj =
      subst (λ P → Restricts T (EprM P (Q′ (rotPos s j) (rotPos s i)))) (pairF-sym fs j i)
        (restricts-unrotE s (pairF fs j i) (Q′ (rotPos s j) (rotPos s i))
          (subst (λ P → Restricts (rotT s T) (EprM P (Q′ (rotPos s j) (rotPos s i)))) (sym (rot-pairF s j i))
            (proj₁ (proj₂ r) (rotPos s j) (rotPos s i)
              (not-false (trans (sym (maskAt-rot ds b j)) mj))
              (not-true (trans (sym (maskAt-rot ds b i)) mi)))))
    bound : rankCut N T ≤ ∏ (λ i → ∏ (λ j → cross {fs} N (λ i j → Q′ (rotPos s j) (rotPos s i)) i j))
    bound = ≤-trans (≤-trans (≤-reflexive e) (proj₂ (proj₂ r)))
      (≤-reflexive (sym (trans (∏-cong (λ i → ∏-cong (λ j → cross-rot Q′ i j))) (∏∏-rot (cross {b ∷ ds} H Q′)))))

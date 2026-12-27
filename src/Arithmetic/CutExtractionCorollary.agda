{-# OPTIONS --safe --without-K #-}
-- Corollary 3.3 of Chen–Yuan (arXiv:2611.28474v2, as reported) for prefix cuts: if the cut rank R = R_N(T) is at least 2 and the
-- field has R + 1 distinct scalars, some crossing pair (i, j) of legs satisfies T ≳ EPR(pair i j, m) with R ≤ m ^ (k * k) for the number
-- k of legs.  This follows from `Arithmetic.CutExtractionPrefix` by two applications of `Arithmetic.MaxFactorBound.max-factor`
-- (largest factor of the product of the factors q i j; the factors of non-crossing pairs equal 1).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionCorollary {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _*_; _^_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ^-monoˡ-≤; ^-*-assoc; ≤-refl)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)
open import Data.Fin.Base using (Fin)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.MaskShape
open import Tensor.PartitionMask using (Mask)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.MaxFactorBound using (max-factor)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtraction isField inverse nontrivial using (Thm; cross)
open import Arithmetic.CutExtractionPrefix isField inverse nontrivial using (prefix-thm)

private
  pick : ∀ {n} (f : Fin (ℕ.suc n) → Fin (ℕ.suc n) → ℕ) r → r ≤ ∏ (λ i → ∏ (λ j → f i j)) →
    Σ (Fin (ℕ.suc n)) λ i → Σ (Fin (ℕ.suc n)) λ j → r ≤ f i j ^ (ℕ.suc n * ℕ.suc n)
  pick {n} f r h = i , j , ≤-trans (≤-trans (proj₂ s1) (^-monoˡ-≤ (ℕ.suc n) (proj₂ s2))) (≤-reflexive (^-*-assoc (f i j) (ℕ.suc n) (ℕ.suc n)))
    where
    s1 = max-factor {n} (λ i → ∏ (λ j → f i j)) h
    i = proj₁ s1
    s2 = max-factor {n} (f i) {∏ (λ j → f i j)} ≤-refl
    j = proj₁ s2

  one-pow : ∀ n → 1 ^ n ≡ 1
  one-pow ℕ.zero    = refl
  one-pow (ℕ.suc n) = cong (1 *_) (one-pow n)

  cross-tf : ∀ {fs} (N : Mask fs) Q (i j : Fin (length fs)) → maskAt fs N i ≡ true → maskAt fs N j ≡ false → cross N Q i j ≡ Q i j
  cross-tf {fs} N Q i j mi mj = trans (cong (λ x → if x ∧ not (maskAt fs N j) then Q i j else 1) mi)
    (cong (λ y → if true ∧ not y then Q i j else 1) mj)

  absurd : 2 ≤ 1 → ⊥
  absurd (s≤s ())

  -- A factor of a non-crossing pair is 1, so a power ≥ 2 forces the pair to cross.
  crossing : ∀ (x y : Bool) (v k r : ℕ) → 2 ≤ r → r ≤ (if x ∧ not y then v else 1) ^ k →
    x ≡ true × y ≡ false
  crossing true  false v k r 2≤ h = refl , refl
  crossing true  true  v k r 2≤ h = ⊥-elim (absurd (≤-trans 2≤ (≤-trans h (≤-reflexive (one-pow k)))))
  crossing false y     v k r 2≤ h = ⊥-elim (absurd (≤-trans 2≤ (≤-trans h (≤-reflexive (one-pow k)))))

-- ds = d ∷ ds′ and rest ls ++ [b]; the shape has k = length of ds ++ (ls ++ [b]) legs.
cor-3-3 : ∀ d ds′ ls b (T : Tensor ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) →
  Scalars 0 (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T) → 2 ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T →
  Σ (Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))) λ i → Σ (Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))) λ j →
  Σ ℕ λ m → maskAt ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) i ≡ true
    × maskAt ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) j ≡ false
    × Restricts T (EprM {(d ∷ ds′) ++ (ls ++ (b ∷ []))} (pairF ((d ∷ ds′) ++ (ls ++ (b ∷ []))) i j) m)
    × rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T ≤ m ^ (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))) * length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))
cor-3-3 d ds′ ls b T sc 2≤ = i , j , Q i j , mi , mj , wit i j mi mj , ≤-trans le (≤-reflexive (cong (λ x → x ^ (k * k)) (cross-tf N Q i j mi mj)))
  where
  N = pm (d ∷ ds′) (ls ++ (b ∷ []))
  k = length ((d ∷ ds′) ++ (ls ++ (b ∷ [])))
  r = rankCut N T
  res = prefix-thm (ℕ.suc (length ds′) ℕ.+ length ls) d ds′ ls b ≤-refl T r sc (≤-trans (s≤s z≤n) 2≤) ≤-refl
  Q = proj₁ res
  wit = proj₁ (proj₂ res)
  bound = proj₂ (proj₂ res)
  p = pick {length (ds′ ++ (ls ++ (b ∷ [])))} (cross N Q) r bound
  i = proj₁ p
  j = proj₁ (proj₂ p)
  le : r ≤ cross N Q i j ^ (k * k)
  le = proj₂ (proj₂ p)
  cr = crossing (maskAt _ N i) (maskAt _ N j) (Q i j) (k * k) r 2≤ le
  mi = proj₁ cr
  mj = proj₂ cr

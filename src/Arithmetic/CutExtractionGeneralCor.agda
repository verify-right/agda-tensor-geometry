{-# OPTIONS --safe --without-K #-}
-- Corollary 3.3 (cleared form) for an arbitrary cut with legs on both sides, for every value of R_I(T)
-- (Chen–Yuan, arXiv:2611.28474v2, as reported).
--
-- `cor-3-3-general`: if the field contains the scalars 0 .. R_I(T) (`Scalars 0 R_I(T)`), N marks some leg and leaves some leg unmarked, then there
-- are a marked leg i, an unmarked leg j and a size m with
--   T restricts to the EPR array `EprM (pairF fs i j) m`   and   R_I(T) ≤ m ^ (|I|·|Iᶜ|).
--
-- Cases on R = R_I(T).  R ≥ 2: the largest crossing size (`Arithmetic.CrossingMaxFactor.sharp-pick`).
-- R = 1: the product of crossing sizes is ≥ 1, so every crossing size is ≥ 1 and so is its power; any crossing pair works.
-- R = 0: 0 ≤ m^e; any crossing pair works.  A crossing pair exists because both sides are nonempty.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionGeneralCor {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _*_; _^_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-refl; *-mono-≤; *-zeroʳ)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.Index using (Shape)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ (λ {x} nz → inverse x nz) using (Scalars)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.CrossingMaxFactor using (cnt; sharp-pick)
open import Arithmetic.CutExtraction isField inverse nontrivial using (cross)
open import Arithmetic.CutExtractionSharp isField inverse nontrivial using (Concl)
open import Arithmetic.CutExtractionGeneral isField inverse nontrivial using (general-thm₀; Ne)

private
  ¬1≤0 : 1 ≤ 0 → ⊥
  ¬1≤0 ()

  pos* : ∀ a b → 1 ≤ a * b → 1 ≤ a × 1 ≤ b
  pos* zero    b h = ⊥-elim (¬1≤0 h)
  pos* (suc a) zero h = ⊥-elim (¬1≤0 (subst (1 ≤_) (*-zeroʳ (suc a)) h))
  pos* (suc a) (suc b) h = s≤s z≤n , s≤s z≤n

  -- Every factor of a product that is ≥ 1 is ≥ 1.
  ∏-pos : ∀ {n} (f : Fin n → ℕ) k → 1 ≤ ∏ f → 1 ≤ f k
  ∏-pos {suc n} f zero    h = proj₁ (pos* (f zero) (∏ (f ∘ suc)) h)
  ∏-pos {suc n} f (suc k) h = ∏-pos (f ∘ suc) k (proj₂ (pos* (f zero) (∏ (f ∘ suc)) h))

  pow-pos : ∀ m e → 1 ≤ m → 1 ≤ m ^ e
  pow-pos m zero    h = s≤s z≤n
  pow-pos m (suc e) h = *-mono-≤ h (pow-pos m e h)

  -- A crossing pair exists when both sides are nonempty.
  marked : ∀ fs (N : Mask fs) → Ne (Sel fs N) → Σ (Fin (length fs)) λ i → maskAt fs N i ≡ true
  marked []        N            ()
  marked (d ∷ fs)  (true  , N)  _ = zero , refl
  marked (d ∷ fs)  (false , N)  ne = let r = marked fs N ne in suc (proj₁ r) , proj₂ r

  unmarked : ∀ fs (N : Mask fs) → Ne (Unsel fs N) → Σ (Fin (length fs)) λ j → maskAt fs N j ≡ false
  unmarked []        N            ()
  unmarked (d ∷ fs)  (false , N)  _ = zero , refl
  unmarked (d ∷ fs)  (true  , N)  ne = let r = unmarked fs N ne in suc (proj₁ r) , proj₂ r

  cross-eq : ∀ {n} (b : Fin n → Bool) (Q : Fin n → Fin n → ℕ) {i j} → b i ≡ true → b j ≡ false →
    (if b i ∧ not (b j) then Q i j else 1) ≡ Q i j
  cross-eq b Q {i} {j} bi bj = cong₂ (λ x y → if x ∧ not y then Q i j else 1) bi bj

  -- Choice of a crossing pair with R ≤ Q i j ^ e, for every R.
  pick : ∀ {n} (b : Fin n → Bool) (Q : Fin n → Fin n → ℕ) r (i₀ j₀ : Fin n) → b i₀ ≡ true → b j₀ ≡ false →
    r ≤ ∏ (λ i → ∏ (λ j → if b i ∧ not (b j) then Q i j else 1)) →
    Σ (Fin n) λ i → Σ (Fin n) λ j → b i ≡ true × b j ≡ false × r ≤ Q i j ^ (cnt b * cnt (not ∘ b))
  pick {zero}  b Q r () j₀ _ _ _
  pick {suc n} b Q zero    i₀ j₀ bi bj h = i₀ , j₀ , bi , bj , z≤n
  pick {suc n} b Q (suc zero) i₀ j₀ bi bj h = i₀ , j₀ , bi , bj , pow-pos (Q i₀ j₀) (cnt b * cnt (not ∘ b)) q≥1
    where
    c : Fin (suc n) → Fin (suc n) → ℕ
    c i j = if b i ∧ not (b j) then Q i j else 1
    q≥1 : 1 ≤ Q i₀ j₀
    q≥1 = subst (1 ≤_) (cross-eq b Q bi bj) (∏-pos (c i₀) j₀ (∏-pos (λ i → ∏ (c i)) i₀ h))
  pick {suc n} b Q (suc (suc r)) i₀ j₀ bi bj h = sharp-pick b Q (suc (suc r)) (s≤s (s≤s z≤n)) h

-- Corollary 3.3 for an arbitrary cut with legs on both sides.
cor-3-3-general : ∀ fs (N : Mask fs) → Ne (Sel fs N) → Ne (Unsel fs N) → (T : Tensor fs) → Scalars 0 (rankCut N T) →
  Σ (Fin (length fs)) λ i → Σ (Fin (length fs)) λ j → Σ ℕ λ m →
    maskAt fs N i ≡ true × maskAt fs N j ≡ false × Restricts T (EprM (pairF fs i j) m)
    × rankCut N T ≤ m ^ (cnt (maskAt fs N) * cnt (not ∘ maskAt fs N))
cor-3-3-general fs N ne₁ ne₂ T sc = i , j , Q i j , mi , mj , wit i j mi mj , le
  where
  res : Concl fs N T
  res = general-thm₀ fs N ne₁ ne₂ T _ sc ≤-refl
  Q = proj₁ res
  wit = proj₁ (proj₂ res)
  p = pick (maskAt fs N) Q _ (proj₁ (marked fs N ne₁)) (proj₁ (unmarked fs N ne₂))
        (proj₂ (marked fs N ne₁)) (proj₂ (unmarked fs N ne₂)) (proj₂ (proj₂ res))
  i = proj₁ p
  j = proj₁ (proj₂ p)
  mi = proj₁ (proj₂ (proj₂ p))
  mj = proj₁ (proj₂ (proj₂ (proj₂ p)))
  le = proj₂ (proj₂ (proj₂ (proj₂ p)))

{-# OPTIONS --safe --without-K #-}
-- Theorem 3.2 without the hypothesis 1 ≤ R_I(T), and Corollary 3.3 with the exponent |I|·|Iᶜ|, for prefix cuts
-- (Chen–Yuan, arXiv:2611.28474v2, as reported).
--   * `prefix-thm₀`: if R_I(T) = 0, every crossing pair gets the size 0; `EprM P 0` has no entries
--     (`Tensor.EPRMaskZero.restricts-empty`), so the witness is trivial.  Otherwise `prefix-thm`.
--   * `cor-3-3-sharp`: R_I(T) ≥ 2 gives a crossing pair (i, j) with T ≳ EPR(i, j, m) and R_I(T) ≤ m^(|I|·|Iᶜ|)
--     (`Arithmetic.CrossingMaxFactor.sharp-pick`).  For |I| = 1 this is the paper's exponent k − 1;
--     `Arithmetic.CutExtractionCorollary.cor-3-3` has the weaker exponent k·k.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionSharp {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _*_; _^_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-refl)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)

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
open import Tensor.EPRMaskZero S using (restricts-empty; pairF-marks)
open import Tensor.MaskShape
open import Tensor.PartitionMask using (Mask)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.CrossingMaxFactor using (cnt; sharp-pick)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtraction isField inverse nontrivial using (cross)
open import Arithmetic.CutExtractionPrefix isField inverse nontrivial using (prefix-thm)

-- The conclusion of `Thm` for a cut N of T.
Concl : ∀ fs (N : Mask fs) → Tensor fs → Set
Concl fs N T =
  Σ (Fin (length fs) → Fin (length fs) → ℕ) λ Q →
    (∀ i j → maskAt fs N i ≡ true → maskAt fs N j ≡ false → Restricts T (EprM (pairF fs i j) (Q i j)))
    × (rankCut N T ≤ ∏ (λ i → ∏ (λ j → cross N Q i j)))

-- Theorem 3.2 without the hypothesis 1 ≤ R_I(T): a tensor with R_I(T) = 0 restricts to the empty EPR arrays (m = 0).
prefix-thm₀ : ∀ d ds′ ls b (T : Tensor ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) (R : ℕ) → Scalars 0 R →
  rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T ≤ R →
  Concl ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
prefix-thm₀ d ds′ ls b T R sc le = go (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T) refl
  where
  N = pm (d ∷ ds′) (ls ++ (b ∷ []))
  F = (d ∷ ds′) ++ (ls ++ (b ∷ []))
  go : ∀ r → rankCut N T ≡ r → Concl F N T
  go ℕ.zero    e = (λ _ _ → 0)
    , (λ i j mi mj → restricts-empty T (pairF F i j) i (pairF-marks F i j))
    , subst (λ x → x ≤ ∏ (λ i → ∏ (λ j → cross {F} N (λ _ _ → 0) i j))) (sym e) z≤n
  go (ℕ.suc r) e = prefix-thm (ℕ.suc (length ds′) ℕ.+ length ls) d ds′ ls b ≤-refl T R sc
    (subst (λ x → 1 ≤ x) (sym e) (s≤s z≤n)) le

-- The numbers of cut and uncut legs of the prefix cut.
private
  cnt-no : ∀ rs → cnt (λ i → maskAt rs (noMask rs) i) ≡ 0
  cnt-no []       = refl
  cnt-no (r ∷ rs) = cnt-no rs

  cnt-no-not : ∀ rs → cnt (λ i → not (maskAt rs (noMask rs) i)) ≡ length rs
  cnt-no-not []       = refl
  cnt-no-not (r ∷ rs) = cong ℕ.suc (cnt-no-not rs)

  cnt-pm : ∀ ds rs → cnt (λ i → maskAt (ds ++ rs) (pm ds rs) i) ≡ length ds
  cnt-pm []       rs = cnt-no rs
  cnt-pm (d ∷ ds) rs = cong ℕ.suc (cnt-pm ds rs)

  cnt-pm-not : ∀ ds rs → cnt (λ i → not (maskAt (ds ++ rs) (pm ds rs) i)) ≡ length rs
  cnt-pm-not []       rs = cnt-no-not rs
  cnt-pm-not (d ∷ ds) rs = cnt-pm-not ds rs

-- Corollary 3.3, cleared form, with exponent |I|·|Iᶜ| (k − 1 when |I| = 1).
cor-3-3-sharp : ∀ d ds′ ls b (T : Tensor ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) →
  Scalars 0 (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T) → 2 ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T →
  Σ (Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))) λ i → Σ (Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))) λ j →
  Σ ℕ λ m → maskAt ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) i ≡ true
    × maskAt ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) j ≡ false
    × Restricts T (EprM {(d ∷ ds′) ++ (ls ++ (b ∷ []))} (pairF ((d ∷ ds′) ++ (ls ++ (b ∷ []))) i j) m)
    × rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T ≤ m ^ (length (d ∷ ds′) * length (ls ++ (b ∷ [])))
cor-3-3-sharp d ds′ ls b T sc 2≤ = i , j , Q i j , mi , mj , wit i j mi mj ,
  subst (λ e → rankCut N T ≤ Q i j ^ e) (cong₂ _*_ (cnt-pm (d ∷ ds′) (ls ++ (b ∷ []))) (cnt-pm-not (d ∷ ds′) (ls ++ (b ∷ [])))) le
  where
  N = pm (d ∷ ds′) (ls ++ (b ∷ []))
  res : Concl ((d ∷ ds′) ++ (ls ++ (b ∷ []))) N T
  res = prefix-thm₀ d ds′ ls b T _ sc ≤-refl
  Q = proj₁ res
  wit = proj₁ (proj₂ res)
  p = sharp-pick (λ i → maskAt _ N i) Q _ 2≤ (proj₂ (proj₂ res))
  i = proj₁ p
  j = proj₁ (proj₂ p)
  mi = proj₁ (proj₂ (proj₂ p))
  mj = proj₁ (proj₂ (proj₂ (proj₂ p)))
  le = proj₂ (proj₂ (proj₂ (proj₂ p)))

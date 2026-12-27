{-# OPTIONS --safe --without-K #-}
-- Growth bound for prefix cuts, from Corollary 3.3 as proved in `Arithmetic.CutExtractionSharp.cor-3-3-sharp`.
--
-- `Tensor.CutGrowth.Growth.cut-growth` takes Theorem 3.2 (an EPR extraction for each of the k−1 pairs (i, j)) as hypotheses.
-- `cor-3-3-sharp` supplies one crossing pair (i, j) with T ≳ EPR(i, j; m) and R ≤ m^(|I|·|Iᶜ|), so it discharges the extraction
-- hypothesis with a single pair: 2^(a·|I|·|Iᶜ|) ≤ R gives θ^a ≤ F(T).  For |I| = 1 the exponent is k−1, the bound of the source.
-- R = 1 is excluded (2 ≤ R) and only prefix cuts are covered.
-- Hypotheses kept: the growth law θ^b ≤ F(E i j n) for 2^b ≤ n, and the translation `link` of `Restricts T (EprM …)` to ≲.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutGrowthPrefix {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _*_; _^_)
open import Data.List.Base using (List; _∷_; _++_; []; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)
import Data.Nat.Properties as ℕP
open import Data.List.Properties using (length-++)
open import Tensor.RestrictionSpectrum
open import Tensor.CutGrowth using (floor-root)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Tensor.Finite S using () renaming (Tensor to Tn)
open import Tensor.Restriction S using (Restricts)
open import Tensor.EPRMask S using (EprM)
open import Tensor.EPRPairF S using (pairF)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtractionSharp isField inverse nontrivial using (cor-3-3-sharp)

-- 2^(a·p) ≤ R ≤ q^p with p ≥ 1 gives 2^a ≤ q.
floor-rootP : ∀ a p R q → 1 ≤ p → 2 ^ (a * p) ≤ R → R ≤ q ^ p → 2 ^ a ≤ q
floor-rootP a (ℕ.suc m) R q _ = floor-root a m R q

private
  pos-len : ∀ (d : ℕ) (ds′ ls : List ℕ) (b : ℕ) → 1 ≤ length (d ∷ ds′) * length (ls ++ (b ∷ []))
  pos-len d ds′ ls b = ℕP.*-mono-≤ {1} {length (d ∷ ds′)} {1} {length (ls ++ (b ∷ []))} (ℕ.s≤s ℕ.z≤n)
    (subst (1 ≤_) (sym (length-++ ls {b ∷ []})) (ℕP.m≤n+m 1 (length ls)))

module Growth {A : RestrictionAlgebra} {M : OrderedMonoid} (Sp : Spectrum A M) where
  open RestrictionAlgebra A
  open OrderedMonoid M
  open Spectrum Sp

  -- Prefix cut ds | rest with k = |ds| + |rest| legs; shape written out as in `cor-3-3-sharp`.
  cut-growth-cor : ∀ d ds′ ls b (T : Tn ((d ∷ ds′) ++ (ls ++ (b ∷ []))))
    (⌜_⌝ : Tn ((d ∷ ds′) ++ (ls ++ (b ∷ []))) → Tensor)
    → ∀ {θ a}
    → (E : Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) → Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) → ℕ → Tensor)
    → (∀ i j m → Restricts T (EprM (pairF ((d ∷ ds′) ++ (ls ++ (b ∷ []))) i j) m) → E i j m ≲ ⌜ T ⌝)
    → (∀ i j c n → 2 ^ c ≤ n → θ ^ᵥ c ≤ᵥ F (E i j n))
    → Scalars 0 (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T)
    → 2 ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
    → 2 ^ (a * (length (d ∷ ds′) * length (ls ++ (b ∷ [])))) ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
    → θ ^ᵥ a ≤ᵥ F ⌜ T ⌝
  cut-growth-cor d ds′ ls b T ⌜_⌝ {θ} {a} E link grow sc 2≤ floor =
    let (i , j , m , _ , _ , w , le) = cor-3-3-sharp d ds′ ls b T sc 2≤ in
    ≤-trans (grow i j a m (floor-rootP a (length (d ∷ ds′) * length (ls ++ (b ∷ []))) (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T) m (pos-len d ds′ ls b) floor le)) (F-mono (link i j m w))

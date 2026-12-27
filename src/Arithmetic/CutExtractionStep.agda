{-# OPTIONS --safe --without-K #-}
-- Induction step of the cut extraction (Chen–Yuan, Theorem 3.2) for T on ds ++ (ls ++ [b]) and the cut N = ds | ls ++ [b].
-- Assume the theorem for every tensor on ds ++ ls with cut ds | ls (`IH₂`) and on ds ++ [b] with cut ds | [b] (`IH₁`).
--   1. Contract the last leg with a vector u chosen by `contract-step`: S₂ has c₊ = #{l | r_l ≠ 0} ≤ R_{Nk}(S₂), and T restricts to S₂.
--   2. Slice T at the index l* of the largest increment r_l*: r_l* ≤ rank (block T l*) ≤ R_{Kp}(S₁), and T restricts to S₁.
--   3. `IH₂` for S₂ and `IH₁` for S₁ give exponents Q₂ and Q₁; `Qfam` combines them (`Arithmetic.CutStepProducts`).
--   R_N(T) = Σ r_l ≤ c₊ · max r_l ≤ (∏ cross Nk Q₂) · (∏ cross Kp Q₁) = ∏ cross N Qfam.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionStep {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _*_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; *-mono-≤; *-zeroʳ)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Fin.Properties using (_≟_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Tensor.MaskShape
open import Arithmetic.MaxFactorBound using (argmax)

open import Relation.Nullary using (¬_)

private
  inv′ : ∀ {x} → ¬ (x ≡ 𝟘) → Σ (Fin q) λ y → _⊗_ x y ≡ 𝟙
  inv′ {x} nz = inverse x nz
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.Restriction S using (Restricts; restricts-trans)
open import Tensor.EPRMask S using (EprM; embed-restricts)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.EPRPairF S using (pairF; liftMask-pairF)
open import Tensor.LegSlice S using (slice; slice-restricts)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Tensor.LegSliceRank isField inverse nontrivial using (rank-slice)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; module Solve)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars; rk)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.IndexFin using (size; enum)
open import Arithmetic.PairwiseCount using (supp; sum≤supp*max)
open import Arithmetic.FinProductPower using (∏)
open import Arithmetic.PositionProducts
open import Arithmetic.PositionSplit
open import Arithmetic.GreedyRankBlocks isField inverse nontrivial using (regroup; block; rk≤rank-block; supp-sum≤rank; rank-flatten-sum)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm; K; Uk; Nk; S₂; contract-step; maskAt-pm)
open import Arithmetic.SliceBridge isField inverse nontrivial using (lsMask; Kp; selIx; block-bridge; σ-slice)
open import Arithmetic.CutStepMasks isField inverse nontrivial
open import Arithmetic.CutStepProducts isField inverse nontrivial
import Arithmetic.CutStepWitness isField inverse nontrivial as CW
open import Arithmetic.PrefixCutRank isField inverse nontrivial using (rankCut-pm′)
open import Arithmetic.CutExtraction isField inverse nontrivial using (Thm; cast-thm; σ-kept; cross)

------------------------------------------------------------------------
-- Small arithmetic

argmax′ : ∀ {n} (r : Fin n → ℕ) → 1 ≤ Σℕ r → Σ (Fin n) λ l → ∀ l′ → r l′ ≤ r l
argmax′ {ℕ.zero}  r ()
argmax′ {ℕ.suc n} r _ = argmax r

pos-left : ∀ C M → 1 ≤ C * M → 1 ≤ C
pos-left ℕ.zero    M ()
pos-left (ℕ.suc C) M _ = s≤s z≤n

pos-right : ∀ C M → 1 ≤ C * M → 1 ≤ M
pos-right C (ℕ.suc M) _ = s≤s z≤n
pos-right C ℕ.zero    h = pos0 (subst (1 ≤_) (*-zeroʳ C) h)
  where
  pos0 : 1 ≤ 0 → 1 ≤ 0
  pos0 x = x

------------------------------------------------------------------------
-- The step

step-thm : ∀ (ds ls : List ℕ) (b : ℕ) →
  (∀ T₂ → Thm (ds ++ ls) (pm ds ls) T₂) →
  (∀ T₁ → Thm (ds ++ (b ∷ [])) (pm ds (b ∷ [])) T₁) →
  ∀ T → Thm (ds ++ (ls ++ (b ∷ []))) (pm ds (ls ++ (b ∷ []))) T
step-thm ds ls b IH₂ IH₁ T R sc 1≤ ≤R = Qfam ds ls b Q₂ Q₁ , wit , bound
  where
  F = ds ++ (ls ++ (b ∷ []))
  N = pm ds (ls ++ (b ∷ []))
  r : Fin (size ls) → ℕ
  r = rk (regroup {ds} {ls} {b} T)
  e₀ : rankCut N T ≡ Solve.rank (flatten {ds} {ls ++ (b ∷ [])} T)
  e₀ = rankCut-pm′ ds (ls ++ (b ∷ [])) T
  e₁ : rankCut N T ≡ Σℕ r
  e₁ = trans e₀ (rank-flatten-sum {ds} {ls} {b} T)
  c≤R = ≤-trans (supp-sum≤rank {ds} {ls} {b} T) (≤-trans (≤-reflexive (sym e₀)) ≤R)
  cs = contract-step ds ls b R T sc c≤R
  u = proj₁ cs
  rest = proj₁ (proj₂ cs)
  cle = proj₁ (proj₂ (proj₂ cs))
  up = proj₂ (proj₂ (proj₂ cs))
  S₂′ = S₂ ds ls b u T
  am = argmax′ r (subst (1 ≤_) e₁ 1≤)
  l* = proj₁ am
  M = r l*
  tot = sum≤supp*max r M (proj₂ am)
  1≤CM = ≤-trans (subst (1 ≤_) e₁ 1≤) tot
  1≤C = pos-left (Σℕ (supp r)) M 1≤CM
  1≤M = pos-right (Σℕ (supp r)) M 1≤CM
  ι = selIx ds ls b (enum ls l*)
  S₁ = slice (lsMask ds ls b) ι T
  M≤ρ₁ = ≤-trans (rk≤rank-block {ds} {ls} {b} T l*) (block-bridge ds ls b T l*)
  h₂ = cast-thm (σ-kept ds ls b) S₂′ (IH₂ (subst (λ p → Tensor (proj₁ p)) (σ-kept ds ls b) S₂′))
  w₂ = h₂ R sc (≤-trans 1≤C cle) (≤-trans up ≤R)
  Q₂ = proj₁ w₂
  wit₂ = proj₁ (proj₂ w₂)
  bd₂ = proj₂ (proj₂ w₂)
  h₁ = cast-thm (σ-slice ds ls b) S₁ (IH₁ (subst (λ p → Tensor (proj₁ p)) (σ-slice ds ls b) S₁))
  w₁ = h₁ R sc (≤-trans 1≤M M≤ρ₁) (≤-trans (rank-slice N (lsMask ds ls b) (disj-N-Ls ds ls b) ι T) ≤R)
  Q₁ = proj₁ w₁
  wit₁ = proj₁ (proj₂ w₁)
  bd₁ = proj₂ (proj₂ w₁)

  bound : rankCut N T ≤ ∏ (λ i → ∏ (λ j → cross N (Qfam ds ls b Q₂ Q₁) i j))
  bound = ≤-trans (≤-reflexive e₁) (≤-trans tot
    (≤-trans (*-mono-≤ (≤-trans cle bd₂) (≤-trans M≤ρ₁ bd₁)) (≤-reflexive (sym (product-split ds ls b Q₂ Q₁)))))

  wit = CW.wit ds ls b Q₂ Q₁ T S₂′ S₁ rest (slice-restricts (lsMask ds ls b) ι T) wit₂ wit₁

{-# OPTIONS --safe --without-K #-}
-- Witness form of Chen–Yuan, Theorem 3.2 for prefix cuts, by induction on the number of legs.
-- For ds = d ∷ ds′ and a nonempty rest ls ++ [b], every tensor T on ds ++ (ls ++ [b]) satisfies `Thm`: for R ≥ R_N(T) ≥ 1
-- there are exponents Q with T ≳ EPR(pair i j, Q i j) for every crossing pair and R_N(T) ≤ ∏ over crossing pairs of Q i j.
--   * two legs                         `Arithmetic.CutExtractionBase.base-thm`;
--   * rest ls ++ [b] with ls nonempty  `Arithmetic.CutExtractionStep.step-thm`, whose two hypotheses are cuts with fewer legs
--                                      (ds | ls and ds | [b]);
--   * rest [b] and |ds| ≥ 2            rotate b to the front (`Arithmetic.CutExtractionRot.rot-thm`): the cut [b] | ds has a
--                                      rest with at least two legs, covered by the previous case with the same number of legs.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutExtractionPrefix {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (_≤_; _+_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-identityʳ; +-suc; +-comm; m≤m+n)
open import Data.List.Base using (List; []; _∷_; _++_; _∷ʳ_; length)
open import Data.List.Properties using (length-++)
open import Data.List.Reverse using (Reverse; _∶_∶ʳ_; reverseView; [])
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
  S = CommutativeRing.commutativeSemiring Fld

open import Tensor.Finite S using (Tensor)
open import Tensor.LegRotation S using (rotT; snocOf)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtraction isField inverse nontrivial using (Thm)
open import Arithmetic.CutExtractionBase isField inverse nontrivial using (base-thm)
open import Arithmetic.CutExtractionStep isField inverse nontrivial using (step-thm)
open import Arithmetic.CutExtractionRot isField inverse nontrivial using (rot-thm)

-- ds = d ∷ ds′ with the rest ls ++ [b], and the legs of ds and ls fewer than n + 1 in number.
Prefix : ℕ → Set
Prefix n = ∀ d ds′ ls b → ℕ.suc (length ds′) + length ls ≤ n →
  ∀ (T : Tensor ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) → Thm ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) T

private
  len-snoc : ∀ (xs : List ℕ) x → length (xs ∷ʳ x) ≡ ℕ.suc (length xs)
  len-snoc xs x = trans (length-++ xs) (+-comm (length xs) 1)

  pred-≤ : ∀ {a b} → ℕ.suc a ≤ ℕ.suc b → a ≤ b
  pred-≤ (s≤s h) = h

  -- suc a + suc b ≤ suc n gives suc a + b ≤ n
  shrink : ∀ a b n → ℕ.suc a + ℕ.suc b ≤ ℕ.suc n → ℕ.suc a + b ≤ n
  shrink a b n h = pred-≤ (≤-trans (≤-reflexive (sym (cong ℕ.suc (+-suc a b)))) h)

module Level (n : ℕ) (IH : Prefix n) where

  -- rest with at least two legs
  stepCase : ∀ d ds′ ls b → 1 ≤ length ls → ℕ.suc (length ds′) + length ls ≤ ℕ.suc n →
    ∀ T → Thm ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
  stepCase d ds′ ls b = go ls (reverseView ls)
    where
    go : ∀ ls → Reverse ls → 1 ≤ length ls → ℕ.suc (length ds′) + length ls ≤ ℕ.suc n →
      ∀ T → Thm ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) T
    go .[] [] ()
    go .(ls′ ∷ʳ b′) (ls′ ∶ _ ∶ʳ b′) _ bd T = step-thm (d ∷ ds′) (ls′ ∷ʳ b′) b IH₂ IH₁ T
      where
      bd₂ : ℕ.suc (length ds′) + length ls′ ≤ n
      bd₂ = shrink (length ds′) (length ls′) n (≤-trans (≤-reflexive (cong (λ x → ℕ.suc (length ds′) + x) (sym (len-snoc ls′ b′)))) bd)
      bd₁ : ℕ.suc (length ds′) + length ([] {A = ℕ}) ≤ n
      bd₁ = ≤-trans (≤-reflexive (+-identityʳ _)) (≤-trans (m≤m+n (ℕ.suc (length ds′)) (length ls′)) bd₂)
      IH₂ = IH d ds′ ls′ b′ bd₂
      IH₁ = IH d ds′ [] b bd₁

  -- rest [b] and |ds| ≥ 2
  rotCase : ∀ ds b → 2 ≤ length ds → length ds ≤ ℕ.suc n → ∀ (T : Tensor (ds ++ (b ∷ []))) → Thm (ds ++ (b ∷ [])) (pm ds (b ∷ [])) T
  rotCase ds b = go ds (reverseView ds)
    where
    go : ∀ ds → Reverse ds → 2 ≤ length ds → length ds ≤ ℕ.suc n → ∀ (T : Tensor (ds ++ (b ∷ []))) → Thm (ds ++ (b ∷ [])) (pm ds (b ∷ [])) T
    go .[] [] ()
    go .(ds₀ ∷ʳ e) (ds₀ ∶ _ ∶ʳ e) 2≤ le T = rot-thm (ds₀ ∷ʳ e) b T (stepCase b [] ds₀ e 1≤ bd (rotT (snocOf (ds₀ ∷ʳ e) b) T))
      where
      l≡ = len-snoc ds₀ e
      1≤ : 1 ≤ length ds₀
      1≤ = pred-≤ (≤-trans 2≤ (≤-reflexive l≡))
      bd : ℕ.suc (length ([] {A = ℕ})) + length ds₀ ≤ ℕ.suc n
      bd = ≤-trans (≤-reflexive (sym l≡)) le

  main : Prefix (ℕ.suc n)
  main d ds′ []        b bd T = base-or-rot ds′ bd T
    where
    base-or-rot : ∀ ds′ → ℕ.suc (length ds′) + 0 ≤ ℕ.suc n → ∀ (T : Tensor ((d ∷ ds′) ++ (b ∷ []))) →
      Thm ((d ∷ ds′) ++ (b ∷ [])) (pm (d ∷ ds′) (b ∷ [])) T
    base-or-rot []        _  T = base-thm d b T
    base-or-rot (d₂ ∷ ds″) bd′ T = rotCase (d ∷ d₂ ∷ ds″) b (s≤s (s≤s z≤n)) (≤-trans (≤-reflexive (sym (+-identityʳ _))) bd′) T
  main d ds′ (l ∷ ls) b bd T = stepCase d ds′ (l ∷ ls) b (s≤s z≤n) bd T

prefix-thm : ∀ n → Prefix n
prefix-thm ℕ.zero    d ds′ ls b ()
prefix-thm (ℕ.suc n) = Level.main n (prefix-thm n)

{-# OPTIONS --safe --without-K #-}
-- Corollary 3.3 of Chen–Yuan (arXiv:2611.28474v2, as reported) for prefix cuts, with the exponent k·k for k legs:
-- if the cut rank R is at least 2 and the field has R + 1 distinct scalars, some crossing pair (i, j) of legs satisfies
-- T ≳ EPR(pair i j, m) with R ≤ m ^ (k * k). It follows from `CutExtractionSharp.cor-3-3-sharp`, whose exponent
-- |I|·|Iᶜ| is at most k·k.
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

open import Data.Nat.Base as ℕ using (_≤_; _*_; _^_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ^-monoʳ-≤; *-mono-≤; m≤m+n; m≤n+m)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym)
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
open import Tensor.MaskShape
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut)
open import Arithmetic.PairwiseFill Field _≟_ inv′ using (Scalars)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm)
open import Arithmetic.CutExtractionSharp isField inverse nontrivial using (cor-3-3-sharp)

private
  -- A power that is at least 2 has a nonzero base, so it grows with the exponent.
  raise : ∀ m {r e f} → 2 ≤ r → r ≤ m ^ e → e ≤ f → r ≤ m ^ f
  raise (ℕ.suc m)            2≤ h e≤f = ≤-trans h (^-monoʳ-≤ (ℕ.suc m) e≤f)
  raise ℕ.zero {e = ℕ.zero}  2≤ h e≤f with ≤-trans 2≤ h
  ... | s≤s ()
  raise ℕ.zero {e = ℕ.suc _} 2≤ h e≤f with ≤-trans 2≤ h
  ... | ()

-- ds = d ∷ ds′ and rest ls ++ [b]; the shape has k = length of ds ++ (ls ++ [b]) legs.
cor-3-3 : ∀ d ds′ ls b (T : Tensor ((d ∷ ds′) ++ (ls ++ (b ∷ [])))) →
  Scalars 0 (rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T) → 2 ≤ rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T →
  Σ (Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))) λ i → Σ (Fin (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))) λ j →
  Σ ℕ λ m → maskAt ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) i ≡ true
    × maskAt ((d ∷ ds′) ++ (ls ++ (b ∷ []))) (pm (d ∷ ds′) (ls ++ (b ∷ []))) j ≡ false
    × Restricts T (EprM {(d ∷ ds′) ++ (ls ++ (b ∷ []))} (pairF ((d ∷ ds′) ++ (ls ++ (b ∷ []))) i j) m)
    × rankCut (pm (d ∷ ds′) (ls ++ (b ∷ []))) T ≤ m ^ (length ((d ∷ ds′) ++ (ls ++ (b ∷ []))) * length ((d ∷ ds′) ++ (ls ++ (b ∷ []))))
cor-3-3 d ds′ ls b T sc 2≤ =
  let (i , j , m , mi , mj , res , le) = cor-3-3-sharp d ds′ ls b T sc 2≤
  in i , j , m , mi , mj , res , raise m 2≤ le (*-mono-≤ cut≤k rest≤k)
  where
  k≡ = length-++ (d ∷ ds′) {ls ++ (b ∷ [])}
  cut≤k = ≤-trans (m≤m+n (length (d ∷ ds′)) (length (ls ++ (b ∷ [])))) (≤-reflexive (sym k≡))
  rest≤k = ≤-trans (m≤n+m (length (ls ++ (b ∷ []))) (length (d ∷ ds′))) (≤-reflexive (sym k≡))

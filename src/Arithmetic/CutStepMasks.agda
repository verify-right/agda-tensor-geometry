{-# OPTIONS --safe --without-K #-}
-- Mask facts for the induction step on ds ++ (ls ++ [b]) with cut N = ds | ls ++ [b]:
-- the cut N and the mask `lsMask` of the middle legs are disjoint, and the slice at ls keeps one unmarked leg, `Bp`, the leg b.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CutStepMasks {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Unit.Base using (tt; ⊤)
open import Relation.Binary.PropositionalEquality using (refl; cong)
open import Tensor.MaskShape
open import Arithmetic.PositionProducts using (liftPos)
open import Arithmetic.GeneralCutStep isField inverse nontrivial using (pm; K; Uk)
open import Arithmetic.SliceBridge isField inverse nontrivial using (lsMask; Kp)

N-Ls : ∀ ds ls b (i : Fin (length (ds ++ (ls ++ (b ∷ []))))) →
  maskAt (ds ++ (ls ++ (b ∷ []))) (pm ds (ls ++ (b ∷ []))) i ≡ true →
  maskAt (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b) i ≡ false
N-Ls []       []       b zero    ()
N-Ls []       (l ∷ ls) b zero    ()
N-Ls []       (l ∷ ls) b (suc i) e = N-Ls [] ls b i e
N-Ls (d ∷ ds) ls       b zero    e = refl
N-Ls (d ∷ ds) ls       b (suc i) e = N-Ls ds ls b i e

disj-N-Ls : ∀ ds ls b → Disj (pm ds (ls ++ (b ∷ []))) (lsMask ds ls b)
disj-N-Ls []       []       b = tt
disj-N-Ls []       (l ∷ ls) b = disj-N-Ls [] ls b
disj-N-Ls (d ∷ ds) ls       b = disj-N-Ls ds ls b

-- The position of b among the surviving legs of the slice.
Bp : ∀ ds ls b → Fin (length (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b)))
Bp []       []       b = zero
Bp []       (l ∷ ls) b = Bp [] ls b
Bp (d ∷ ds) ls       b = suc (Bp ds ls b)

lift-Bp : ∀ ds ls b → liftPos (lsMask ds ls b) (Bp ds ls b) ≡ K ds ls b
lift-Bp []       []       b = refl
lift-Bp []       (l ∷ ls) b = cong suc (lift-Bp [] ls b)
lift-Bp (d ∷ ds) ls       b = cong suc (lift-Bp ds ls b)

maskAt-Bp : ∀ ds ls b → maskAt (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b)) (Kp ds ls b) (Bp ds ls b) ≡ false
maskAt-Bp []       []       b = refl
maskAt-Bp []       (l ∷ ls) b = maskAt-Bp [] ls b
maskAt-Bp (d ∷ ds) ls       b = maskAt-Bp ds ls b

unique-Bp : ∀ ds ls b (j : Fin (length (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b)))) →
  maskAt (Unsel (ds ++ (ls ++ (b ∷ []))) (lsMask ds ls b)) (Kp ds ls b) j ≡ false → Bp ds ls b ≡ j
unique-Bp []       []       b zero    e = refl
unique-Bp []       []       b (suc ()) e
unique-Bp []       (l ∷ ls) b j       e = unique-Bp [] ls b j e
unique-Bp (d ∷ ds) ls       b zero    ()
unique-Bp (d ∷ ds) ls       b (suc j) e = cong suc (unique-Bp ds ls b j e)

maskAt-Uk-K : ∀ ds ls b → maskAt (ds ++ (ls ++ (b ∷ []))) (Uk ds ls b) (K ds ls b) ≡ true
maskAt-Uk-K []       []       b = refl
maskAt-Uk-K []       (l ∷ ls) b = maskAt-Uk-K [] ls b
maskAt-Uk-K (d ∷ ds) ls       b = maskAt-Uk-K ds ls b

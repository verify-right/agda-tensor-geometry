{-# OPTIONS --safe --without-K #-}
-- Converse of `HN.Variational`: a graded flag F with J(F) ≤ J(HN flag) cuts out the same
-- subobjects as the HN flag.
--
-- Generic part (any table m and any non-increasing grades):
--   `zero-rect`   if m vanishes on the two off-diagonal blocks of a p×q cut, the p×q rectangle sum
--                 equals the rectangle sums over all columns and over all rows;
--   `prefix-cut`  for non-increasing grades, the steps of grade ≥ t form a prefix.
-- Lattice part (`Core.Against.cut-equal`): for each threshold t, the HN prefix C_p and the flag
-- prefix F_q of grade ≥ t are ≈, because `grades-match` makes both blocks vanish and the
-- valuation is strict (`Lattice.JointGrade.Chains.reconstruct`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.VariationalCharacterization {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties as NP using (+-cancelʳ-≡; ≤-refl; ≤-trans; <⇒≤; _≤?_; m≤n⇒m<n∨m≡n)
open import Data.Integer.Base using (ℤ; +_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ZP using (≤-trans; <-≤-trans; ≤-<-trans) 
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
open import Lattice.JointGrade using (rect)
import Lattice.JointGrade as JG
import Finite.SumN
open import Finite.SumN using (sumN)
import HN.Series L as Ser
import HN.Flag L as FL
import HN.Objective L as Obj
import HN.Variational L as Var
import HN.GradeOrder L as GO

------------------------------------------------------------------------
-- Generic part

sumN-zero : ∀ n (t : ℕ → ℕ) → (∀ j → j <ₙ n → t j ≡ 0) → sumN n t ≡ 0
sumN-zero zero t z = PE.refl
sumN-zero (suc n) t z = PE.trans (PE.cong (_+ₙ t n) (sumN-zero n t (λ j j<n → z j (<⇒≤ (ℕ.s≤s j<n)))))
                                  (z n ≤-refl)

-- Terms past q vanish: the sum over [0,n) is the sum over [0,q).
sumN-tail : ∀ n q (t : ℕ → ℕ) → q ≤ₙ n → (∀ j → q ≤ₙ j → j <ₙ n → t j ≡ 0) → sumN n t ≡ sumN q t
sumN-tail zero q t q≤n z = PE.cong (λ k → sumN k t) (PE.sym (NP.n≤0⇒n≡0 q≤n))
sumN-tail (suc n) q t q≤n z with q ≤? n
... | yes q≤n′ = PE.trans (PE.cong (sumN n t +ₙ_) (z n q≤n′ ≤-refl))
                   (PE.trans (NP.+-identityʳ _) (sumN-tail n q t q≤n′ (λ j qj jn → z j qj (<⇒≤ (ℕ.s≤s jn)))))
... | no q≰n = PE.cong (λ k → sumN k t) (PE.sym (NP.≤-antisym q≤n (NP.≮⇒≥ (λ n<q → q≰n (ℕ.s≤s⁻¹ n<q)))))

module _ (m : ℕ → ℕ → ℕ) (len nq p q : ℕ) (p≤len : p ≤ₙ len) (q≤nq : q ≤ₙ nq)
         (vanish₁ : ∀ i j → i <ₙ p → q ≤ₙ j → j <ₙ nq → m i j ≡ 0)
         (vanish₂ : ∀ i j → p ≤ₙ i → i <ₙ len → j <ₙ q → m i j ≡ 0) where

  zero-rect : (rect m p nq ≡ rect m p q) × (rect m len q ≡ rect m p q)
  zero-rect = sumN-cong′ , rows
    where
    sumN-cong′ : rect m p nq ≡ rect m p q
    sumN-cong′ = Finite.SumN.sumN-cong p (λ i i<p → sumN-tail nq q (m i) q≤nq (λ j qj jn → vanish₁ i j i<p qj jn))
    rows : rect m len q ≡ rect m p q
    rows = sumN-tail len p (λ i → sumN q (m i)) p≤len
             (λ i pi il → sumN-zero q (m i) (λ j jq → vanish₂ i j pi il jq))

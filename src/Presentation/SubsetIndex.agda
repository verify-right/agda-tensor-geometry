{-# OPTIONS --safe --without-K #-}
-- Subsets of {0,…,m−1} as indices Fin (2^m), matching the first-index split of `Presentation.DeletionMatrix`:
-- the first half of Fin (2^{m+1}) holds sets without index 0, the second half sets with it.
-- `enc` and `dec` are mutually inverse (`dec-enc`, `enc-dec`), and a sum over Fin (2^m) is the sum over subsets
-- (`Sums.sum-dec`), so matrices indexed by Fin (2^m) are the subset-indexed matrices of `DeletionMatrix`.
module Presentation.SubsetIndex where

import Algebra.Bundles

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _^_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt; join) renaming (zero to fz)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl; trans to trans′; sym to sym′)

-- 2^{m+1} = 2^m + 2^m (definitionally 2^m + (2^m + 0)).
half : ℕ → ℕ
half m = 2 ^ m

enc : ∀ {m} → Vec Bool m → Fin (2 ^ m)
enc [] = fz
enc {suc m} (false ∷ V) = enc V ↑ˡ (2 ^ m + 0)
enc {suc m} (true ∷ V) = (2 ^ m) ↑ʳ (enc V ↑ˡ 0)

dec : ∀ {m} → Fin (2 ^ m) → Vec Bool m
dec {zero} _ = []
dec {suc m} i with splitAt (2 ^ m) i
... | inj₁ j = false ∷ dec j
... | inj₂ k with splitAt (2 ^ m) {0} k
...   | inj₁ j = true ∷ dec j

dec-enc : ∀ {m} (V : Vec Bool m) → dec (enc V) ≡ V
dec-enc [] = ≡-refl
dec-enc {suc m} (false ∷ V) rewrite splitAt-↑ˡ (2 ^ m) (enc V) (2 ^ m + 0) = cong (false ∷_) (dec-enc V)
dec-enc {suc m} (true ∷ V) rewrite splitAt-↑ʳ (2 ^ m) (2 ^ m + 0) (enc V ↑ˡ 0) | splitAt-↑ˡ (2 ^ m) (enc V) 0 =
  cong (true ∷_) (dec-enc V)

enc-dec : ∀ {m} (i : Fin (2 ^ m)) → enc (dec {m} i) ≡ i
enc-dec {zero} fz = ≡-refl
enc-dec {suc m} i with splitAt (2 ^ m) i in eq
... | inj₁ j = trans′ (cong (_↑ˡ (2 ^ m + 0)) (enc-dec {m} j)) (trans′ (cong (join (2 ^ m) (2 ^ m + 0)) (sym′ eq)) (join-splitAt (2 ^ m) (2 ^ m + 0) i))
... | inj₂ k with splitAt (2 ^ m) {0} k in eq₂
...   | inj₁ j = trans′ (cong (λ t → (2 ^ m) ↑ʳ (t ↑ˡ 0)) (enc-dec {m} j))
                   (trans′ (cong ((2 ^ m) ↑ʳ_) (trans′ (cong (join (2 ^ m) 0) (sym′ eq₂)) (join-splitAt (2 ^ m) 0 k)))
                           (trans′ (cong (join (2 ^ m) (2 ^ m + 0)) (sym′ eq)) (join-splitAt (2 ^ m) (2 ^ m + 0) i)))

module Sums {c ℓ} (R : Algebra.Bundles.CommutativeRing c ℓ) where
  open Algebra.Bundles.CommutativeRing R hiding (_+_; zero)
  open Algebra.Bundles.CommutativeRing R using () renaming (_+_ to _⊹_)
  open import Algebra.Properties.Semiring.Sum semiring using (sum)
  open import Presentation.DeletionMatrix R using (sumV)

  sum-split : ∀ a b (f : Fin (a + b) → Carrier) → sum f ≈ sum (λ i → f (i ↑ˡ b)) ⊹ sum (λ j → f (a ↑ʳ j))
  sum-split zero b f = sym (+-identityˡ _)
  sum-split (suc a) b f = trans (+-congˡ (sum-split a b (λ i → f (Data.Fin.Base.suc i)))) (sym (+-assoc _ _ _))
    where import Data.Fin.Base

  sum-zero-fin : (f : Fin 0 → Carrier) → sum f ≈ 0#
  sum-zero-fin f = refl

  sum-dec : ∀ {m} (f : Fin (2 ^ m) → Carrier) → sum f ≈ sumV {m} (λ V → f (enc V))
  sum-dec {zero} f = +-identityʳ (f fz)
  sum-dec {suc m} f =
    trans (sum-split (2 ^ m) (2 ^ m + 0) f)
      (+-cong (sum-dec {m} (λ i → f (i ↑ˡ (2 ^ m + 0))))
              (trans (sum-split (2 ^ m) 0 (λ j → f ((2 ^ m) ↑ʳ j)))
                     (trans (+-identityʳ _) (sum-dec {m} (λ i → f ((2 ^ m) ↑ʳ (i ↑ˡ 0)))))))

{-# OPTIONS --safe --without-K #-}
-- Power sums determine the root multiset (Newton–Girard, NW-2).
--
-- For xs = [x₁,…,x_r] let Pm xs be the coefficient sequence of the monic polynomial
-- ∏(t − xᵢ), built by repeated multiplication by a linear factor (`lin`).  Then
--
--   Pm xs j  ≈  (−1)ᵏ e_k(xs)   whenever  j + k = r                 (`Pm-coeff`),
--
-- so by `Algebra.NewtonRecovery.recover` the power sums p₁,…,p_r determine Pm xs over a
-- torsion-free ring.  Cancelling one linear factor (`cancel-lin`, no hypothesis on the ring)
-- and finding a root of the other side (`root-in`, needs `NoZeroDivisors`) gives
--
--   `roots-from-power-sums`:  Torsionfree, NoZeroDivisors, |xs| = |ys| = r and
--   p_i(xs) ≈ p_i(ys) for 1 ≤ i ≤ r   ⇒   xs ↭ ys  (permutation up to ≈).
--
-- No decidable equality is needed: roots are located by the zero-product property.
-- Sources: Macdonald, Symmetric Functions and Hall Polynomials, I (2.11'), (2.14).
-- Lean statements are only loosely related and non-constructive (hint only):
--   google-deepmind-formal-papers/PaperLib/NumberTheory/LFunctions/MultiplicativeShiftSum/
--   PowerRootAmplification.lean, `MultiplicativeShiftSum.newton_girard_range`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.RootMultiset {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR renaming (Carrier to R)
open import Algebra.NewtonGirard CR
open import Algebra.NewtonRecovery CR
open import Algebra.Properties.Ring ring using (-1*x≈-x)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Binary.Permutation.Setoid setoid using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-prep; prep)
open import Data.List.Relation.Binary.Permutation.Setoid.Properties setoid using (↭-shift)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Base using () renaming (_+_ to _+ℕ_)
open import Data.Nat.Properties using (suc-injective; ≤-trans; ≤-refl; n≤1+n; +-suc; ≤-reflexive)
open import Data.Nat.Properties using () renaming (+-identityʳ to +ℕ-identityʳ)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
open import Tactic.RingSolver.NonReflective (fromCommutativeRing CR (λ _ → nothing))

NoZeroDivisors : Set (c ⊔ ℓ)
NoZeroDivisors = ∀ {a b} → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#

------------------------------------------------------------------------
-- Multiplication by (t + y) on coefficient sequences, and the polynomial ∏(t − xᵢ)

lin : R → Seq → Seq
lin y f zero = y * f 0
lin y f (suc n) = f n + y * f (suc n)

unit : Seq
unit zero = 1#
unit (suc _) = 0#

Pm : List R → Seq
Pm [] = unit
Pm (x ∷ xs) = lin (- x) (Pm xs)

Bounded : ℕ → Seq → Set ℓ
Bounded d f = ∀ j → d < j → f j ≈ 0#

lin-bound : ∀ {d f} y → Bounded d f → Bounded (suc d) (lin y f)
lin-bound y hf zero ()
lin-bound y hf (suc n) (s≤s d<n) =
  trans (+-cong (hf n d<n) (trans (*-congˡ (hf (suc n) (s≤s (≤-trans (n≤1+n _) d<n)))) (zeroʳ y))) (+-identityˡ 0#)

Pm-bound : ∀ xs → Bounded (length xs) (Pm xs)
Pm-bound [] zero ()
Pm-bound [] (suc j) _ = refl
Pm-bound (x ∷ xs) = lin-bound (- x) (Pm-bound xs)

e-bound : ∀ xs k → length xs < k → e xs k ≈ 0#
e-bound [] (suc k) _ = refl
e-bound (x ∷ xs) (suc k) (s≤s l<k) =
  trans (+-cong (e-bound xs (suc k) (≤-trans l<k (n≤1+n k)))
                (trans (*-congˡ (e-bound xs k l<k)) (zeroʳ x))) (+-identityˡ 0#)

-- Coefficients of ∏(t − xᵢ) are (−1)ᵏ e_k, indexed by j + k = |xs|.
Pm-coeff : ∀ xs j k → j +ℕ k P.≡ length xs → Pm xs j ≈ pw (- 1#) k * e xs k
Pm-coeff [] zero zero P.refl = sym (*-identityˡ 1#)
Pm-coeff (x ∷ xs) zero .(suc (length xs)) P.refl = begin
  (- x) * Pm xs 0
    ≈⟨ *-congˡ (Pm-coeff xs 0 (length xs) P.refl) ⟩
  (- x) * (a * E)
    ≈⟨ *-congʳ (sym (-1*x≈-x x)) ⟩
  (m * x) * (a * E)
    ≈⟨ solve 4 (λ m x a E → ((m ⊗ x) ⊗ (a ⊗ E)) ⊜ ((m ⊗ a) ⊗ (x ⊗ E))) refl m x a E ⟩
  (m * a) * (x * E)
    ≈⟨ *-congˡ (sym (trans (+-congʳ (e-bound xs (suc (length xs)) ≤-refl)) (+-identityˡ _))) ⟩
  (m * a) * (e xs (suc (length xs)) + x * E) ∎
  where m = - 1#
        a = pw m (length xs)
        E = e xs (length xs)
Pm-coeff (x ∷ xs) (suc j) zero eq = begin
  Pm xs j + (- x) * Pm xs (suc j)
    ≈⟨ +-cong (Pm-coeff xs j 0 j+0≡L) (trans (*-congˡ bnd) (zeroʳ _)) ⟩
  pw m 0 * e xs 0 + 0#
    ≈⟨ +-identityʳ _ ⟩
  pw m 0 * e xs 0
    ≈⟨ *-congˡ (sym (trans (+-congˡ (zeroʳ x)) (+-identityʳ _))) ⟩
  pw m 0 * (e xs 0 + x * 0#) ∎
  where m = - 1#
        j+0≡L = suc-injective eq
        bnd = Pm-bound xs (suc j)
          (P.subst (λ n → suc n ≤ suc j) j+0≡L (s≤s (≤-reflexive (+ℕ-identityʳ j))))
Pm-coeff (x ∷ xs) (suc j) (suc k) eq = begin
  Pm xs j + (- x) * Pm xs (suc j)
    ≈⟨ +-cong (Pm-coeff xs j (suc k) (suc-injective eq))
              (*-congˡ (Pm-coeff xs (suc j) k (P.trans (P.sym (+-suc j k)) (suc-injective eq)))) ⟩
  (m * a) * F + (- x) * (a * E)
    ≈⟨ +-congˡ (*-congʳ (sym (-1*x≈-x x))) ⟩
  (m * a) * F + (m * x) * (a * E)
    ≈⟨ solve 5 (λ m a F x E → ((m ⊗ a) ⊗ F ⊕ (m ⊗ x) ⊗ (a ⊗ E)) ⊜ ((m ⊗ a) ⊗ (F ⊕ x ⊗ E))) refl m a F x E ⟩
  (m * a) * (F + x * E) ∎
  where m = - 1#
        a = pw m k
        F = e xs (suc k)
        E = e xs k

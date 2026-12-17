{-# OPTIONS --safe --without-K #-}
-- The grading involution of a graded coordinate module: σ = diag((−1)^{δ i}).
--
-- `sgn a = (−1)^a` for a ∈ ℤ, with `sgn-suc`, `sgn-pred`: sgn (a ± 1) = − sgn a, and `sgn²`: sgn a · sgn a = 1.
-- `σ-anti`: a linear map with shift suc or pred (degree ±1) anticommutes with σ entrywise:
-- σ(i) F(i, j) = − F(i, j) σ(j). With `σσ` this gives the first-factor hypotheses of `Algebra.TensorContraction`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.GradingSign {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ) renaming (suc to sucℕ; zero to zeroℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; pred) renaming (suc to sucℤ)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Properties.Ring ring using (-‿involutive; -‿distribˡ-*; -‿distribʳ-*)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_)
open import Algebra.Graded R using (Deg; Homog; Supp)
open import Algebra.LinearMap R using (e; matrixOf)
open import Algebra.MatrixContraction R using (V)
open import Matrix.Base semiring using (I)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using () renaming (zero to f0; suc to fs)
open import Relation.Nullary using (¬_)

sgnℕ : ℕ → Carrier
sgnℕ zeroℕ = 1#
sgnℕ (sucℕ n) = - sgnℕ n

sgn : ℤ → Carrier
sgn (+ n) = sgnℕ n
sgn -[1+ n ] = sgnℕ (sucℕ n)

sgn-suc : ∀ a → sgn (sucℤ a) ≈ - sgn a
sgn-suc (+ n) = refl
sgn-suc -[1+ zeroℕ ] = sym (-‿involutive 1#)
sgn-suc -[1+ sucℕ n ] = sym (-‿involutive _)

sgn-pred : ∀ a → sgn (pred a) ≈ - sgn a
sgn-pred a = trans (sym (-‿involutive _)) (-‿cong (trans (sym (sgn-suc (pred a))) (P.subst (λ z → sgn z ≈ sgn a) (P.sym (ℤP.suc-pred a)) refl)))

sgnℕ² : ∀ n → sgnℕ n * sgnℕ n ≈ 1#
sgnℕ² zeroℕ = *-identityˡ 1#
sgnℕ² (sucℕ n) = trans (sym (-‿distribˡ-* _ _)) (trans (-‿cong (sym (-‿distribʳ-* _ _))) (trans (-‿involutive _) (sgnℕ² n)))

sgn² : ∀ a → sgn a * sgn a ≈ 1#
sgn² (+ n) = sgnℕ² n
sgn² -[1+ n ] = sgnℕ² (sucℕ n)

-- Entrywise anticommutation for maps of degree ±1.
-- The standard basis vector eⱼ is supported in degree δ j.
private
  I-off : ∀ {m} (i j : Fin m) → ¬ i P.≡ j → I i j ≈ 0#
  I-off f0 f0 ne = ⊥-elim (ne P.refl)
  I-off f0 (fs j) ne = refl
  I-off (fs i) f0 ne = refl
  I-off (fs i) (fs j) ne = I-off i j (λ e′ → ne (P.cong fs e′))

e-supp : ∀ {n} (δ : Deg n) j → Supp δ (δ j) (e j)
e-supp δ j i ne = I-off i j (λ e′ → ne (P.cong δ e′))

-- Entrywise anticommutation for maps whose shift flips the sign.
σ-anti : ∀ {m n} (δ : Deg m) (δ′ : Deg n) (s : ℤ → ℤ) → (∀ a → sgn (s a) ≈ - sgn a) →
  (f : AddMap (V m) (V n)) → Homog δ δ′ s f →
  ∀ i j → sgn (δ′ i) * matrixOf f i j ≈ - (matrixOf f i j * sgn (δ j))
σ-anti δ δ′ s flip f hf i j with δ′ i ℤP.≟ s (δ j)
... | yes eq = trans (*-congʳ (P.subst (λ z → sgn z ≈ - sgn (δ j)) (P.sym eq) (flip (δ j))))
                 (trans (sym (-‿distribˡ-* _ _)) (-‿cong (*-comm _ _)))
... | no ne = trans (*-congˡ z) (trans (zeroʳ _) (sym (trans (-‿cong (trans (*-congʳ z) (zeroˡ _))) (Algebra.Properties.Ring.-0#≈0# ring))))
  where
  import Algebra.Properties.Ring
  z : matrixOf f i j ≈ 0#
  z = hf (δ j) (e j) (e-supp δ j) i ne

-- The sign matrix Σ = diag(sgn (δ j)) and its products.
open import Matrix.Base semiring using (Matrix; _·_; _≋_; delta-left; delta-right)
open import Matrix.KroneckerRing R using (_⊞_)
open import Algebra.Properties.Semiring.Sum semiring using (sum-cong-≋)
open import Data.Fin.Properties using () renaming (_≟_ to _≟F_)

Σ : ∀ {n} → Deg n → Matrix n n
Σ δ i j = I i j * sgn (δ j)

module _ {n} (δ : Deg n) where
  Σ-left : ∀ {k} (M : Matrix n k) i j → (Σ δ · M) i j ≈ sgn (δ i) * M i j
  Σ-left M i j = trans (sum-cong-≋ {n} (λ l → *-assoc (I i l) _ _)) (delta-left i (λ l → sgn (δ l) * M l j))

  Σ-right : ∀ {k} (M : Matrix k n) i j → (M · Σ δ) i j ≈ M i j * sgn (δ j)
  Σ-right M i j = trans (sum-cong-≋ {n} (λ l → trans (sym (*-assoc _ _ _)) (trans (*-assoc (M i l) _ _)
                    (trans (*-congˡ (*-comm _ _)) (sym (*-assoc _ _ _))))))
                  (delta-right j (λ l → M i l * sgn (δ j)))

  ΣΣ : (Σ δ · Σ δ) ≋ I
  ΣΣ i j = trans (Σ-left (Σ δ) i j) (trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (trans (*-assoc _ _ _) (anti i j))))
    where
    anti : ∀ i j → I i j * (sgn (δ i) * sgn (δ j)) ≈ I i j
    anti i j with i ≟F j
    ... | yes P.refl = trans (*-congˡ (sgn² (δ i))) (*-identityʳ _)
    ... | no ne = trans (*-congʳ (I-off i j ne)) (trans (zeroˡ _) (sym (I-off i j ne)))

-- A map of degree ±1 anticommutes with Σ: Σ F + F Σ = 0.
Σ-anti : ∀ {n} (δ : Deg n) (s : ℤ → ℤ) → (∀ a → sgn (s a) ≈ - sgn a) → (f : AddMap (V n) (V n)) → Homog δ δ s f →
  ((Σ δ · matrixOf f) ⊞ (matrixOf f · Σ δ)) ≋ (λ _ _ → 0#)
Σ-anti δ s flip f hf i j = trans (+-cong (Σ-left δ (matrixOf f) i j) (Σ-right δ (matrixOf f) i j))
  (trans (+-congʳ (σ-anti δ δ s flip f hf i j)) (-‿inverseˡ _))

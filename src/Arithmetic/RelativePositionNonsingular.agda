{-# OPTIONS --safe --without-K #-}
-- The relative-position triangle for nonsingular integer matrices.
--
-- `Arithmetic.RelativePositionMatrixBridge.triangle-matrices` assumes full rank and additive degree.
-- For square A, B with det A, det B ≠ 0 both hold for the Smith forms `smith A`, `smith B`, `smith (A·B)`:
--   `full-rank`  the Smith diagonal has n nonzero pivots: a vanishing diagonal entry makes
--                det A = ±∏ dᵢ (`Arithmetic.SmithDeterminant.det-smith`) vanish;
--   `degree`     v_p(det A) = Σᵢ v_p(dᵢ) (`Arithmetic.SmithValuation.valuation-det`) equals the sum of
--                the p-adic profile, because dᵢ is the i-th pivot (`diag-entry`);
--   `deg-mul`    v_p(det AB) = v_p(det A) + v_p(det B) from det-mul and `NumberTheory.Valuation.valuation-mul`.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RelativePositionNonsingular (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length; map; foldr; reverse)
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-mul; ∏)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; normal; smith)
open import Arithmetic.Majorization using (T)
open import Arithmetic.RelativePositionTriangle using (Triangle)
open import Arithmetic.SmithPAdic q using (pivots; profile; v)
open import Arithmetic.SmithDeterminant using (diag; det-smith)
open import Arithmetic.DeterminantBudget using (sumN)
import Arithmetic.SmithValuation q pp as SV
open import Arithmetic.RelativePositionMatrixBridge q pp using (prof; triangle-matrices)
import NumberTheory.Valuation q as NV

------------------------------------------------------------------------
-- Entries of a Smith matrix on the diagonal

-- The k-th pivot factor, or 0 past the last pivot.
ent : List ℕ → ℕ → ℤ
ent [] k = + 0
ent (d ∷ ds) zero = + suc d
ent (d ∷ ds) (suc k) = ent ds k

-- The k-th pivot d.
E : List ℕ → ℕ → ℕ
E [] k = 0
E (d ∷ ds) zero = d
E (d ∷ ds) (suc k) = E ds k

diag-entry : ∀ {m n} {D : Matrix m n} (s : Smith D) (i : Fin m) (j : Fin n) → toℕ i ≡ toℕ j →
  D i j ≡ ent (pivots s) (toℕ i)
diag-entry (no-rows _) () j e
diag-entry (no-cols _) i () e
diag-entry (zeros _ z) i j e = z i j
diag-entry (pivot d D eq dv s) Fin.zero Fin.zero e = eq Fin.zero Fin.zero
diag-entry (pivot d D eq dv s) Fin.zero (Fin.suc j) ()
diag-entry (pivot d D eq dv s) (Fin.suc i) Fin.zero ()
diag-entry (pivot d D eq dv s) (Fin.suc i) (Fin.suc j) e =
  PE.trans (eq (Fin.suc i) (Fin.suc j)) (diag-entry s i j (NP.suc-injective e))

ent-beyond : ∀ ds k → length ds ≤ₙ k → ent ds k ≡ + 0
ent-beyond [] k h = refl
ent-beyond (d ∷ ds) (suc k) (s≤s h) = ent-beyond ds k h

ent-within : ∀ ds k → k <ₙ length ds → ent ds k ≡ + suc (E ds k)
ent-within (d ∷ ds) zero h = refl
ent-within (d ∷ ds) (suc k) (s≤s h) = ent-within ds k h

length-≤ : ∀ {m n} {D : Matrix m n} (s : Smith D) → length (pivots s) ≤ₙ m
length-≤ (no-rows _) = z≤n
length-≤ (no-cols _) = z≤n
length-≤ (zeros _ _) = z≤n
length-≤ (pivot d D _ _ s) = s≤s (length-≤ s)

------------------------------------------------------------------------
-- Full rank

∏-zero : ∀ {n} (f : Fin n → ℤ) i → f i ≡ + 0 → ∏ f ≡ + 0
∏-zero f Fin.zero e = PE.trans (PE.cong (λ z → z ℤ.* ∏ (λ j → f (Fin.suc j))) e) (ZP.*-zeroˡ (∏ (λ j → f (Fin.suc j))))
∏-zero f (Fin.suc i) e = PE.trans (PE.cong (λ z → f Fin.zero ℤ.* z) (∏-zero (λ j → f (Fin.suc j)) i e)) (ZP.*-zeroʳ (f Fin.zero))

private
  rank-from : ∀ {n} (A : Matrix n n) → length (pivots (normal (smith A))) <ₙ n → det A ≡ + 0
  rank-from {n} A lt = go (det-smith A)
    where
    ds = pivots (normal (smith A))
    i : Fin n
    i = fromℕ< lt
    d≡0 : diag A i ≡ + 0
    d≡0 = PE.trans (diag-entry (normal (smith A)) i i refl)
            (ent-beyond ds (toℕ i) (NP.≤-reflexive (PE.sym (FP.toℕ-fromℕ< lt))))
    z : ∏ (diag A) ≡ + 0
    z = ∏-zero (diag A) i d≡0
    go : det A ≡ ∏ (diag A) ⊎ det A ≡ ℤ.- ∏ (diag A) → det A ≡ + 0
    go (inj₁ e) = PE.trans e z
    go (inj₂ e) = PE.trans e (PE.cong ℤ.-_ z)

full-rank : ∀ {n} (A : Matrix n n) → det A ≢ + 0 → length (pivots (normal (smith A))) ≡ n
full-rank {n} A nz with NP.<-cmp (length (pivots (normal (smith A)))) n
... | Relation.Binary.tri< lt _ _ = ⊥-elim (nz (rank-from A lt))
... | Relation.Binary.tri≈ _ e _ = e
... | Relation.Binary.tri> _ _ gt = ⊥-elim (NP.<⇒≱ gt (length-≤ (normal (smith A))))

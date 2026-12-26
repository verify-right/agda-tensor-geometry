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

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_; _+_ to _+ₙ_)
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
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum-cong-≋)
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

------------------------------------------------------------------------
-- Degree

private
  nz-abs : ∀ {x} → x ≢ + 0 → ℕ.NonZero ℤ.∣ x ∣
  nz-abs x≢0 = ℕ.≢-nonZero (λ e → x≢0 (ZP.∣i∣≡0⇒i≡0 e))

  -- Factorization exponents depend only on the number.
  exp-eq : ∀ {a b} → a ≡ b → (F : NV.Factorization a) {{nb : ℕ.NonZero b}} → NV.exponent F ≡ NV.valuation b
  exp-eq refl F = NV.exponent-unique F (NV.factorize _)

  sumE : ∀ ds → sumN {length ds} (λ i → v (E ds (toℕ i))) ≡ foldr _+ₙ_ 0 (map v ds)
  sumE [] = refl
  sumE (d ∷ ds) = PE.cong (v d ℕ.+_) (sumE ds)

  sumE′ : ∀ ds m → length ds ≡ m → sumN {m} (λ i → v (E ds (toℕ i))) ≡ foldr _+ₙ_ 0 (map v ds)
  sumE′ ds m refl = sumE ds

  T-map : ∀ ps → T (map +_ ps) ≡ + foldr _+ₙ_ 0 ps
  T-map [] = refl
  T-map (p ∷ ps) = PE.trans (PE.cong (λ z → (+ p) + z) (T-map ps)) (PE.sym (ZP.pos-+ p _))

  T-prof : ∀ {m n} {A : Matrix m n} (s : Smith A) → T (prof s) ≡ + foldr _+ₙ_ 0 (map v (pivots s))
  T-prof s = T-map (map v (pivots s))

-- v_p(det A) is the sum of the p-adic profile of the Smith form of A.
degree-one : ∀ {n} (A : Matrix n n) (nz : det A ≢ + 0) →
  + NV.valuation ℤ.∣ det A ∣ {{nz-abs nz}} ≡ T (prof (normal (smith A)))
degree-one {n} A nz = PE.trans (PE.cong +_ chain) (PE.sym (T-prof s))
  where
  s = normal (smith A)
  ds = pivots s
  F : ∀ i → NV.Factorization ℤ.∣ diag A i ∣
  F = proj₁ (SV.valuation-det A nz)
  G : NV.Factorization ℤ.∣ det A ∣
  G = proj₁ (proj₂ (SV.valuation-det A nz))
  hn : length ds ≡ n
  hn = full-rank A nz
  entry : ∀ (i : Fin n) → ℤ.∣ diag A i ∣ ≡ suc (E ds (toℕ i))
  entry i = PE.trans (PE.cong ℤ.∣_∣ (PE.trans (diag-entry s i i refl) (ent-within ds (toℕ i) (PE.subst (toℕ i <ₙ_) (PE.sym hn) (FP.toℕ<n i))))) refl
  pointwise : ∀ i → NV.exponent (F i) ≡ v (E ds (toℕ i))
  pointwise i = exp-eq (entry i) (F i)
  sum-eq : sumN (λ i → NV.exponent (F i)) ≡ foldr _+ₙ_ 0 (map v ds)
  sum-eq = PE.trans (sum-cong-≋ {n} pointwise) (sumE′ ds n hn)
  chain : NV.valuation ℤ.∣ det A ∣ {{nz-abs nz}} ≡ foldr _+ₙ_ 0 (map v ds)
  chain = PE.trans (PE.sym (NV.exponent-unique G (NV.factorize ℤ.∣ det A ∣ {{nz-abs nz}})))
            (PE.trans (proj₂ (proj₂ (SV.valuation-det A nz))) sum-eq)

private
  val-eq : ∀ {a b} → a ≡ b → (na : ℕ.NonZero a) (nb : ℕ.NonZero b) → NV.valuation a {{na}} ≡ NV.valuation b {{nb}}
  val-eq refl na nb = refl

-- det AB ≠ 0.
det-mul-nz : ∀ {n} (A B : Matrix n n) → det A ≢ + 0 → det B ≢ + 0 → det (A · B) ≢ + 0
det-mul-nz A B nzA nzB e with ZP.i*j≡0⇒i≡0∨j≡0 (det A) (PE.trans (PE.sym (det-mul A B)) e)
... | inj₁ z = nzA z
... | inj₂ z = nzB z

-- v_p(det AB) = v_p(det A) + v_p(det B), so the profile degrees add.
deg-mul : ∀ {n} (A B : Matrix n n) (nzA : det A ≢ + 0) (nzB : det B ≢ + 0) →
  T (prof (normal (smith (A · B)))) ≡ T (prof (normal (smith A))) + T (prof (normal (smith B)))
deg-mul A B nzA nzB =
  PE.trans (PE.sym (degree-one (A · B) nzC))
    (PE.trans (PE.cong +_ vC) (PE.trans (ZP.pos-+ (NV.valuation ℤ.∣ det A ∣ {{nz-abs nzA}}) (NV.valuation ℤ.∣ det B ∣ {{nz-abs nzB}}))
      (PE.cong₂ _+_ (degree-one A nzA) (degree-one B nzB))))
  where
  nzC : det (A · B) ≢ + 0
  nzC = det-mul-nz A B nzA nzB
  abs≡ : ℤ.∣ det (A · B) ∣ ≡ ℤ.∣ det A ∣ ℕ.* ℤ.∣ det B ∣
  abs≡ = PE.trans (PE.cong ℤ.∣_∣ (det-mul A B)) (ZP.abs-* (det A) (det B))
  nzP : ℕ.NonZero (ℤ.∣ det A ∣ ℕ.* ℤ.∣ det B ∣)
  nzP = NP.m*n≢0 ℤ.∣ det A ∣ ℤ.∣ det B ∣ {{nz-abs nzA}} {{nz-abs nzB}}
  vC : NV.valuation ℤ.∣ det (A · B) ∣ {{nz-abs nzC}} ≡ NV.valuation ℤ.∣ det A ∣ {{nz-abs nzA}} +ₙ NV.valuation ℤ.∣ det B ∣ {{nz-abs nzB}}
  vC = PE.trans (val-eq abs≡ (nz-abs nzC) nzP) (NV.valuation-mul pp ℤ.∣ det A ∣ ℤ.∣ det B ∣ {{nz-abs nzA}} {{nz-abs nzB}})

-- Triangle certificate for nonsingular integer matrices: the decreasing p-adic types of A, B and AB.
triangle-nonsingular : ∀ {n} (A B : Matrix n n) → det A ≢ + 0 → det B ≢ + 0 →
  Triangle (reverse (prof (normal (smith A)))) (reverse (prof (normal (smith B)))) (reverse (prof (normal (smith (A · B)))))
triangle-nonsingular A B nzA nzB =
  triangle-matrices (smith A) (smith B) (smith (A · B))
    (full-rank A nzA) (full-rank B nzB) (full-rank (A · B) (det-mul-nz A B nzA nzB)) (deg-mul A B nzA nzB)

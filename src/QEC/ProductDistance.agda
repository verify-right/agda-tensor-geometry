{-# OPTIONS --safe --without-K #-}
-- Distance lower bound for single-sector homological products in characteristic two.
--
-- Let d₁ on Rᵃ and d₂ on Rᵇ be linear and square-zero over a discrete field with 1 + 1 = 0, and ∂ = d₁ ⊗ 1 + 1 ⊗ d₂
-- (`Algebra.Char2Kunneth`). If every nontrivial cycle of d₁ has weight ≥ d, then every nontrivial cycle of ∂ has weight
-- ≥ d (`product-distance`). Proof: a nontrivial product cycle v has π v ≠ 0 for the Künneth projection π = π₁ ⊗ π₂
-- (`SpecialContraction.π-detects`); pick a coordinate (i, k) with (π v)(i, k) ≠ 0. Contracting v with row k of π₂ gives
-- w = Σ_b π₂ k b · v(·, b), a cycle of d₁ (`Algebra.KroneckerApply.contract-cycle`, π₂ d₂ = 0) with (π₁ w)ᵢ ≠ 0, so not a
-- boundary, and wt w ≤ wt v. This is the projection argument of Bravyi–Hastings (homological product codes),
-- with the dual witness built from the Künneth contraction.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ)
module QEC.ProductDistance {c ℓ} (R : CommutativeRing c ℓ)
  (_≟0 : ∀ a → Dec (CommutativeRing._≈_ R a (CommutativeRing.0# R)))
  (inverse : ∀ a → ¬ CommutativeRing._≈_ R a (CommutativeRing.0# R) →
             Σ[ b ∈ CommutativeRing.Carrier R ] CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.1# R))
  (char2 : CommutativeRing._≈_ R (CommutativeRing._+_ R (CommutativeRing.1# R) (CommutativeRing.1# R)) (CommutativeRing.0# R))
  (a b : ℕ) where

open CommutativeRing R hiding (_*_)
open CommutativeRing R using () renaming (_*_ to _·_)
open import Data.Nat.Base using (_*_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; combine; quotient; remainder)
open import Data.Fin.Properties using (any?; combine-remQuot)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction)
import Algebra.SpecialContraction as SC
open import Algebra.MatrixContraction R using (V; act)
open import Algebra.LinearMap R using (Linear; matrixOf; act-matrixOf; LinearContraction)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Matrix.Base semiring using (sum-zero)
open import Lattice.IndicatorSum using (sumI; sumI-mono; sumI-≤; sumI-point; sumI-cong; sumI-prod)
open import Algebra.KroneckerApply R using (kron-apply; contract-cycle)

-- Hamming weight over R.
wt : ∀ {n} → (Fin n → Carrier) → ℕ
wt v = sumI (λ i → ¬? (v i ≟0)) (λ _ → 1)

-- Contracting along the second factor does not increase weight.
private
  row-nz : ∀ {n r} (v : Fin (n * r) → Carrier) (i : Fin n) → Set _
  row-nz {n} {r} v i = Σ[ k ∈ Fin r ] ¬ (v (combine {n} {r} i k) ≈ 0#)

  row-nz? : ∀ {n r} (v : Fin (n * r) → Carrier) i → Dec (row-nz {n} {r} v i)
  row-nz? {n} {r} v i = any? (λ k → ¬? (v (combine {n} {r} i k) ≟0))

  dec-zero : ∀ x → ¬ ¬ (x ≈ 0#) → x ≈ 0#
  dec-zero x nn with x ≟0
  ... | yes z = z
  ... | no nz = ⊥-elim (nn nz)

weight-contract : ∀ {n r} (v : Fin (n * r) → Carrier) (cv : Fin r → Carrier) →
  wt (λ i → sum {r} (λ k → cv k · v (combine {n} {r} i k))) ≤ wt v
weight-contract {n} {r} v cv =
  ℕP.≤-trans (sumI-mono (λ i → ¬? (w i ≟0)) (row-nz? {n} {r} v) (λ _ → 1) nz-row)
  (ℕP.≤-trans (sumI-≤ (row-nz? {n} {r} v) (λ _ → 1) (λ i → sumI (λ k → ¬? (v (combine {n} {r} i k) ≟0)) (λ _ → 1))
                 (λ i (k , nz) → sumI-point (λ k′ → ¬? (v (combine {n} {r} i k′) ≟0)) (λ _ → 1) k nz))
  (ℕP.≤-trans (sumI-mono (row-nz? {n} {r} v) (λ _ → yes tt) (λ i → sumI (λ k → ¬? (v (combine {n} {r} i k) ≟0)) (λ _ → 1)) (λ _ _ → tt))
              (ℕP.≤-reflexive (P.sym count-eq))))
  where
  w : Fin n → Carrier
  w i = sum {r} (λ k → cv k · v (combine {n} {r} i k))
  nz-row : ∀ i → ¬ (w i ≈ 0#) → row-nz {n} {r} v i
  nz-row i nz with row-nz? {n} {r} v i
  ... | yes rz = rz
  ... | no none = ⊥-elim (nz (trans (sum-cong-≋ {r} (λ k → trans (*-congˡ (dec-zero (v (combine {n} {r} i k)) (λ ne → none (k , ne)))) (zeroʳ _))) (sum-zero r)))
  count-eq : wt v P.≡ sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → sumI (λ k → ¬? (v (combine {n} {r} i k) ≟0)) (λ _ → 1))
  count-eq = P.trans (sumI-cong (λ x → ¬? (v x ≟0)) (λ x → ¬? (v (combine {n} {r} (quotient {n} r x) (remainder {n} r x)) ≟0)) (λ _ → 1)
                        (λ x nz z → nz (trans (reflexive (P.cong v (P.sym (combine-remQuot {n} r x)))) z))
                        (λ x nz z → nz (trans (reflexive (P.cong v (combine-remQuot {n} r x))) z)))
               (sumI-prod n r (λ i k → ¬? (v (combine {n} {r} i k) ≟0)))

module Bound (d₁ : AddMap (V a) (V a)) (l₁ : Linear d₁) (dd₁ : ∀ x i → (d₁ ⟨$⟩ (d₁ ⟨$⟩ x)) i ≈ 0#)
             (d₂ : AddMap (V b) (V b)) (l₂ : Linear d₂) (dd₂ : ∀ x i → (d₂ ⟨$⟩ (d₂ ⟨$⟩ x)) i ≈ 0#) where
  open import Algebra.Char2Kunneth R _≟0 inverse char2 a b using (module Product)
  open Product d₁ l₁ dd₁ d₂ l₂ dd₂
  open import Algebra.RecursiveCancellation R _≟0 inverse using (Reduced)
  private
    K₁ = Reduced.contraction r₁
    module KK₁ = SpecialContraction K₁
    module LL₁ = LinearContraction (Reduced.linear r₁)
    module H = SC.Homology contraction (λ y i → vanish y i)

  NT₁ : (Fin a → Carrier) → Set _
  NT₁ v = (∀ i → (d₁ ⟨$⟩ v) i ≈ 0#) × ¬ (Σ[ u ∈ (Fin a → Carrier) ] (∀ i → v i ≈ (d₁ ⟨$⟩ u) i))

  NT : (Fin (a * b) → Carrier) → Set _
  NT v = (∀ x → (act dT ⟨$⟩ v) x ≈ 0#) × ¬ (Σ[ u ∈ (Fin (a * b) → Carrier) ] (∀ x → v x ≈ (act dT ⟨$⟩ u) x))

  product-distance : ∀ (dist : ℕ) → (∀ v → NT₁ v → dist ≤ wt v) → ∀ v → NT v → dist ≤ wt v
  product-distance dist bound₁ v (cyc , nb) with any? (λ x → ¬? ((act π ⟨$⟩ v) x ≟0))
  ... | no none = ⊥-elim (nb (SpecialContraction.h contraction ⟨$⟩ v ,
        H.π-detects v cyc (λ x → dec-zero ((act π ⟨$⟩ v) x) (λ ne → none (x , ne)))))
  ... | yes (x , nz) = ℕP.≤-trans (bound₁ w (w-cycle , w-not-boundary)) (weight-contract {a} {b} v (λ k′ → C₂.Π k k′))
    where
    m₁ = Reduced.m r₁
    m₂ = Reduced.m r₂
    i = quotient {m₁} m₂ x
    k = remainder {m₁} m₂ x
    w : Fin a → Carrier
    w a′ = sum {b} (λ k′ → C₂.Π k k′ · v (combine {a} {b} a′ k′))
    x≡ : combine {m₁} {m₂} i k P.≡ x
    x≡ = combine-remQuot {m₁} m₂ x
    πv-at : (act π ⟨$⟩ v) x ≈ sum {a} (λ a′ → C₁.Π i a′ · w a′)
    πv-at = P.subst (λ y → (act π ⟨$⟩ v) y ≈ sum {a} (λ a′ → C₁.Π i a′ · w a′)) x≡ (kron-apply C₁.Π C₂.Π v i k)
    w-cycle : ∀ a′ → (d₁ ⟨$⟩ w) a′ ≈ 0#
    w-cycle a′ = trans (sym (act-matrixOf d₁ l₁ w a′))
      (contract-cycle C₁.D C₂.D C₂.Π v (C₂.ΠD (Reduced.vanish r₂)) cyc k a′)
    w-not-boundary : ¬ (Σ[ u ∈ (Fin a → Carrier) ] (∀ a′ → w a′ ≈ (d₁ ⟨$⟩ u) a′))
    w-not-boundary (u , wu) = nz (trans πv-at (trans (act-matrixOf KK₁.π LL₁.π-lin w i)
      (trans (AddMap.cong KK₁.π wu i) (trans (KK₁.π-d u i) (Reduced.vanish r₁ (KK₁.π ⟨$⟩ u) i)))))

------------------------------------------------------------------------
-- Upper bound: x ⊗ y for nontrivial cycles x, y of the factors is a nontrivial product cycle of weight wt x · wt y,
-- so d ≤ d₁ d₂ (`product-upper`).

private
  open import Relation.Binary.PropositionalEquality using (cong₂)
  open import Data.Fin.Properties using (remQuot-combine)
  quot-comb : ∀ {k} t (i : Fin k) (j : Fin t) → quotient {k} t (combine i j) P.≡ i
  quot-comb t i j = P.cong proj₁ (remQuot-combine i j)
  rem-comb : ∀ {k} t (i : Fin k) (j : Fin t) → remainder {k} t (combine i j) P.≡ j
  rem-comb t i j = P.cong proj₂ (remQuot-combine i j)

  -- In a field a product of nonzero elements is nonzero.
  mul-nz : ∀ x y → ¬ (x ≈ 0#) → ¬ (y ≈ 0#) → ¬ (x · y ≈ 0#)
  mul-nz x y nx ny e = ny (trans (sym (*-identityˡ y)) (trans (*-congʳ (sym (trans (*-comm _ _) (proj₂ (inverse x nx)))))
    (trans (*-assoc _ _ _) (trans (*-congˡ e) (zeroʳ _)))))

-- The outer product of two vectors, as a vector on pairs.
outer : ∀ {n r} → (Fin n → Carrier) → (Fin r → Carrier) → Fin (n * r) → Carrier
outer {n} {r} x y z = x (quotient {n} r z) · y (remainder {n} r z)

outer-at : ∀ {n r} (x : Fin n → Carrier) (y : Fin r → Carrier) i k → outer x y (combine {n} {r} i k) ≈ x i · y k
outer-at {n} {r} x y i k = reflexive (cong₂ (λ u w → x u · y w) (quot-comb r i k) (rem-comb r i k))

-- Weight of an outer product.
private
  open import Lattice.IndicatorSum using (sumI-empty)
  open import Data.Nat.Base using () renaming (_+_ to _+ℕ_; zero to nz; suc to ns)
  import Data.Fin.Base as FB

  row-wt : ∀ {r} (xi : Carrier) (y : Fin r → Carrier) → ¬ (xi ≈ 0#) → sumI (λ k → ¬? ((xi · y k) ≟0)) (λ _ → 1) P.≡ wt y
  row-wt xi y nxi = sumI-cong _ _ (λ _ → 1) (λ k nzp yz → nzp (trans (*-congˡ yz) (zeroʳ xi))) (λ k ny → mul-nz xi (y k) nxi ny)

  row-zero : ∀ {r} (xi : Carrier) (y : Fin r → Carrier) → xi ≈ 0# → sumI (λ k → ¬? ((xi · y k) ≟0)) (λ _ → 1) P.≡ 0
  row-zero {r} xi y z = sumI-empty {n = r} (λ k → ¬? ((xi · y k) ≟0)) (λ _ → 1) (λ k nzp → nzp (trans (*-congʳ z) (zeroˡ (y k))))

  rows : ∀ {n r} (x : Fin n → Carrier) (y : Fin r → Carrier) →
    sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → sumI (λ k → ¬? ((x i · y k) ≟0)) (λ _ → 1)) P.≡ wt x * wt y
  rows {nz} x y = P.refl
  rows {ns n} x y with x FB.zero ≟0
  ... | yes z = P.trans (P.cong (_+ℕ sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → sumI (λ k → ¬? ((x (FB.suc i) · y k) ≟0)) (λ _ → 1))) (row-zero (x FB.zero) y z)) (rows (λ i → x (FB.suc i)) y)
  ... | no nx = P.trans (P.cong₂ _+ℕ_ (row-wt (x FB.zero) y nx) (rows (λ i → x (FB.suc i)) y)) P.refl

outer-wt : ∀ {n r} (x : Fin n → Carrier) (y : Fin r → Carrier) → wt (outer x y) P.≡ wt x * wt y
outer-wt {n} {r} x y =
  P.trans (sumI-cong (λ z → ¬? (outer x y z ≟0)) (λ z → ¬? ((x (quotient {n} r z) · y (remainder {n} r z)) ≟0)) (λ _ → 1) (λ _ p → p) (λ _ p → p))
  (P.trans (sumI-prod n r (λ i k → ¬? ((x i · y k) ≟0))) (rows x y))

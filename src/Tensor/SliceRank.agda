{-# OPTIONS --safe --without-K #-}
-- Slice rank of a 3-tensor over a semiring, on finite index sets.
--
-- A slice is a tensor of one of three forms f(x)·g(y,z), f(y)·g(x,z) or f(z)·g(x,y).
-- `SliceRank≤ T r` says that T is a sum of r slices; the slice rank is the least such r.
-- Definition: T. Tao, "A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset
-- bound" (2016) and Tao–Sawin, "Notes on the slice rank of tensors" (2016), both on
-- https://terrytao.wordpress.com .
--
-- Proved here over any semiring (no field needed):
--   `restrict-slice`   restriction along coordinate maps does not increase slice rank;
--   `slice≤ˣ`, `slice≤ʸ`, `slice≤ᶻ`   slice rank ≤ each dimension;
--   `diagonal≤`        the diagonal tensor of size d has slice rank ≤ d.
-- The lower bound srk(Δ_d) ≥ d needs a field and is not proved here.
open import Algebra.Bundles using (Semiring)
module Tensor.SliceRank {c ℓ} (R : Semiring c ℓ) where

open import Level using (_⊔_)
open import Function.Base using (_∘_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; map)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (refl to ≡-refl)
import Relation.Binary.Reasoning.Setoid as Reasoning
open Semiring R renaming (Carrier to C)
open Reasoning setoid

Tensor : ℕ → ℕ → ℕ → Set c
Tensor nx ny nz = Fin nx → Fin ny → Fin nz → C

data Slice (nx ny nz : ℕ) : Set c where
  sx : (Fin nx → C) → (Fin ny → Fin nz → C) → Slice nx ny nz
  sy : (Fin ny → C) → (Fin nx → Fin nz → C) → Slice nx ny nz
  sz : (Fin nz → C) → (Fin nx → Fin ny → C) → Slice nx ny nz

val : ∀ {nx ny nz} → Slice nx ny nz → Tensor nx ny nz
val (sx f g) x y z = f x * g y z
val (sy f g) x y z = f y * g x z
val (sz f g) x y z = f z * g x y

total : ∀ {nx ny nz r} → Vec (Slice nx ny nz) r → Tensor nx ny nz
total [] x y z = 0#
total (s ∷ ss) x y z = val s x y z + total ss x y z

SliceRank≤ : ∀ {nx ny nz} → Tensor nx ny nz → ℕ → Set (c ⊔ ℓ)
SliceRank≤ {nx} {ny} {nz} T r = Σ (Vec (Slice nx ny nz) r) λ ss → ∀ x y z → T x y z ≈ total ss x y z

-- The slice rank is r: T is a sum of r slices and not of fewer.
SliceRank : ∀ {nx ny nz} → Tensor nx ny nz → ℕ → Set (c ⊔ ℓ)
SliceRank T r = SliceRank≤ T r × (∀ s → SliceRank≤ T s → r ≤ s)

------------------------------------------------------------------------
-- The zero tensor

slice≤0 : ∀ {nx ny nz} {T : Tensor nx ny nz} → SliceRank≤ T 0 → ∀ x y z → T x y z ≈ 0#
slice≤0 ([] , e) = e

------------------------------------------------------------------------
-- Restriction along coordinate maps

restrict : ∀ {nx ny nz mx my mz} → (Fin mx → Fin nx) → (Fin my → Fin ny) → (Fin mz → Fin nz)
  → Tensor nx ny nz → Tensor mx my mz
restrict α β γ T x y z = T (α x) (β y) (γ z)

map-slice : ∀ {nx ny nz mx my mz} → (Fin mx → Fin nx) → (Fin my → Fin ny) → (Fin mz → Fin nz)
  → Slice nx ny nz → Slice mx my mz
map-slice α β γ (sx f g) = sx (f ∘ α) (λ y z → g (β y) (γ z))
map-slice α β γ (sy f g) = sy (f ∘ β) (λ x z → g (α x) (γ z))
map-slice α β γ (sz f g) = sz (f ∘ γ) (λ x y → g (α x) (β y))

val-map : ∀ {nx ny nz mx my mz} (α : Fin mx → Fin nx) (β : Fin my → Fin ny) (γ : Fin mz → Fin nz)
  (s : Slice nx ny nz) x y z → val (map-slice α β γ s) x y z ≡ val s (α x) (β y) (γ z)
val-map α β γ (sx f g) x y z = ≡-refl
val-map α β γ (sy f g) x y z = ≡-refl
val-map α β γ (sz f g) x y z = ≡-refl

total-map : ∀ {nx ny nz mx my mz r} (α : Fin mx → Fin nx) (β : Fin my → Fin ny) (γ : Fin mz → Fin nz)
  (ss : Vec (Slice nx ny nz) r) x y z
  → total (map (map-slice α β γ) ss) x y z ≈ total ss (α x) (β y) (γ z)
total-map α β γ [] x y z = refl
total-map α β γ (s ∷ ss) x y z =
  +-cong (reflexive (val-map α β γ s x y z)) (total-map α β γ ss x y z)

-- Restriction (in particular to sub-index-sets) does not increase slice rank.
restrict-slice : ∀ {nx ny nz mx my mz r} (α : Fin mx → Fin nx) (β : Fin my → Fin ny) (γ : Fin mz → Fin nz)
  {T : Tensor nx ny nz} → SliceRank≤ T r → SliceRank≤ (restrict α β γ T) r
restrict-slice α β γ (ss , e) =
  map (map-slice α β γ) ss , λ x y z → trans (e (α x) (β y) (γ z)) (sym (total-map α β γ ss x y z))

------------------------------------------------------------------------
-- Slice rank is at most each dimension

sumF : ∀ {n} → (Fin n → C) → C
sumF {zero} g = 0#
sumF {suc n} g = g fz + sumF (λ i → g (fs i))

total-tab : ∀ {nx ny nz n} (h : Fin n → Slice nx ny nz) x y z
  → total (tabulate h) x y z ≈ sumF (λ i → val (h i) x y z)
total-tab {n = zero} h x y z = refl
total-tab {n = suc n} h x y z = +-cong refl (total-tab (λ i → h (fs i)) x y z)

-- Kronecker delta
δ : ∀ {n} → Fin n → Fin n → C
δ fz fz = 1#
δ fz (fs _) = 0#
δ (fs _) fz = 0#
δ (fs i) (fs j) = δ i j

sumF-zero : ∀ {n} (g : Fin n → C) → sumF (λ i → 0# * g i) ≈ 0#
sumF-zero {zero} g = refl
sumF-zero {suc n} g = trans (+-cong (zeroˡ (g fz)) (sumF-zero (λ i → g (fs i)))) (+-identityˡ 0#)

sumF-δ : ∀ {n} (j : Fin n) (g : Fin n → C) → sumF (λ i → δ i j * g i) ≈ g j
sumF-δ {suc n} fz g =
  trans (+-cong (*-identityˡ (g fz)) (sumF-zero (λ i → g (fs i)))) (+-identityʳ (g fz))
sumF-δ {suc n} (fs j) g =
  trans (+-cong (zeroˡ (g fz)) (sumF-δ j (λ i → g (fs i)))) (+-identityˡ (g (fs j)))

slice≤ˣ : ∀ {nx ny nz} (T : Tensor nx ny nz) → SliceRank≤ T nx
slice≤ˣ {nx} T = tabulate (λ i → sx (δ i) (λ y z → T i y z)) , λ x y z →
  sym (trans (total-tab (λ i → sx (δ i) (λ y z → T i y z)) x y z) (sumF-δ x (λ i → T i y z)))

slice≤ʸ : ∀ {nx ny nz} (T : Tensor nx ny nz) → SliceRank≤ T ny
slice≤ʸ T = tabulate (λ i → sy (δ i) (λ x z → T x i z)) , λ x y z →
  sym (trans (total-tab (λ i → sy (δ i) (λ x z → T x i z)) x y z) (sumF-δ y (λ i → T x i z)))

slice≤ᶻ : ∀ {nx ny nz} (T : Tensor nx ny nz) → SliceRank≤ T nz
slice≤ᶻ T = tabulate (λ i → sz (δ i) (λ x y → T x y i)) , λ x y z →
  sym (trans (total-tab (λ i → sz (δ i) (λ x y → T x y i)) x y z) (sumF-δ z (λ i → T x y i)))

------------------------------------------------------------------------
-- The diagonal tensor

Δ : ∀ d → Tensor d d d
Δ d x y z = δ x y * δ y z

diagonal≤ : ∀ d → SliceRank≤ (Δ d) d
diagonal≤ d = slice≤ˣ (Δ d)

{-# OPTIONS --safe --without-K #-}
-- Disjoint cycles of a permutation of Fin n, and the affine fixed-point theorem for a general permutation.
--
-- `Arithmetic.AffinePermutation` proves the fixed-point, boundedness and averaging statements for any map σ,
-- assuming return times and one base point per cycle. For an injective σ : Fin n → Fin n both exist:
--   * `return-time`    every i returns: σ^{r+1} i = i for some r (pigeonhole on i, σ i, …, σⁿ i, then cancel
--                      the injective σᵃ);
--   * `global-period`  one N = N′+1 serves all points: the product of the return times.
-- Given a global period N, the base point of i is the least element (in the order of Fin n) of
-- i, σ i, …, σ^{N−1} i, reached after t i steps:
--   * `base-σ`         base (σ i) = base i, by antisymmetry: the two lists differ only by the rotation that moves
--                      i = σ^N i from the end to the front;
--   * `same-cycle`     base i = base j iff j = σᵏ i for some k, so base is a complete invariant of the cycles —
--                      it is the decomposition of Fin n into disjoint cycles;
--   * `invariant⇔cycle-constant`  a vector is σ-invariant iff it is constant on cycles, c i = c (base i).
-- For u : Fin n → ℤ and the affine map (α x) i = x (σ i) + u i of Cornut's finite apartment model:
--   * `fixed-point⇔`   a fixed point exists iff every cycle sum vanishes; here "cycle sum" is W N i, which vanishes
--                      iff W r i does for any (equivalently every) positive return time r of i, e.g. the cycle
--                      length (`balanced⇔`);
--   * `solution`       the witness x i = W (t i) i sums u forward from i to the base point of its cycle;
--   * `solutions`      the fixed points are x + c with c σ-invariant, i.e. constant on cycles;
--   * `bounded⇔`       the coordinate sequence k ↦ αᵏ x i is bounded iff the cycle sum of i vanishes;
--   * `newton`         α^N x = x + W N, and r · W N i = N · W r i for every return time r of i: the translation
--                      vector of α^N, divided by N, is the vector of cycle averages of u.
-- This is a permutation-coordinate computation; it does not involve Frobenius descent on a field.
-- Reference: C. Cornut, "Mazur's Inequality and Laffaille's Theorem", the finite apartment model (affine maps
-- x ↦ Px + v − w with P a permutation matrix).
module Arithmetic.CycleDecomposition where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; s≤s⁻¹) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans; m∣m*n; n∣m*n)
open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; 0ℤ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Nullary using (Dec; yes; no; contradiction)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.AffinePermutation using (module Walk; module Affine)

------------------------------------------------------------------------
-- Return times and a global period of an injective map of Fin n.

module Period {n} (σ : Fin n → Fin n) (σ-inj : ∀ {i j} → σ i ≡ σ j → i ≡ j) where

  open Walk σ

  it-inj : ∀ k {i j} → it k i ≡ it k j → i ≡ j
  it-inj zero e = e
  it-inj (suc k) e = σ-inj (it-inj k e)

  return-time : ∀ i → ∃ λ r → it (suc r) i ≡ i
  return-time i with FP.pigeonhole (NP.n<1+n n) (λ k → it (toℕ k) i)
  ... | a , b , a<b , e with NP.m≤n⇒∃[o]m+o≡n a<b
  ...   | c , eq = c , PE.sym (it-inj (toℕ a) (PE.trans e (PE.trans (PE.cong (λ k → it k i) (PE.sym eqb))
                                                                       (it-+ (suc c) (toℕ a) i))))
    where eqb : suc c +ₙ toℕ a ≡ toℕ b
          eqb = PE.trans (PE.cong suc (NP.+-comm c (toℕ a))) eq

  private
    prod : ∀ {m} → (Fin m → ℕ) → ℕ
    prod {zero} f = 1
    prod {suc m} f = f F.zero *ₙ prod (λ j → f (F.suc j))

    ∣prod : ∀ {m} (f : Fin m → ℕ) i → f i ∣ prod f
    ∣prod {suc m} f F.zero = m∣m*n (prod (λ j → f (F.suc j)))
    ∣prod {suc m} f (F.suc j) = ∣-trans (∣prod (λ j → f (F.suc j)) j) (n∣m*n (f F.zero))

    prod-suc : ∀ {m} (g : Fin m → ℕ) → ∃ λ N′ → prod (λ i → suc (g i)) ≡ suc N′
    prod-suc {zero} g = 0 , PE.refl
    prod-suc {suc m} g with prod-suc (λ j → g (F.suc j))
    ... | N″ , e = N″ +ₙ g F.zero *ₙ suc N″ , PE.cong (suc (g F.zero) *ₙ_) e

    len : Fin n → ℕ
    len i = suc (proj₁ (return-time i))

  global-period : ∃ λ N′ → ∀ i → it (suc N′) i ≡ i
  global-period with prod-suc (λ i → proj₁ (return-time i))
  ... | N′ , e = N′ , period
    where
    period : ∀ i → it (suc N′) i ≡ i
    period i with ∣prod len i
    ... | divides q eq = PE.subst (λ k → it k i ≡ i) (PE.sym (PE.trans (PE.sym e) eq))
                           (it-lap (proj₂ (return-time i)) q)

------------------------------------------------------------------------
-- Base points: the least element of each cycle.

private
  pick : ∀ {p} {P : Set p} → Dec P → ℕ → ℕ → ℕ
  pick (yes _) a b = a
  pick (no _) a b = b

module Base {n} (σ : Fin n → Fin n) (N′ : ℕ) (period : ∀ i → Walk.it σ (suc N′) i ≡ i) where

  open Walk σ

  -- The order of Fin n, at a fixed n.
  _⊑_ : Fin n → Fin n → Set
  a ⊑ b = a F.≤ b

  private
    -- Index of a least value among f 0, …, f k.
    amin : ℕ → (ℕ → Fin n) → ℕ
    amin zero f = 0
    amin (suc k) f = pick (f (amin k f) FP.≤? f (suc k)) (amin k f) (suc k)

    amin-≤ : ∀ k (f : ℕ → Fin n) → amin k f ≤ k
    amin-≤ zero f = z≤n
    amin-≤ (suc k) f = go (f (amin k f) FP.≤? f (suc k))
      where go : (d : Dec (f (amin k f) ⊑ f (suc k))) → pick d (amin k f) (suc k) ≤ suc k
            go (yes _) = NP.m≤n⇒m≤1+n (amin-≤ k f)
            go (no _) = NP.≤-refl

    amin-min : ∀ k (f : ℕ → Fin n) j → j ≤ k → f (amin k f) ⊑ f j
    amin-min zero f .zero z≤n = FP.≤-refl
    amin-min (suc k) f j le = go (f (amin k f) FP.≤? f (suc k))
      where
      go : (d : Dec (f (amin k f) ⊑ f (suc k))) → f (pick d (amin k f) (suc k)) ⊑ f j
      go (yes l) with NP.m≤n⇒m<n∨m≡n le
      ... | inj₁ lt = amin-min k f j (s≤s⁻¹ lt)
      ... | inj₂ PE.refl = l
      go (no nl) with NP.m≤n⇒m<n∨m≡n le
      ... | inj₂ PE.refl = FP.≤-refl
      ... | inj₁ lt with FP.≤-total (f (amin k f)) (f (suc k))
      ...   | inj₁ l = contradiction l nl
      ...   | inj₂ l = FP.≤-trans l (amin-min k f j (s≤s⁻¹ lt))

  -- Steps from i to the base point of its cycle.
  t : Fin n → ℕ
  t i = amin N′ (λ j → it j i)

  base : Fin n → Fin n
  base i = it (t i) i

  t-≤ : ∀ i → t i ≤ N′
  t-≤ i = amin-≤ N′ (λ j → it j i)

  base-min : ∀ i j → j ≤ N′ → base i ⊑ it j i
  base-min i = amin-min N′ (λ j → it j i)

  base-σ : ∀ i → base (σ i) ≡ base i
  base-σ i = FP.≤-antisym (below (t i) (t-≤ i)) (above (t (σ i)) (t-≤ (σ i)))
    where
    -- Every element σᵏ i with k ≤ N′ is also among σ⁰ (σ i), …, σ^{N′} (σ i), and conversely.
    below : ∀ k → k ≤ N′ → base (σ i) ⊑ it k i
    below zero _ = PE.subst (base (σ i) ⊑_) (period i) (base-min (σ i) N′ NP.≤-refl)
    below (suc k) le = base-min (σ i) k (NP.≤-trans (NP.n≤1+n k) le)
    above : ∀ k → k ≤ N′ → base i ⊑ it k (σ i)
    above k le with NP.m≤n⇒m<n∨m≡n le
    ... | inj₁ lt = base-min i (suc k) lt
    ... | inj₂ PE.refl = PE.subst (base i ⊑_) (PE.sym (period i)) (base-min i 0 z≤n)

  base-it : ∀ k i → base (it k i) ≡ base i
  base-it = invariant-it base base-σ

  -- base classifies the cycles.
  same-cycle : ∀ i j → base i ≡ base j ⇔ (∃ λ k → it k i ≡ j)
  same-cycle i j = mk⇔ to (λ { (k , PE.refl) → PE.sym (base-it k i) })
    where
    to : base i ≡ base j → ∃ λ k → it k i ≡ j
    to e = t i +ₙ t j *ₙ N′ , PE.trans (it-+ (t i) (t j *ₙ N′) i)
             (PE.trans (PE.cong (it (t j *ₙ N′)) e)
               (PE.trans (PE.sym (it-+ (t j) (t j *ₙ N′) j))
                 (PE.trans (PE.cong (λ k → it k j) (PE.sym (NP.*-suc (t j) N′))) (it-lap (period j) (t j)))))

  -- σ-invariant vectors are the vectors constant on cycles.
  invariant⇔cycle-constant : ∀ {b} {B : Set b} (c : Fin n → B) → (∀ i → c (σ i) ≡ c i) ⇔ (∀ i → c i ≡ c (base i))
  invariant⇔cycle-constant c = mk⇔ (λ inv i → PE.sym (invariant-it c inv (t i) i))
    (λ k i → PE.trans (k (σ i)) (PE.trans (PE.cong c (base-σ i)) (PE.sym (k i))))

------------------------------------------------------------------------
-- The affine fixed-point theorem for a permutation with a global period N = N′ + 1.

module Fixed-points {n} (σ : Fin n → Fin n) (N′ : ℕ) (period : ∀ i → Walk.it σ (suc N′) i ≡ i) (u : Fin n → ℤ) where

  open Affine σ u public
  open Base σ N′ period public

  -- Every cycle sum vanishes, written with one lap of the global period.
  CycleSumsVanish : Set
  CycleSumsVanish = ∀ i → W (suc N′) i ≡ 0ℤ

  balanced⇔ : Balanced ⇔ CycleSumsVanish
  balanced⇔ = mk⇔ (λ bal i → bal (suc N′) i (period i)) (λ z r i e → lap-zero r N′ i e (period i) (z i))

  solution : CycleSumsVanish → Fixed (λ i → W (t i) i)
  solution z = solve (Equivalence.from balanced⇔ z) t base-σ

  fixed-point⇔ : (∃ λ x → Fixed x) ⇔ CycleSumsVanish
  fixed-point⇔ = mk⇔ (λ (x , fx) → Equivalence.to balanced⇔ (obstruction fx)) (λ z → _ , solution z)

  orbit-bounded⇔ : ∀ x i → Bounded x i ⇔ (W (suc N′) i ≡ 0ℤ)
  orbit-bounded⇔ x i = bounded⇔ N′ i (period i) x

  -- α^N is translation by W N, and W N i / N is the average of u over the cycle of i.
  newton : ∀ x i → iter (suc N′) x i ≡ x i + W (suc N′) i
  newton x i = power-translation (suc N′) i (period i) x

  newton-average : ∀ r i → it r i ≡ i → + r * W (suc N′) i ≡ + suc N′ * W r i
  newton-average r i e = average (suc N′) r i (period i) e

------------------------------------------------------------------------
-- The same for any injective map of Fin n, i.e. any permutation.

module Permutation {n} (σ : Fin n → Fin n) (σ-inj : ∀ {i j} → σ i ≡ σ j → i ≡ j) (u : Fin n → ℤ) where
  open Fixed-points σ (proj₁ (Period.global-period σ σ-inj)) (proj₂ (Period.global-period σ σ-inj)) u public

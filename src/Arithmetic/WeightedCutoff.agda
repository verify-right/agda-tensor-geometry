{-# OPTIONS --safe --without-K #-}
-- A weighted inequality forces a cutoff with more columns than rows.
--
-- Columns a < n have weights σ a, rows c < m have weights τ c, all ≤ W. Let ω : ℕ → ℕ be nonincreasing
-- on [0, W] (for instance ω t = r^t s^(W−t) with r ≤ s, which is the scaled weight x^t for x = r/s).
-- If Σ_c ω(τ c) < Σ_a ω(σ a), then some t ≤ W has
--     C_t := #{c | τ c ≤ t}  <  A_t := #{a | σ a ≤ t}.
-- Proof by contraposition: the layer-cake identity (summation by parts)
--     ω(x) = ω(W) + Σ_{t<W} [x ≤ t] · (ω t − ω(t+1))       for x ≤ W
-- gives Σ_a ω(σ a) = n·ω(W) + Σ_{t<W} (ω t − ω(t+1))·A_t, and likewise for rows; A_t ≤ C_t for all t ≤ W
-- (so n = A_W ≤ C_W = m) gives Σ_a ω(σ a) ≤ Σ_c ω(τ c). The search for t is decidable.
-- Source: finite constructive specialization of `exists_nonzero_kernel_of_weighted_lt`
-- (RationalAbc/Weights/Kernel.lean, alpoge-lean-deobfuscated, blob 980cd246e612402480a9e1779434d60085be9aec),
-- replacing the infinite sum over weights by this layer-cake identity.
module Arithmetic.WeightedCutoff where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (T; true; false)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.TailCount using (sumRange; sumRange-mono)
open import Arithmetic.DeterminantBudget using (sumN; sumN-+; swapF)

-- [x ≤ t].
at : ℕ → ℕ → ℕ
at x t = if x ℕ.≤ᵇ t then 1 else 0

at-yes : ∀ {x t} → x ≤ t → at x t ≡ 1
at-yes {x} {t} le with x ℕ.≤ᵇ t in eq
... | true = refl
... | false = ⊥-elim (E.subst T eq (NP.≤⇒≤ᵇ le))

at-no : ∀ {x t} → t < x → at x t ≡ 0
at-no {x} {t} lt with x ℕ.≤ᵇ t in eq
... | false = refl
... | true = ⊥-elim (NP.<⇒≱ lt (NP.≤ᵇ⇒≤ x t (E.subst T (sym eq) tt)))

sumRange-zero : ∀ N (f : ℕ → ℕ) → (∀ t → t < N → f t ≡ 0) → sumRange N f ≡ 0
sumRange-zero zero f h = refl
sumRange-zero (suc N) f h = trans (cong₂ _+_ (sumRange-zero N f (λ t lt → h t (NP.m<n⇒m<1+n lt))) (h N (NP.n<1+n N))) refl

module _ (ω : ℕ → ℕ) where
  d : ℕ → ℕ
  d t = ω t ∸ ω (suc t)

  -- Layer cake: ω(x) = ω(W) + Σ_{t<W} [x ≤ t] d(t).
  layer : ∀ W → (∀ t → t < W → ω (suc t) ≤ ω t) → ∀ x → x ≤ W →
    ω x ≡ ω W + sumRange W (λ t → at x t * d t)
  layer zero anti zero z≤n = sym (NP.+-identityʳ _)
  layer (suc W) anti x le with NP.≤-<-connex x W
  ... | inj₁ x≤W = trans (layer W anti′ x x≤W) (trans (cong (λ z → z + S) (sym split)) (trans (shuffle (ω (suc W)) (d W) S) (cong (λ z → ω (suc W) + (S + z)) (sym last))))
    where
    anti′ : ∀ t → t < W → ω (suc t) ≤ ω t
    anti′ t lt = anti t (NP.m<n⇒m<1+n lt)
    S = sumRange W (λ t → at x t * d t)
    split : ω (suc W) + d W ≡ ω W
    split = NP.m+[n∸m]≡n (anti W (NP.n<1+n W))
    last : at x W * d W ≡ d W
    last = trans (cong (λ z → z * d W) (at-yes x≤W)) (NP.*-identityˡ (d W))
    shuffle : ∀ a b s → (a + b) + s ≡ a + (s + b)
    shuffle = solve 3 (λ a b s → (a :+ b) :+ s := a :+ (s :+ b)) refl
      where open +-*-Solver
  ... | inj₂ W<x with NP.≤-antisym le W<x
  ...   | refl = trans (sym (NP.+-identityʳ (ω (suc W))))
                   (cong (λ z → ω (suc W) + z) (sym (trans (cong₂ _+_ (sumRange-zero W _ (λ t lt → trans (cong (λ z → z * d t) (at-no {suc W} {t} (NP.m<n⇒m<1+n lt))) refl)) (cong (λ z → z * d W) (at-no {suc W} {W} (NP.n<1+n W)))) refl)))

sumN-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ a → f a ≡ g a) → sumN f ≡ sumN g
sumN-cong {zero} h = refl
sumN-cong {suc n} h = cong₂ _+_ (h fz) (sumN-cong (λ a → h (fs a)))

sumN-const : ∀ n k → sumN {n} (λ _ → k) ≡ n * k
sumN-const zero k = refl
sumN-const (suc n) k = cong (λ z → k + z) (sumN-const n k)

sumN-scale : ∀ {n} (f : Fin n → ℕ) k → sumN (λ a → f a * k) ≡ sumN f * k
sumN-scale {zero} f k = refl
sumN-scale {suc n} f k = trans (cong (λ z → f fz * k + z) (sumN-scale (λ a → f (fs a)) k)) (sym (NP.*-distribʳ-+ k (f fz) (sumN (λ a → f (fs a)))))

-- #{a | σ a ≤ t}.
count : ∀ {n} → (Fin n → ℕ) → ℕ → ℕ
count σ t = sumN (λ a → at (σ a) t)

module Weighted (ω : ℕ → ℕ) (W : ℕ) (anti : ∀ t → t < W → ω (suc t) ≤ ω t) where

  -- Σ_a ω(σ a) = n ω(W) + Σ_{t<W} d(t)·#{σ ≤ t}.
  weigh : ∀ {n} (σ : Fin n → ℕ) → (∀ a → σ a ≤ W) →
    sumN (λ a → ω (σ a)) ≡ n * ω W + sumRange W (λ t → count σ t * d ω t)
  weigh {n} σ σW =
    trans (sumN-cong (λ a → layer ω W anti (σ a) (σW a)))
      (trans (sumN-+ (λ _ → ω W) (λ a → sumRange W (λ t → at (σ a) t * d ω t)))
        (cong₂ _+_ (sumN-const n (ω W))
          (trans (sym (swapF W (λ t a → at (σ a) t * d ω t)))
                 (sumRange-cong W (λ t → sumN-scale (λ a → at (σ a) t) (d ω t))))))
    where
    sumRange-cong : ∀ N {f g : ℕ → ℕ} → (∀ t → f t ≡ g t) → sumRange N f ≡ sumRange N g
    sumRange-cong zero h = refl
    sumRange-cong (suc N) h = cong₂ _+_ (sumRange-cong N h) (h N)

  -- Domination of every cutoff count gives the weighted inequality.
  dominated : ∀ {n m} (σ : Fin n → ℕ) (τ : Fin m → ℕ) → (∀ a → σ a ≤ W) → (∀ c → τ c ≤ W) →
    (∀ t → t ≤ W → count σ t ≤ count τ t) → sumN (λ a → ω (σ a)) ≤ sumN (λ c → ω (τ c))
  dominated {n} {m} σ τ σW τW dom =
    NP.≤-trans (NP.≤-reflexive (weigh σ σW))
      (NP.≤-trans (NP.+-mono-≤ (NP.*-monoˡ-≤ (ω W) n≤m) (sumRange-mono W (λ t lt → NP.*-monoˡ-≤ (d ω t) (dom t (NP.<⇒≤ lt)))))
                  (NP.≤-reflexive (sym (weigh τ τW))))
    where
    full : ∀ {k} (ρ : Fin k → ℕ) → (∀ a → ρ a ≤ W) → count ρ W ≡ k
    full {k} ρ h = trans (sumN-cong (λ a → at-yes (h a))) (trans (sumN-const k 1) (NP.*-identityʳ k))
    n≤m : n ≤ m
    n≤m = E.subst₂ _≤_ (full σ σW) (full τ τW) (dom W NP.≤-refl)

  -- A decidable search for the cutoff.
  search : ∀ (A C : ℕ → ℕ) W′ → (∀ t → t ≤ W′ → A t ≤ C t) ⊎ ∃ λ t → t ≤ W′ × C t < A t
  search A C zero with NP.≤-<-connex (A zero) (C zero)
  ... | inj₁ le = inj₁ (λ { zero z≤n → le })
  ... | inj₂ lt = inj₂ (zero , z≤n , lt)
  search A C (suc W′) with NP.≤-<-connex (A (suc W′)) (C (suc W′))
  ... | inj₂ lt = inj₂ (suc W′ , NP.≤-refl , lt)
  ... | inj₁ le with search A C W′
  ...   | inj₂ (t , tw , lt) = inj₂ (t , NP.m≤n⇒m≤1+n tw , lt)
  ...   | inj₁ h = inj₁ (λ t tw → go t tw)
    where go : ∀ t → t ≤ suc W′ → A t ≤ C t
          go t tw with NP.≤-<-connex t W′
          ... | inj₁ t≤W′ = h t t≤W′
          ... | inj₂ W′<t with NP.≤-antisym tw W′<t
          ...   | refl = le

  -- The cutoff: Σ_c ω(τ c) < Σ_a ω(σ a) forces #{τ ≤ t} < #{σ ≤ t} for some t ≤ W.
  cutoff : ∀ {n m} (σ : Fin n → ℕ) (τ : Fin m → ℕ) → (∀ a → σ a ≤ W) → (∀ c → τ c ≤ W) →
    sumN (λ c → ω (τ c)) < sumN (λ a → ω (σ a)) → ∃ λ t → t ≤ W × count τ t < count σ t
  cutoff σ τ σW τW lt with search (count σ) (count τ) W
  ... | inj₂ r = r
  ... | inj₁ dom = Data.Empty.⊥-elim (NP.<⇒≱ lt (dominated σ τ σW τW dom))

-- The scaled geometric weight x^t with x = r/s ≤ 1, on [0, W]: ω t = r^t s^(W − t).
geometric : ℕ → ℕ → ℕ → ℕ → ℕ
geometric r s W t = r ℕ.^ t * s ℕ.^ (W ∸ t)

geometric-anti : ∀ r s W → r ≤ s → ∀ t → t < W → geometric r s W (suc t) ≤ geometric r s W t
geometric-anti r s W r≤s t lt with NP.m≤n⇒∃[o]m+o≡n lt
... | o , refl = E.subst₂ _≤_ (cong (λ k → r ℕ.^ suc t * s ℕ.^ k) (sym e1)) (cong (λ k → r ℕ.^ t * s ℕ.^ k) (sym e2)) step
  where
  e1 : (suc t + o) ∸ suc t ≡ o
  e1 = NP.m+n∸m≡n (suc t) o
  e2 : (suc t + o) ∸ t ≡ suc o
  e2 = trans (cong (λ z → z ∸ t) (sym (NP.+-suc t o))) (NP.m+n∸m≡n t (suc o))
  step : r ℕ.^ suc t * s ℕ.^ o ≤ r ℕ.^ t * s ℕ.^ suc o
  step = NP.≤-trans (NP.≤-reflexive (comm3 r (r ℕ.^ t) (s ℕ.^ o)))
           (NP.*-monoʳ-≤ (r ℕ.^ t) (NP.*-monoˡ-≤ (s ℕ.^ o) r≤s))
    where
    comm3 : ∀ a b c → (a * b) * c ≡ b * (a * c)
    comm3 = solve-∀

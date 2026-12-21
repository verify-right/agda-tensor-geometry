{-# OPTIONS --safe --without-K #-}
-- A sum over Fin (cap + 1), cut at a target t ≤ cap.
--
-- The index set is the disjoint sum of a prefix of length t + 1 and a
-- complementary tail of length cap ∸ t. The equality
--   (t + 1) + (cap ∸ t) = cap + 1
-- uses t ≤ cap; the truncated difference is not used by itself.
-- Entries strictly above t may be discarded once they are zero.
-- A convolution term uses the residual degree t ∸ i only when i ≤ t is
-- known. An index above t contributes zero.
--
-- The argument uses only the semiring operations.
open import Algebra.Bundles using (Semiring)
module Arithmetic.ResidualDegree {c ℓ} (R : Semiring c ℓ) where

open Semiring R
open import Data.Nat.Base as ℕ using (ℕ; _≤_; _<_; _∸_; s≤s)
open import Data.Nat.Properties as NP using (m+[n∸m]≡n; ≤-trans; ≤-reflexive; m≤m+n; <⇒≱; 0≢1+n; _≤?_)
open import Data.Fin.Base using (Fin; toℕ; cast; _↑ˡ_; _↑ʳ_) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (toℕ-cast; toℕ-↑ˡ; toℕ-↑ʳ; toℕ≤pred[n])
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.Properties.Semiring.Sum R using (sum; sum-cong-≋)

private
  transport : ∀ {x y} → x ≡ y → x ≈ y
  transport PE.refl = refl

  -- (t + 1) + (cap ∸ t) = cap + 1, from t ≤ cap.
  width : ∀ {t cap} → .(t ≤ cap) → ℕ.suc t ℕ.+ (cap ∸ t) ≡ ℕ.suc cap
  width le = PE.cong ℕ.suc (m+[n∸m]≡n le)

  -- The lengths are explicit so the recursive call is seen to shrink.
  sum-cast : ∀ m n (eq : m ≡ n) (f : Fin n → Carrier) →
    sum (f ∘ cast eq) ≈ sum f
  sum-cast ℕ.zero ℕ.zero eq f = refl
  sum-cast ℕ.zero (ℕ.suc n) eq f = ⊥-elim (0≢1+n eq)
  sum-cast (ℕ.suc m) ℕ.zero eq f = ⊥-elim (0≢1+n (PE.sym eq))
  sum-cast (ℕ.suc m) (ℕ.suc n) eq f =
    +-cong refl (sum-cast m n (PE.cong ℕ.pred eq) (f ∘ fsuc))

  sum-↑ : ∀ m {n} (f : Fin (m ℕ.+ n) → Carrier) →
    sum f ≈ sum {m} (λ i → f (i ↑ˡ n)) + sum {n} (λ j → f (m ↑ʳ j))
  sum-↑ ℕ.zero f = sym (+-identityˡ _)
  sum-↑ (ℕ.suc m) f = trans (+-cong refl (sum-↑ m (f ∘ fsuc))) (sym (+-assoc _ _ _))

  sum-zero : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum f ≈ 0#
  sum-zero {ℕ.zero} f _ = refl
  sum-zero {ℕ.suc n} f z =
    trans (+-cong (z fzero) (sum-zero (f ∘ fsuc) (z ∘ fsuc))) (+-identityˡ 0#)

-- Embed the prefix 0, …, t and the complementary tail into Fin (cap + 1).
prefix-at : ∀ cap t (le : t ≤ cap) → Fin (ℕ.suc t) → Fin (ℕ.suc cap)
prefix-at cap t le i = cast (width le) (i ↑ˡ (cap ∸ t))

tail-at : ∀ cap t (le : t ≤ cap) → Fin (cap ∸ t) → Fin (ℕ.suc cap)
tail-at cap t le k = cast (width le) (ℕ.suc t ↑ʳ k)

-- Exact split. Neither sum is assumed to vanish.
split : ∀ cap t (le : t ≤ cap) (f : Fin (ℕ.suc cap) → Carrier) →
  sum f ≈ sum (λ i → f (prefix-at cap t le i)) + sum (λ k → f (tail-at cap t le k))
split cap t le f =
  trans (sym (sum-cast (ℕ.suc t ℕ.+ (cap ∸ t)) (ℕ.suc cap) (width le) f))
        (sum-↑ (ℕ.suc t) (f ∘ cast (width le)))

private
  tail-above : ∀ cap t (le : t ≤ cap) (k : Fin (cap ∸ t)) → t < toℕ (tail-at cap t le k)
  tail-above cap t le k
    rewrite toℕ-cast (width le) (ℕ.suc t ↑ʳ k)
          | toℕ-↑ʳ (ℕ.suc t) k
    = s≤s (m≤m+n t (toℕ k))

-- The complementary sum is zero when every index above t vanishes.
tail-zero : ∀ cap t (le : t ≤ cap) (f : Fin (ℕ.suc cap) → Carrier) →
  (∀ i → t < toℕ i → f i ≈ 0#) →
  sum (λ k → f (tail-at cap t le k)) ≈ 0#
tail-zero cap t le f above =
  sum-zero (λ k → f (tail-at cap t le k)) (λ k → above (tail-at cap t le k) (tail-above cap t le k))

-- Discard that tail.
prefix : ∀ cap t (le : t ≤ cap) (f : Fin (ℕ.suc cap) → Carrier) →
  (∀ i → t < toℕ i → f i ≈ 0#) →
  sum f ≈ sum (λ i → f (prefix-at cap t le i))
prefix cap t le f above =
  trans (split cap t le f)
        (trans (+-cong refl (tail-zero cap t le f above)) (+-identityʳ _))

-- A convolution summand. The residual t ∸ i is formed only for i ≤ t.
on-bound : ∀ t (a b : ℕ → Carrier) i → Dec (i ≤ t) → Carrier
on-bound t a b i (yes _) = a i * b (t ∸ i)
on-bound t a b i (no _)  = 0#

private
  prefix-degree : ∀ cap t (le : t ≤ cap) (i : Fin (ℕ.suc t)) →
    toℕ (prefix-at cap t le i) ≡ toℕ i
  prefix-degree cap t le i
    rewrite toℕ-cast (width le) (i ↑ˡ (cap ∸ t))
          | toℕ-↑ˡ i (cap ∸ t)
    = PE.refl

  prefix-≤ : ∀ cap t (le : t ≤ cap) (i : Fin (ℕ.suc t)) → toℕ (prefix-at cap t le i) ≤ t
  prefix-≤ cap t le i
    rewrite prefix-degree cap t le i
    = toℕ≤pred[n] i

-- Sum of guarded convolution terms. Invalid degrees contribute zero,
-- and the residual on the prefix is t ∸ i.
convolution : ∀ cap t (le : t ≤ cap) (a b : ℕ → Carrier)
  (term : Fin (ℕ.suc cap) → Carrier) →
  (∀ i (le : toℕ i ≤ t) → term i ≈ a (toℕ i) * b (t ∸ toℕ i)) →
  (∀ i → t < toℕ i → term i ≈ 0#) →
  sum term ≈ sum {ℕ.suc t} (λ i → a (toℕ i) * b (t ∸ toℕ i))
convolution cap t le a b term fits above =
  trans (prefix cap t le term above)
        (sum-cong-≋ λ i →
          trans (fits (prefix-at cap t le i) (prefix-≤ cap t le i))
                (*-cong (transport (PE.cong a (prefix-degree cap t le i)))
                        (transport (PE.cong b (PE.cong (t ∸_) (prefix-degree cap t le i))))))

-- The guard on-bound satisfies the two hypotheses of convolution.
on-bound-fits : ∀ {n} t (a b : ℕ → Carrier) (i : Fin n) (le : toℕ i ≤ t) →
  on-bound t a b (toℕ i) (toℕ i ≤? t) ≈ a (toℕ i) * b (t ∸ toℕ i)
on-bound-fits t a b i le = go (toℕ i ≤? t)
  where
  go : (δ : Dec (toℕ i ≤ t)) → on-bound t a b (toℕ i) δ ≈ a (toℕ i) * b (t ∸ toℕ i)
  go (yes _) = refl
  go (no ¬le) = ⊥-elim (¬le le)

on-bound-above : ∀ {n} t (a b : ℕ → Carrier) (i : Fin n) → t < toℕ i →
  on-bound t a b (toℕ i) (toℕ i ≤? t) ≈ 0#
on-bound-above t a b i gt = go (toℕ i ≤? t)
  where
  go : (δ : Dec (toℕ i ≤ t)) → on-bound t a b (toℕ i) δ ≈ 0#
  go (no _) = refl
  go (yes le) = ⊥-elim (<⇒≱ gt le)

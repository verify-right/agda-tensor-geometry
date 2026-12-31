{-# OPTIONS --safe --without-K #-}
-- Initial runs of a monotone label function (used to split a labelled matrix into class blocks).
--
-- A label function R : Fin n → ℕ is monotone when p ≤ q implies R p ≤ R q. For a value r₀, the run length
-- `pre n R r₀` is the largest a such that R 0, …, R (a − 1) all equal r₀, computed by scanning from the left.
-- For monotone R with r₀ ≤ R i for all i:
--   * `prefix-eq`: positions below the run length have label r₀;
--   * `prefix-gt`: positions at or above the run length have label strictly above r₀;
--   * `pre-pos`: if R 0 = r₀ then the run length is at least 1;
--   * `pre≤`: the run length is at most n.
module Arithmetic.PrefixLength where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

Mono : ∀ {n} → (Fin n → ℕ) → Set
Mono {n} R = ∀ {i j : Fin n} → toℕ i ℕ.≤ toℕ j → R i ℕ.≤ R j

pre : ∀ n → (Fin n → ℕ) → ℕ → ℕ
pre zero R r₀ = zero
pre (suc n) R r₀ with R F.zero NP.≟ r₀
... | yes _ = suc (pre n (λ i → R (F.suc i)) r₀)
... | no _ = zero

pre≤ : ∀ n (R : Fin n → ℕ) r₀ → pre n R r₀ ℕ.≤ n
pre≤ zero R r₀ = z≤n
pre≤ (suc n) R r₀ with R F.zero NP.≟ r₀
... | yes _ = s≤s (pre≤ n (λ i → R (F.suc i)) r₀)
... | no _ = z≤n

pre-pos : ∀ n (R : Fin (suc n) → ℕ) r₀ → R F.zero ≡ r₀ → suc zero ℕ.≤ pre (suc n) R r₀
pre-pos n R r₀ eq with R F.zero NP.≟ r₀
... | yes _ = s≤s z≤n
... | no p = ⊥-elim (p eq)

prefix-eq : ∀ n (R : Fin n → ℕ) r₀ (i : Fin n) → toℕ i ℕ.< pre n R r₀ → R i ≡ r₀
prefix-eq (suc n) R r₀ F.zero h with R F.zero NP.≟ r₀
... | yes p = p
prefix-eq (suc n) R r₀ (F.suc i) h with R F.zero NP.≟ r₀ | h
... | yes _ | s≤s h′ = prefix-eq n (λ j → R (F.suc j)) r₀ i h′
... | no _ | ()

prefix-gt : ∀ n (R : Fin n → ℕ) r₀ → (∀ i → r₀ ℕ.≤ R i) → Mono R → (i : Fin n) →
  pre n R r₀ ℕ.≤ toℕ i → r₀ ℕ.< R i
prefix-gt (suc n) R r₀ low mono F.zero h with R F.zero NP.≟ r₀ | h
... | yes _ | ()
... | no p | _ = NP.≤∧≢⇒< (low F.zero) (λ eq → p (sym eq))
prefix-gt (suc n) R r₀ low mono (F.suc i) h with R F.zero NP.≟ r₀ | h
... | yes _ | s≤s h′ = prefix-gt n (λ j → R (F.suc j)) r₀ (λ j → low (F.suc j)) (λ le → mono (s≤s le)) i h′
... | no p | _ = NP.<-≤-trans (NP.≤∧≢⇒< (low F.zero) (λ eq → p (sym eq))) (mono z≤n)

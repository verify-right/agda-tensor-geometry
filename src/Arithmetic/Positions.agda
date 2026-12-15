{-# OPTIONS --safe --without-K #-}
-- Position arithmetic for removing and reinserting one index k.
--   up k i   skips k:        up k i = i if i < k, suc i otherwise      (position of i after reinserting k)
--   down k i closes the gap: down k i = i if i < k, pred i otherwise   (inverse of `up k` away from k)
-- On Fin these are `punchIn` and `punchOut`; positions are kept in ℕ because `length (xs ++ a ∷ ys)` and
-- `suc (length (xs ++ ys))` are not definitionally equal. Both are defined by the Boolean test `i <ᵇ k`,
-- which computes on successors (`up (suc k) (suc j) = suc (up k j)` by `refl`).
module Arithmetic.Positions where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; pred; s≤s; z≤n; _<ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (T; true; false; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

up : ℕ → ℕ → ℕ
up k i = if i <ᵇ k then i else suc i

down : ℕ → ℕ → ℕ
down k i = if i <ᵇ k then i else pred i

private
  lt-test : ∀ {i k} → i < k → (i <ᵇ k) ≡ true
  lt-test {i} {k} lt with i <ᵇ k in eq
  ... | true = refl
  ... | false = ⊥-elim (subst T eq (NP.<⇒<ᵇ lt))

  ge-test : ∀ {i k} → k ≤ i → (i <ᵇ k) ≡ false
  ge-test {i} {k} ge with i <ᵇ k in eq
  ... | false = refl
  ... | true = ⊥-elim (NP.<⇒≱ (NP.<ᵇ⇒< i k (subst T (sym eq) tt)) ge)

up-lt : ∀ {k i} → i < k → up k i ≡ i
up-lt {k} {i} lt = cong (λ b → if b then i else suc i) (lt-test lt)

up-ge : ∀ {k i} → k ≤ i → up k i ≡ suc i
up-ge {k} {i} ge = cong (λ b → if b then i else suc i) (ge-test ge)

down-lt : ∀ {k i} → i < k → down k i ≡ i
down-lt {k} {i} lt = cong (λ b → if b then i else pred i) (lt-test lt)

down-ge : ∀ {k i} → k ≤ i → down k i ≡ pred i
down-ge {k} {i} ge = cong (λ b → if b then i else pred i) (ge-test ge)

up≢ : ∀ k i → up k i ≢ k
up≢ k i e with NP.≤-<-connex k i
... | inj₁ ge = NP.1+n≰n (subst (_≤ i) (sym (trans (sym (up-ge ge)) e)) ge)
... | inj₂ lt = NP.<⇒≢ lt (trans (sym (up-lt lt)) e)

private
  -- j < k ≤ i and j = suc i is absurd.
  clash : ∀ {i j k} → j < k → k ≤ i → j ≡ suc i → ∀ {A : Set} → A
  clash {i} {j} {k} lt ge e = ⊥-elim (NP.1+n≰n (NP.≤-trans (NP.n≤1+n (suc i)) (NP.≤-trans (subst (λ z → suc z ≤ k) e lt) ge)))

up-inj : ∀ k i j → up k i ≡ up k j → i ≡ j
up-inj k i j e with NP.≤-<-connex k i | NP.≤-<-connex k j
... | inj₂ li | inj₂ lj = trans (sym (up-lt li)) (trans e (up-lt lj))
... | inj₁ gi | inj₁ gj = NP.suc-injective (trans (sym (up-ge gi)) (trans e (up-ge gj)))
... | inj₁ gi | inj₂ lj = clash lj gi (sym (trans (sym (up-ge gi)) (trans e (up-lt lj))))
... | inj₂ li | inj₁ gj = clash li gj (trans (sym (up-lt li)) (trans e (up-ge gj)))

down-up : ∀ k i → down k (up k i) ≡ i
down-up k i with NP.≤-<-connex k i
... | inj₂ lt = trans (cong (down k) (up-lt lt)) (down-lt lt)
... | inj₁ ge = trans (cong (down k) (up-ge ge)) (down-ge (NP.≤-trans ge (NP.n≤1+n i)))

up-down : ∀ k i → i ≢ k → up k (down k i) ≡ i
up-down k i ne with NP.≤-<-connex k i
... | inj₂ lt = trans (cong (up k) (down-lt lt)) (up-lt lt)
up-down k zero ne | inj₁ ge = ⊥-elim (ne (sym (NP.≤-antisym ge z≤n)))
up-down k (suc i) ne | inj₁ ge = trans (cong (up k) (down-ge ge)) (up-ge (NP.≤-pred (NP.≤∧≢⇒< ge (λ e → ne (sym e)))))

-- Range: closing the gap at k ≠ i keeps i below the shorter length when k ≤ n.
down-< : ∀ k i n → k ≤ n → i < suc n → i ≢ k → down k i < n
down-< k i n kn lt ne with NP.≤-<-connex k i
... | inj₂ l = subst (_< n) (sym (down-lt l)) (NP.<-≤-trans l kn)
down-< k zero n kn lt ne | inj₁ ge = ⊥-elim (ne (sym (NP.≤-antisym ge z≤n)))
down-< k (suc i) n kn lt ne | inj₁ ge = subst (_< n) (sym (down-ge ge)) (NP.≤-pred lt)

-- Range: reinserting k keeps j below the longer length.
up-< : ∀ k j n → j < n → up k j < suc n
up-< k j n lt with NP.≤-<-connex k j
... | inj₂ l = subst (_< suc n) (sym (up-lt l)) (NP.m<n⇒m<1+n lt)
... | inj₁ ge = subst (_< suc n) (sym (up-ge ge)) (s≤s lt)

up-suc : ∀ k j → up (suc k) (suc j) ≡ suc (up k j)
up-suc k j with NP.≤-<-connex k j
... | inj₂ lt = trans (up-lt (s≤s lt)) (cong suc (sym (up-lt lt)))
... | inj₁ ge = trans (up-ge (s≤s ge)) (cong suc (sym (up-ge ge)))

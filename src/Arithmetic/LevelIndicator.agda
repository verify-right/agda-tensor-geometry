{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, v1, Lemma A.2(b) (Level sets):
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
--
-- For a nonzero tensor T with leg weights φᵥ : Xᵥ → ℤ (v ranging over a finite leg set, each φᵥ
-- of either sign) and total weight Φ(x) = Σᵥ φᵥ(xᵥ), write T^[N] for the restriction of T to the
-- level set Φ⁻¹(N). Eto's part (b) uses, on T^⊗n, the n-fold sum of the single-copy weight Φ: if
-- Φ ≥ 0 on the support of T then the total weight over n copies is nonnegative, and it is zero
-- only when it is zero on every copy, so (T^⊗n)^[0] = (T^[0])^⊗n.
--
-- The combinatorial content is purely about finite sums of nonnegative integers: a finite sum of
-- nonnegative integers is zero iff every term is zero (`nonneg-sum≡0⇔allZero`). Applying this to
-- the per-copy totals Φ(x i) — themselves assumed nonnegative, while the individual leg weights
-- φᵥ that make up each Φ(x i) may have either sign — gives the level-0 restriction identity for
-- powers (`level0-pow⇔levels0`), the index-level form of (T^⊗n)^[0] = (T^[0])^⊗n.
module Arithmetic.LevelIndicator where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _≤_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- Finite sum of an integer-valued vector, by recursion on its length.
sumℤ : ∀ {n} → (Fin n → ℤ) → ℤ
sumℤ {zero}  f = + 0
sumℤ {suc n} f = f fz + sumℤ (λ i → f (fs i))

-- A finite sum of nonnegative terms is nonnegative.
nonneg-sumℤ : ∀ {n} (f : Fin n → ℤ) → (∀ i → + 0 ≤ f i) → + 0 ≤ sumℤ f
nonneg-sumℤ {zero}  f nn = ZP.≤-refl
nonneg-sumℤ {suc n} f nn =
  ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityʳ (+ 0))))
             (ZP.+-mono-≤ (nn fz) (nonneg-sumℤ (λ i → f (fs i)) (λ i → nn (fs i))))

-- The left term of a zero sum a + b, both nonnegative, is zero: a ≡ a+0 ≤ a+b ≡ 0 and 0 ≤ a.
nonneg-+≡0⇒ˡ : ∀ {a b} → + 0 ≤ a → + 0 ≤ b → a + b ≡ + 0 → a ≡ + 0
nonneg-+≡0⇒ˡ {a} {b} 0≤a 0≤b eq = ZP.≤-antisym a≤0 0≤a
  where
  a≤0 : a ≤ + 0
  a≤0 = ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityʳ a)))
                    (ZP.≤-trans (ZP.+-monoʳ-≤ a 0≤b) (ZP.≤-reflexive eq))

-- The right term, by commutativity.
nonneg-+≡0⇒ʳ : ∀ {a b} → + 0 ≤ a → + 0 ≤ b → a + b ≡ + 0 → b ≡ + 0
nonneg-+≡0⇒ʳ {a} {b} 0≤a 0≤b eq =
  nonneg-+≡0⇒ˡ 0≤b 0≤a (trans (ZP.+-comm b a) eq)

-- A finite sum of nonnegative terms is zero iff every term is zero.
nonneg-sum≡0⇒allZero : ∀ {n} (f : Fin n → ℤ) → (∀ i → + 0 ≤ f i) → sumℤ f ≡ + 0 → ∀ i → f i ≡ + 0
nonneg-sum≡0⇒allZero {suc n} f nn eq fz =
  nonneg-+≡0⇒ˡ (nn fz) (nonneg-sumℤ (λ i → f (fs i)) (λ i → nn (fs i))) eq
nonneg-sum≡0⇒allZero {suc n} f nn eq (fs i) =
  nonneg-sum≡0⇒allZero (λ i′ → f (fs i′)) (λ i′ → nn (fs i′))
    (nonneg-+≡0⇒ʳ (nn fz) (nonneg-sumℤ (λ i′ → f (fs i′)) (λ i′ → nn (fs i′))) eq) i

allZero⇒sum≡0 : ∀ {n} (f : Fin n → ℤ) → (∀ i → f i ≡ + 0) → sumℤ f ≡ + 0
allZero⇒sum≡0 {zero}  f all = refl
allZero⇒sum≡0 {suc n} f all =
  trans (cong₂ _+_ (all fz) (allZero⇒sum≡0 (λ i → f (fs i)) (λ i → all (fs i)))) (ZP.+-identityˡ (+ 0))

-- The coefficient identity Eto's proof of A.2(b) uses: on n copies indexed by `Fin n`, with a
-- per-copy weight `Φ : A → ℤ` that is nonnegative on the realized values (the support of T, hence
-- of T^⊗n copy by copy — the per-leg weights making up Φ may still be of either sign), the total
-- weight over the n copies is zero iff it is zero on every single copy. This is the index-level
-- form of (T^⊗n)^[0] = (T^[0])^⊗n: a placement `x : Fin n → A` lies in the support of the level-0
-- restriction of the n-fold tensor power iff every component lies in the support of the level-0
-- restriction of the single copy.
level0-pow⇒levels0 : ∀ {n} {A : Set} (Φ : A → ℤ) (nonneg : ∀ a → + 0 ≤ Φ a) (x : Fin n → A) →
  sumℤ (λ i → Φ (x i)) ≡ + 0 → ∀ i → Φ (x i) ≡ + 0
level0-pow⇒levels0 Φ nonneg x eq =
  nonneg-sum≡0⇒allZero (λ i → Φ (x i)) (λ i → nonneg (x i)) eq

levels0⇒level0-pow : ∀ {n} {A : Set} (Φ : A → ℤ) (x : Fin n → A) →
  (∀ i → Φ (x i) ≡ + 0) → sumℤ (λ i → Φ (x i)) ≡ + 0
levels0⇒level0-pow Φ x all = allZero⇒sum≡0 (λ i → Φ (x i)) all

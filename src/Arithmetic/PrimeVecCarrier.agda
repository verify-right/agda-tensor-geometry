{-# OPTIONS --safe --without-K #-}
-- The prime-exponent vectors of `Arithmetic.PrimeVec` as the value carrier of a preflat price
-- (`Arithmetic.Preflat.Over`): a commutative monoid (pointwise ⊕, 𝟎, up to ≐), the log-cone order
-- ≤v as a partial order (antisymmetry: `Arithmetic.PrimeVecSeparator.≤v-antisym`), translation
-- invariance of ≤v, and cancellation of ⊕.
open import Arithmetic.OrderedAbGroup

module Arithmetic.PrimeVecCarrier (G : OrderedAbGroup) where

open import Algebra.Bundles using (AbelianGroup; CommutativeMonoid)
open import Relation.Binary.Structures using (IsPartialOrder; IsPreorder)
open import Arithmetic.PrimeVec G
open import Arithmetic.PrimeVecSeparator G using (≤v-antisym)
open import Algebra.Properties.Group (AbelianGroup.group (OrderedAbGroup.abGroup G)) using (∙-cancelˡ)
open import Data.Product.Base using (_,_)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (_∷_; [])
import Data.Nat.Base as ℕ
open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat.Primality using (prime?)
open import Data.Nat.Primality using (Prime)
import Relation.Binary.PropositionalEquality as PE
open import Arithmetic.PrimeExponent using (pv; ifPrime)

open OrderedAbGroup G
open Laws G
open import Relation.Binary.Reasoning.Setoid setoid

vecMonoid : CommutativeMonoid _ _
vecMonoid = AbelianGroup.commutativeMonoid vecGroup

vec-isPartialOrder : IsPartialOrder _≐_ _≤v_
vec-isPartialOrder = record
  { isPreorder = record
    { isEquivalence = AbelianGroup.isEquivalence vecGroup
    ; reflexive = ≤v-≐
    ; trans = ≤v-trans }
  ; antisym = ≤v-antisym }

-- x ≤ y and u ≤ v give x ⊕ u ≤ y ⊕ v.
⊕-mono-≤v : ∀ {x y u v} → x ≤v y → u ≤v v → (x ⊕ u) ≤v (y ⊕ v)
⊕-mono-≤v {x} {y} {u} {v} xy uv =
  ≤v-trans (≤v-translate u xy) (≤v-trans (≤v-≐ (λ p → comm (y p) (u p))) (≤v-trans (≤v-translate y uv) (≤v-≐ (λ p → comm (v p) (y p)))))

⊕-cancelˡ : ∀ {x y z} → x ⊕ y ≐ x ⊕ z → y ≐ z
⊕-cancelˡ {x} {y} {z} e p = ∙-cancelˡ (x p) (y p) (z p) (e p)

-- One generator: for 1 ≤ m ≤ n and P c,  c·λ(m) ≤ c·λ(n).
lam-mono : ∀ {c m n} → P c → 1 ℕ.≤ m → m ℕ.≤ n → lam c m ≤v lam c n
lam-mono {c} {m} {n} pc 1≤m m≤n =
  (c , n , m) ∷ [] , (pc , 1≤m , m≤n) ∷ [] , λ p → sym (restore (lam c n p) (lam c m p))
  where
  -- b ∙ ((a ∙ b⁻¹) ∙ ε) ≈ a
  restore : ∀ a b → b ∙ ((a ∙ b ⁻¹) ∙ ε) ≈ a
  restore a b = begin
    b ∙ ((a ∙ b ⁻¹) ∙ ε) ≈⟨ ∙-cong refl (identityʳ _) ⟩
    b ∙ (a ∙ b ⁻¹)       ≈⟨ ∙-cong refl (comm a (b ⁻¹)) ⟩
    b ∙ (b ⁻¹ ∙ a)       ≈⟨ sym (assoc b (b ⁻¹) a) ⟩
    (b ∙ b ⁻¹) ∙ a       ≈⟨ ∙-cong (inverseʳ b) refl ⟩
    ε ∙ a                ≈⟨ identityˡ a ⟩
    a                    ∎

-- c·λ(0) = 0 (λ(0) = 0 by convention).
lam-0 : ∀ c → lam c 0 ≐ 𝟎
lam-0 c p = ·-ℕ-cong (pv-0 p) c
  where
  ifPrime-0 : ∀ {q} (d : Dec (Prime q)) → ifPrime d 0 PE.≡ 0
  ifPrime-0 (yes _) = PE.refl
  ifPrime-0 (no _)  = PE.refl
  pv-0 : ∀ q → pv q 0 PE.≡ 0
  pv-0 ℕ.zero = PE.refl
  pv-0 (ℕ.suc ℕ.zero) = PE.refl
  pv-0 (ℕ.suc (ℕ.suc q)) = ifPrime-0 (prime? (ℕ.suc (ℕ.suc q)))

-- c·λ(m·n) = c·λ(m) + c·λ(n) for m, n ≥ 1.
lam-mul′ : ∀ c {m n} → 1 ℕ.≤ m → 1 ℕ.≤ n → lam c (m ℕ.* n) ≐ lam c m ⊕ lam c n
lam-mul′ c {ℕ.suc a} {ℕ.suc b} _ _ = lam-mul c a b

lam-≡ : ∀ c {m n} → m PE.≡ n → lam c m ≐ lam c n
lam-≡ c PE.refl p = refl

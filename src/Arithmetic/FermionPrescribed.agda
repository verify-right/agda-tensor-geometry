{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionPrescribed where

-- Fixed-degree occupation states with one prescribed mode.
--
-- A state x : State Q of degree ℓ is an ℓ-element subset of the modes
-- {0, ..., Q-1}; mode i is occupied when lookup x i ≡ true.
--
--   * `occupying i`: for 0 < ℓ ≤ Q, a degree-ℓ state that occupies mode i.
--   * `vacating i`:  for ℓ < Q, a degree-ℓ state that leaves mode i vacant.
--   * `occupying-necessary`, `vacating-necessary`: these hypotheses are also
--     necessary, so both constructions use the weakest possible assumptions.
--   * `toBasis`, `fromBasis`: the same data as a label in `Basis Q ℓ`.
--
-- Construction: occupy the first k modes of the remaining Q-1 modes and
-- insert the prescribed bit b at position i. Insertion anywhere changes the
-- degree as insertion at the head does (`degree-insertAt`), so the result has
-- degree k + 1 for b = true and k for b = false.

open import Arithmetic.FermionBasis using (State; degree; Basis; decode; weight; complete)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤n⇒m≤1+n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using ([]; _∷_; lookup; replicate; insertAt)
open import Data.Vec.Properties using (insertAt-lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; subst)

private variable n k : ℕ

------------------------------------------------------------------------
-- Specification

-- A degree-ℓ state of Q modes whose mode i is b.
Prescribed : (Q ℓ : ℕ) → Fin Q → Bool → Set
Prescribed Q ℓ i b = Σ (State Q) λ x → degree x ≡ ℓ × lookup x i ≡ b

-- The same data as a basis label of the degree-ℓ sector.
PrescribedBasis : (Q ℓ : ℕ) → Fin Q → Bool → Set
PrescribedBasis Q ℓ i b = Σ (Basis Q ℓ) λ t → lookup (decode {Q} {ℓ} t) i ≡ b

toBasis : ∀ {Q ℓ} {i : Fin Q} {b : Bool} → Prescribed Q ℓ i b → PrescribedBasis Q ℓ i b
toBasis {i = i} (x , e , o) =
  proj₁ (complete x e) , trans (cong (λ y → lookup y i) (proj₂ (complete x e))) o

fromBasis : ∀ {Q ℓ} {i : Fin Q} {b : Bool} → PrescribedBasis Q ℓ i b → Prescribed Q ℓ i b
fromBasis {Q} {ℓ} (t , o) = decode {Q} {ℓ} t , weight {Q} {ℓ} t , o

------------------------------------------------------------------------
-- Degree laws

degree-replicate : ∀ n → degree (replicate n false) ≡ 0
degree-replicate 0       = refl
degree-replicate (suc n) = degree-replicate n

-- Inserting b at any position changes the degree as inserting it at the head.
degree-insertAt : (x : State n) (i : Fin (suc n)) (b : Bool) →
                  degree (insertAt x i b) ≡ degree (b ∷ x)
degree-insertAt x           zero    b     = refl
degree-insertAt (false ∷ x) (suc i) false = degree-insertAt x i false
degree-insertAt (false ∷ x) (suc i) true  = degree-insertAt x i true
degree-insertAt (true ∷ x)  (suc i) false = cong suc (degree-insertAt x i false)
degree-insertAt (true ∷ x)  (suc i) true  = cong suc (degree-insertAt x i true)

degree-≤ : (x : State n) → degree x ≤ n
degree-≤ []          = z≤n
degree-≤ (false ∷ x) = m≤n⇒m≤1+n (degree-≤ x)
degree-≤ (true ∷ x)  = s≤s (degree-≤ x)

------------------------------------------------------------------------
-- Construction

-- The state occupying exactly the first k of n modes.
front : k ≤ n → State n
front {n = n} z≤n = replicate n false
front (s≤s p)     = true ∷ front p

degree-front : (p : k ≤ n) → degree (front p) ≡ k
degree-front {n = n} z≤n = degree-replicate n
degree-front (s≤s p)     = cong suc (degree-front p)

occupying : ∀ {Q ℓ} (i : Fin Q) → 0 < ℓ → ℓ ≤ Q → Prescribed Q ℓ i true
occupying i (s≤s z≤n) (s≤s p) =
  insertAt (front p) i true ,
  trans (degree-insertAt (front p) i true) (cong suc (degree-front p)) ,
  insertAt-lookup (front p) i true

vacating : ∀ {Q ℓ} (i : Fin Q) → ℓ < Q → Prescribed Q ℓ i false
vacating i (s≤s p) =
  insertAt (front p) i false ,
  trans (degree-insertAt (front p) i false) (degree-front p) ,
  insertAt-lookup (front p) i false

------------------------------------------------------------------------
-- Necessity of the hypotheses

occupied-positive : (x : State n) (i : Fin n) → lookup x i ≡ true → 0 < degree x
occupied-positive (true ∷ x)  zero    _ = s≤s z≤n
occupied-positive (true ∷ x)  (suc i) _ = s≤s z≤n
occupied-positive (false ∷ x) (suc i) o = occupied-positive x i o

vacant-below : (x : State n) (i : Fin n) → lookup x i ≡ false → degree x < n
vacant-below (false ∷ x) zero    _ = s≤s (degree-≤ x)
vacant-below (false ∷ x) (suc i) o = m≤n⇒m≤1+n (vacant-below x i o)
vacant-below (true ∷ x)  (suc i) o = s≤s (vacant-below x i o)

occupying-necessary : ∀ {Q ℓ} {i : Fin Q} → Prescribed Q ℓ i true → 0 < ℓ × ℓ ≤ Q
occupying-necessary {i = i} (x , e , o) =
  subst (0 <_) e (occupied-positive x i o) , subst (_≤ _) e (degree-≤ x)

vacating-necessary : ∀ {Q ℓ} {i : Fin Q} → Prescribed Q ℓ i false → ℓ < Q
vacating-necessary {i = i} (x , e , o) = subst (_< _) e (vacant-below x i o)

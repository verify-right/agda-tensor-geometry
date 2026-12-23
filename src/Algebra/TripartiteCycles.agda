{-# OPTIONS --safe --without-K #-}
-- The table group D_Ω is the cycle group Z₂ of the tripartite complex, and the fibre over fixed margins.
--
-- Fix a support Ω ⊆ X₁×X₂×X₃ (a Boolean predicate).  A *table* on Ω is T : X₁×X₂×X₃ → ℤ vanishing off Ω.
-- Write D_Ω for the differences U − V of non-negative tables on Ω with identical pairwise margins.
--
--  * `difference⇒cycle`, `cycle⇒difference`: T ∈ D_Ω ⇔ T is supported on Ω and all three margins vanish
--    (T is a 2-cycle).  The complex has no 3-simplices, so H₂ = Z₂ and Φ_Ω : D_Ω → H₂(C_Ω; ℤ) is the identity
--    on coefficients.  (⇒ : margins are additive; ⇐ : U = T⁺, V = T⁻.)
--  * `fibre⇒`, `fibre⇐`: for a non-negative table V on Ω and a cycle T on Ω, V + T is a non-negative table with
--    the margins of V iff V + T ≥ 0; every non-negative table with the margins of V arises this way.
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology, Thm 2.0.
open import Data.Bool.Base using (Bool; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ)
module Algebra.TripartiteCycles (a b c : ℕ) (Ω : Fin a → Fin b → Fin c → Bool) where

open import Data.Integer.Base using (ℤ; +_; -_; _+_; _-_; _≤_; +≤+; -[1+_])
open import Data.Integer.Properties using (+-identityʳ; +-inverseʳ; m-n≡0⇒m≡n)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Base using (z≤n)
open import Data.Product.Base using (_×_; _,_; Σ-syntax; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.TripartiteMargins a b c

Supported : Table → Set
Supported T = ∀ x y z → Ω x y z ≡ false → T x y z ≡ + 0

Nonneg : Table → Set
Nonneg T = ∀ x y z → + 0 ≤ T x y z

ZeroMargins : Table → Set
ZeroMargins T = (∀ y z → M₁ T y z ≡ + 0) × (∀ x z → M₂ T x z ≡ + 0) × (∀ x y → M₃ T x y ≡ + 0)

SameMargins : Table → Table → Set
SameMargins U V = (∀ y z → M₁ U y z ≡ M₁ V y z) × (∀ x z → M₂ U x z ≡ M₂ V x z) × (∀ x y → M₃ U x y ≡ M₃ V x y)

_⊕_ _⊖_ : Table → Table → Table
(U ⊕ V) x y z = U x y z + V x y z
(U ⊖ V) x y z = U x y z - V x y z

-- 2-cycles supported on Ω.
Cycle : Table → Set
Cycle T = Supported T × ZeroMargins T

-- Differences of non-negative tables on Ω with equal margins.
record Difference (T : Table) : Set where
  field
    U V : Table
    nonneg-U : Nonneg U
    nonneg-V : Nonneg V
    supp-U : Supported U
    supp-V : Supported V
    margins : SameMargins U V
    equal : ∀ x y z → T x y z ≡ U x y z - V x y z

private
  rearr- : ∀ p q r s → (p - q) + (r - s) ≡ (p + r) - (q + s)
  rearr- = solve-∀

  rearr+ : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
  rearr+ = solve-∀

Sum-sub : ∀ n (f g : Fin n → ℤ) → Sum n (λ i → f i - g i) ≡ Sum n f - Sum n g
Sum-sub ℕ.zero f g = refl
Sum-sub (ℕ.suc n) f g = trans (cong (λ t → (f zero - g zero) + t) (Sum-sub n (λ i → f (suc i)) (λ i → g (suc i))))
  (rearr- (f zero) (g zero) (Sum n (λ i → f (suc i))) (Sum n (λ i → g (suc i))))

Sum-+ : ∀ n (f g : Fin n → ℤ) → Sum n (λ i → f i + g i) ≡ Sum n f + Sum n g
Sum-+ ℕ.zero f g = refl
Sum-+ (ℕ.suc n) f g = trans (cong (λ t → (f zero + g zero) + t) (Sum-+ n (λ i → f (suc i)) (λ i → g (suc i))))
  (rearr+ (f zero) (g zero) (Sum n (λ i → f (suc i))) (Sum n (λ i → g (suc i))))

sub-zero⇒eq : ∀ {p q} → p - q ≡ + 0 → p ≡ q
sub-zero⇒eq = m-n≡0⇒m≡n _ _

eq⇒sub-zero : ∀ {p q} → p ≡ q → p - q ≡ + 0
eq⇒sub-zero {p} refl = +-inverseʳ p

-- Differences with equal margins are cycles.
difference⇒cycle : ∀ {T} → Difference T → Cycle T
difference⇒cycle {T} D = supp , z₁ , z₂ , z₃
  where
  open Difference D
  supp : Supported T
  supp x y z h = trans (equal x y z) (cong₂ _-_ (supp-U x y z h) (supp-V x y z h))
  z₁ : ∀ y z → M₁ T y z ≡ + 0
  z₁ y z = trans (Sum-cong a (λ x → equal x y z)) (trans (Sum-sub a _ _) (eq⇒sub-zero (proj₁ margins y z)))
  z₂ : ∀ x z → M₂ T x z ≡ + 0
  z₂ x z = trans (Sum-cong b (λ y → equal x y z)) (trans (Sum-sub b _ _) (eq⇒sub-zero (proj₁ (proj₂ margins) x z)))
  z₃ : ∀ x y → M₃ T x y ≡ + 0
  z₃ x y = trans (Sum-cong c (λ z → equal x y z)) (trans (Sum-sub c _ _) (eq⇒sub-zero (proj₂ (proj₂ margins) x y)))

-- Positive and negative parts.
pos neg : ℤ → ℤ
pos (+ n) = + n
pos -[1+ n ] = + 0
neg (+ n) = + 0
neg -[1+ n ] = + ℕ.suc n

pos-neg : ∀ t → pos t - neg t ≡ t
pos-neg (+ n) = +-identityʳ (+ n)
pos-neg -[1+ n ] = refl

pos-nonneg : ∀ t → + 0 ≤ pos t
pos-nonneg (+ n) = +≤+ z≤n
pos-nonneg -[1+ n ] = +≤+ z≤n
neg-nonneg : ∀ t → + 0 ≤ neg t
neg-nonneg (+ n) = +≤+ z≤n
neg-nonneg -[1+ n ] = +≤+ z≤n

pos-zero : ∀ {t} → t ≡ + 0 → pos t ≡ + 0
pos-zero refl = refl

neg-zero : ∀ {t} → t ≡ + 0 → neg t ≡ + 0
neg-zero refl = refl

-- A cycle is T⁺ − T⁻ with equal margins.
cycle⇒difference : ∀ {T} → Cycle T → Difference T
cycle⇒difference {T} (supp , z₁ , z₂ , z₃) = record
  { U = U
  ; V = V
  ; nonneg-U = λ x y z → pos-nonneg (T x y z)
  ; nonneg-V = λ x y z → neg-nonneg (T x y z)
  ; supp-U = λ x y z h → pos-zero (supp x y z h)
  ; supp-V = λ x y z h → neg-zero (supp x y z h)
  ; margins = m₁ , m₂ , m₃
  ; equal = λ x y z → sym (pos-neg (T x y z))
  }
  where
  U V : Table
  U x y z = pos (T x y z)
  V x y z = neg (T x y z)
  m₁ : ∀ y z → M₁ U y z ≡ M₁ V y z
  m₁ y z = sub-zero⇒eq (trans (sym (Sum-sub a _ _)) (trans (Sum-cong a (λ x → pos-neg (T x y z))) (z₁ y z)))
  m₂ : ∀ x z → M₂ U x z ≡ M₂ V x z
  m₂ x z = sub-zero⇒eq (trans (sym (Sum-sub b _ _)) (trans (Sum-cong b (λ y → pos-neg (T x y z))) (z₂ x z)))
  m₃ : ∀ x y → M₃ U x y ≡ M₃ V x y
  m₃ x y = sub-zero⇒eq (trans (sym (Sum-sub c _ _)) (trans (Sum-cong c (λ z → pos-neg (T x y z))) (z₃ x y)))

------------------------------------------------------------------------
-- Fibre over fixed margins

-- V + T has the margins of V, and is supported on Ω; it is admissible iff non-negative.
fibre⇒ : ∀ {V T} → Supported V → Cycle T → Supported (V ⊕ T) × SameMargins (V ⊕ T) V
fibre⇒ {V} {T} sv (st , z₁ , z₂ , z₃) =
  (λ x y z h → trans (cong₂ _+_ (sv x y z h) (st x y z h)) refl) ,
  (λ y z → trans (Sum-+ a _ _) (trans (cong (λ t → M₁ V y z + t) (z₁ y z)) (+-identityʳ _))) ,
  (λ x z → trans (Sum-+ b _ _) (trans (cong (λ t → M₂ V x z + t) (z₂ x z)) (+-identityʳ _))) ,
  (λ x y → trans (Sum-+ c _ _) (trans (cong (λ t → M₃ V x y + t) (z₃ x y)) (+-identityʳ _)))

-- Every table U supported on Ω with the margins of V is V + T for the cycle T = U − V.
fibre⇐ : ∀ {V U} → Supported V → Supported U → SameMargins U V →
  Cycle (U ⊖ V) × (∀ x y z → U x y z ≡ (V ⊕ (U ⊖ V)) x y z)
fibre⇐ {V} {U} sv su (m₁ , m₂ , m₃) =
  ((λ x y z h → cong₂ _-_ (su x y z h) (sv x y z h)) ,
   (λ y z → trans (Sum-sub a _ _) (eq⇒sub-zero (m₁ y z))) ,
   (λ x z → trans (Sum-sub b _ _) (eq⇒sub-zero (m₂ x z))) ,
   (λ x y → trans (Sum-sub c _ _) (eq⇒sub-zero (m₃ x y)))) ,
  (λ x y z → sym (restore (V x y z) (U x y z)))
  where
  restore : ∀ v u → v + (u - v) ≡ u
  restore = solve-∀

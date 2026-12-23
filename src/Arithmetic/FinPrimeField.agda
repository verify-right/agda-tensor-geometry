{-# OPTIONS --safe --without-K #-}
-- The prime field 𝔽_p on `Fin p`, p = k + 2 prime, with propositional equality.
--
-- `Prime.Field` (agda-number-theory) proves that ℤ/p, represented by ℕ modulo `_≈_`, is a field. The linear-algebra
-- library (`LinearAlgebra.RankMono`, `RankTranspose`, `DiagonalNullity`, …) takes a field on `Fin q` with `_≡_`.
-- This module transfers the first to the second along `toℕ`. The operations are `reduce (toℕ a ∘ toℕ b)` with
-- `reduce n = fromℕ< (n % p < p)`. Then `toℕ` is a ring homomorphism up to `_≈_` (`add-hom`, `mul-hom`, …) and
-- injective on `Fin p` up to `_≈_` (`fin-eq`), so each ring law of `Fin p` follows from the law of `Modular.Ring`.
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module Arithmetic.FinPrimeField (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (_+_; _*_; _<_; s≤s; z≤n)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as Fin
open import Data.Product.Base using (_,_; Σ)
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation using (¬_)
import Modular.Ring k as M
import Prime.Field k prime as PF
open import Modular.Base using (normalize)

private
  p : ℕ
  p = modulus k

  module R = CommutativeRing M.commutativeRing
  open M using (_≈_; canonical-unique)

F : Set
F = Fin p

-- Reduction into the canonical range, and its correctness.
reduce : ℕ → F
reduce n = fromℕ< (m%n<n n p)

reduce-≈ : ∀ n → toℕ (reduce n) ≈ n
reduce-≈ n = subst (λ x → x ≈ n) (sym (Fin.toℕ-fromℕ< (m%n<n n p))) (M.normalize-correct n)

-- `toℕ` reflects `_≈_`: two residues in `Fin p` with congruent values are equal.
fin-eq : ∀ {a b : F} → toℕ a ≈ toℕ b → a ≡ b
fin-eq {a} {b} h = Fin.toℕ-injective (canonical-unique (toℕ a) (toℕ b) (Fin.toℕ<n a) (Fin.toℕ<n b) h)

_⊕_ _⊗_ : F → F → F
a ⊕ b = reduce (toℕ a + toℕ b)
a ⊗ b = reduce (toℕ a * toℕ b)

⊖_ : F → F
⊖ a = reduce (M.negative (toℕ a))

𝟘 𝟙 : F
𝟘 = reduce 0
𝟙 = reduce 1

infixl 6 _⊕_
infixl 7 _⊗_

private
  ⟦_⟧ : F → ℕ
  ⟦_⟧ = toℕ

  -- `_≈_` hidden behind an abstract wrapper, so that unification never unfolds the remainder arithmetic.
  abstract
    infix 4 _≋_
    _≋_ : ℕ → ℕ → Set
    _≋_ = _≈_

    ≋-in : ∀ {x y} → x ≈ y → x ≋ y
    ≋-in h = h

    ≋-out : ∀ {x y} → x ≋ y → x ≈ y
    ≋-out h = h

  ≋-setoid : Setoid _ _
  ≋-setoid = record
    { Carrier = ℕ ; _≈_ = _≋_
    ; isEquivalence = record
      { refl = λ {x} → ≋-in (R.refl {x}) ; sym = λ {x} {y} h → ≋-in (R.sym {x} {y} (≋-out h))
      ; trans = λ {x} {y} {z} h g → ≋-in (R.trans {x} {y} {z} (≋-out h) (≋-out g)) } }

  open import Relation.Binary.Reasoning.Setoid ≋-setoid

  symᵃ : ∀ {x y} → x ≋ y → y ≋ x
  symᵃ {x} {y} h = ≋-in (R.sym {x} {y} (≋-out h))

  add-hom : ∀ a b → ⟦ a ⊕ b ⟧ ≋ ⟦ a ⟧ + ⟦ b ⟧
  add-hom a b = ≋-in (reduce-≈ (⟦ a ⟧ + ⟦ b ⟧))
  mul-hom : ∀ a b → ⟦ a ⊗ b ⟧ ≋ ⟦ a ⟧ * ⟦ b ⟧
  mul-hom a b = ≋-in (reduce-≈ (⟦ a ⟧ * ⟦ b ⟧))
  neg-hom : ∀ a → ⟦ ⊖ a ⟧ ≋ M.negative ⟦ a ⟧
  neg-hom a = ≋-in (reduce-≈ (M.negative ⟦ a ⟧))
  zero-hom : ⟦ 𝟘 ⟧ ≋ 0
  zero-hom = ≋-in (reduce-≈ 0)
  one-hom : ⟦ 𝟙 ⟧ ≋ 1
  one-hom = ≋-in (reduce-≈ 1)

  +ˡ : ∀ {x u} y → x ≋ u → x + y ≋ u + y
  +ˡ {x} {u} y h = ≋-in (R.+-cong {x} {u} {y} {y} (≋-out h) (R.refl {y}))
  +ʳ : ∀ x {y v} → y ≋ v → x + y ≋ x + v
  +ʳ x {y} {v} h = ≋-in (R.+-cong {x} {x} {y} {v} (R.refl {x}) (≋-out h))
  *ˡ : ∀ {x u} y → x ≋ u → x * y ≋ u * y
  *ˡ {x} {u} y h = ≋-in (R.*-cong {x} {u} {y} {y} (≋-out h) (R.refl {y}))
  *ʳ : ∀ x {y v} → y ≋ v → x * y ≋ x * v
  *ʳ x {y} {v} h = ≋-in (R.*-cong {x} {x} {y} {v} (R.refl {x}) (≋-out h))

  +-assocᵃ : ∀ x y z → (x + y) + z ≋ x + (y + z)
  +-assocᵃ x y z = ≋-in (R.+-assoc x y z)
  +-commᵃ : ∀ x y → x + y ≋ y + x
  +-commᵃ x y = ≋-in (R.+-comm x y)
  +-identityˡᵃ : ∀ x → 0 + x ≋ x
  +-identityˡᵃ x = ≋-in (R.+-identityˡ x)
  -‿inverseˡᵃ : ∀ x → M.negative x + x ≋ 0
  -‿inverseˡᵃ x = ≋-in (R.-‿inverseˡ x)
  *-assocᵃ : ∀ x y z → (x * y) * z ≋ x * (y * z)
  *-assocᵃ x y z = ≋-in (R.*-assoc x y z)
  *-commᵃ : ∀ x y → x * y ≋ y * x
  *-commᵃ x y = ≋-in (R.*-comm x y)
  *-identityˡᵃ : ∀ x → 1 * x ≋ x
  *-identityˡᵃ x = ≋-in (R.*-identityˡ x)
  distribˡᵃ : ∀ x y z → x * (y + z) ≋ x * y + x * z
  distribˡᵃ x y z = ≋-in (R.distribˡ x y z)

  fin-eqᵃ : ∀ {a b : F} → ⟦ a ⟧ ≋ ⟦ b ⟧ → a ≡ b
  fin-eqᵃ h = fin-eq (≋-out h)

  ⊕-cong : ∀ {a b c d : F} → a ≡ b → c ≡ d → a ⊕ c ≡ b ⊕ d
  ⊕-cong refl refl = refl
  ⊗-cong : ∀ {a b c d : F} → a ≡ b → c ≡ d → a ⊗ c ≡ b ⊗ d
  ⊗-cong refl refl = refl

  assoc-+ : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
  assoc-+ a b c = fin-eqᵃ (begin
    ⟦ (a ⊕ b) ⊕ c ⟧ ≈⟨ add-hom (a ⊕ b) c ⟩
    ⟦ a ⊕ b ⟧ + ⟦ c ⟧ ≈⟨ +ˡ ⟦ c ⟧ (add-hom a b) ⟩
    (⟦ a ⟧ + ⟦ b ⟧) + ⟦ c ⟧ ≈⟨ +-assocᵃ ⟦ a ⟧ ⟦ b ⟧ ⟦ c ⟧ ⟩
    ⟦ a ⟧ + (⟦ b ⟧ + ⟦ c ⟧) ≈⟨ +ʳ ⟦ a ⟧ (symᵃ (add-hom b c)) ⟩
    ⟦ a ⟧ + ⟦ b ⊕ c ⟧ ≈⟨ symᵃ (add-hom a (b ⊕ c)) ⟩
    ⟦ a ⊕ (b ⊕ c) ⟧ ∎)

  comm-+ : ∀ a b → a ⊕ b ≡ b ⊕ a
  comm-+ a b = fin-eqᵃ (begin
    ⟦ a ⊕ b ⟧ ≈⟨ add-hom a b ⟩
    ⟦ a ⟧ + ⟦ b ⟧ ≈⟨ +-commᵃ ⟦ a ⟧ ⟦ b ⟧ ⟩
    ⟦ b ⟧ + ⟦ a ⟧ ≈⟨ symᵃ (add-hom b a) ⟩
    ⟦ b ⊕ a ⟧ ∎)

  identityˡ-+ : ∀ a → 𝟘 ⊕ a ≡ a
  identityˡ-+ a = fin-eqᵃ (begin
    ⟦ 𝟘 ⊕ a ⟧ ≈⟨ add-hom 𝟘 a ⟩
    ⟦ 𝟘 ⟧ + ⟦ a ⟧ ≈⟨ +ˡ ⟦ a ⟧ zero-hom ⟩
    0 + ⟦ a ⟧ ≈⟨ +-identityˡᵃ ⟦ a ⟧ ⟩
    ⟦ a ⟧ ∎)

  inverseˡ-+ : ∀ a → (⊖ a) ⊕ a ≡ 𝟘
  inverseˡ-+ a = fin-eqᵃ (begin
    ⟦ (⊖ a) ⊕ a ⟧ ≈⟨ add-hom (⊖ a) a ⟩
    ⟦ ⊖ a ⟧ + ⟦ a ⟧ ≈⟨ +ˡ ⟦ a ⟧ (neg-hom a) ⟩
    M.negative ⟦ a ⟧ + ⟦ a ⟧ ≈⟨ -‿inverseˡᵃ ⟦ a ⟧ ⟩
    0 ≈⟨ symᵃ zero-hom ⟩
    ⟦ 𝟘 ⟧ ∎)

  ⊖-cong : ∀ {a b} → a ≡ b → ⊖ a ≡ ⊖ b
  ⊖-cong refl = refl

  assoc-* : ∀ a b c → (a ⊗ b) ⊗ c ≡ a ⊗ (b ⊗ c)
  assoc-* a b c = fin-eqᵃ (begin
    ⟦ (a ⊗ b) ⊗ c ⟧ ≈⟨ mul-hom (a ⊗ b) c ⟩
    ⟦ a ⊗ b ⟧ * ⟦ c ⟧ ≈⟨ *ˡ ⟦ c ⟧ (mul-hom a b) ⟩
    (⟦ a ⟧ * ⟦ b ⟧) * ⟦ c ⟧ ≈⟨ *-assocᵃ ⟦ a ⟧ ⟦ b ⟧ ⟦ c ⟧ ⟩
    ⟦ a ⟧ * (⟦ b ⟧ * ⟦ c ⟧) ≈⟨ *ʳ ⟦ a ⟧ (symᵃ (mul-hom b c)) ⟩
    ⟦ a ⟧ * ⟦ b ⊗ c ⟧ ≈⟨ symᵃ (mul-hom a (b ⊗ c)) ⟩
    ⟦ a ⊗ (b ⊗ c) ⟧ ∎)

  comm-* : ∀ a b → a ⊗ b ≡ b ⊗ a
  comm-* a b = fin-eqᵃ (begin
    ⟦ a ⊗ b ⟧ ≈⟨ mul-hom a b ⟩
    ⟦ a ⟧ * ⟦ b ⟧ ≈⟨ *-commᵃ ⟦ a ⟧ ⟦ b ⟧ ⟩
    ⟦ b ⟧ * ⟦ a ⟧ ≈⟨ symᵃ (mul-hom b a) ⟩
    ⟦ b ⊗ a ⟧ ∎)

  identityˡ-* : ∀ a → 𝟙 ⊗ a ≡ a
  identityˡ-* a = fin-eqᵃ (begin
    ⟦ 𝟙 ⊗ a ⟧ ≈⟨ mul-hom 𝟙 a ⟩
    ⟦ 𝟙 ⟧ * ⟦ a ⟧ ≈⟨ *ˡ ⟦ a ⟧ one-hom ⟩
    1 * ⟦ a ⟧ ≈⟨ *-identityˡᵃ ⟦ a ⟧ ⟩
    ⟦ a ⟧ ∎)

  distribˡ : ∀ a b c → a ⊗ (b ⊕ c) ≡ (a ⊗ b) ⊕ (a ⊗ c)
  distribˡ a b c = fin-eqᵃ (begin
    ⟦ a ⊗ (b ⊕ c) ⟧ ≈⟨ mul-hom a (b ⊕ c) ⟩
    ⟦ a ⟧ * ⟦ b ⊕ c ⟧ ≈⟨ *ʳ ⟦ a ⟧ (add-hom b c) ⟩
    ⟦ a ⟧ * (⟦ b ⟧ + ⟦ c ⟧) ≈⟨ distribˡᵃ ⟦ a ⟧ ⟦ b ⟧ ⟦ c ⟧ ⟩
    ⟦ a ⟧ * ⟦ b ⟧ + ⟦ a ⟧ * ⟦ c ⟧ ≈⟨ +ˡ (⟦ a ⟧ * ⟦ c ⟧) (symᵃ (mul-hom a b)) ⟩
    ⟦ a ⊗ b ⟧ + ⟦ a ⟧ * ⟦ c ⟧ ≈⟨ +ʳ ⟦ a ⊗ b ⟧ (symᵃ (mul-hom a c)) ⟩
    ⟦ a ⊗ b ⟧ + ⟦ a ⊗ c ⟧ ≈⟨ symᵃ (add-hom (a ⊗ b) (a ⊗ c)) ⟩
    ⟦ (a ⊗ b) ⊕ (a ⊗ c) ⟧ ∎)

  identityʳ-+ : ∀ a → a ⊕ 𝟘 ≡ a
  identityʳ-+ a = trans (comm-+ a 𝟘) (identityˡ-+ a)
  inverseʳ-+ : ∀ a → a ⊕ (⊖ a) ≡ 𝟘
  inverseʳ-+ a = trans (comm-+ a (⊖ a)) (inverseˡ-+ a)
  identityʳ-* : ∀ a → a ⊗ 𝟙 ≡ a
  identityʳ-* a = trans (comm-* a 𝟙) (identityˡ-* a)
  distribʳ : ∀ a b c → (b ⊕ c) ⊗ a ≡ (b ⊗ a) ⊕ (c ⊗ a)
  distribʳ a b c = trans (comm-* (b ⊕ c) a)
    (trans (distribˡ a b c) (⊕-cong (comm-* a b) (comm-* a c)))

open import Algebra.Structures {A = F} _≡_
  using (IsMagma; IsSemigroup; IsMonoid; IsGroup; IsAbelianGroup; IsRing)
open import Relation.Binary.PropositionalEquality using (isEquivalence)

isCommutativeRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙
isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = ⊕-cong }
            ; assoc = assoc-+ }
          ; identity = identityˡ-+ , identityʳ-+ }
        ; inverse = inverseˡ-+ , inverseʳ-+
        ; ⁻¹-cong = ⊖-cong }
      ; comm = comm-+ }
    ; *-cong = ⊗-cong
    ; *-assoc = assoc-*
    ; *-identity = identityˡ-* , identityʳ-*
    ; distrib = distribˡ , distribʳ
    }
  ; *-comm = comm-*
  }
  where open import Data.Product.Base using (_,_)

private
  ≢𝟘⇒≉0 : ∀ {x : F} → x ≢ 𝟘 → ¬ (⟦ x ⟧ ≈ 0)
  ≢𝟘⇒≉0 {x} ne h = ne (fin-eq (R.trans {⟦ x ⟧} {0} {⟦ 𝟘 ⟧} h (R.sym {⟦ 𝟘 ⟧} {0} (≋-out zero-hom))))

-- Every nonzero element has an inverse (`Prime.Field.nonzero-inverse`).
inverse : ∀ x → x ≢ 𝟘 → Σ F (λ y → x ⊗ y ≡ 𝟙)
inverse x ne = from (PF.nonzero-inverse ⟦ x ⟧ (≢𝟘⇒≉0 ne))
  where
  from : Σ ℕ (λ b → (⟦ x ⟧ * b) ≈ 1) → Σ F (λ y → x ⊗ y ≡ 𝟙)
  from (b , xb≈1) = reduce b , fin-eqᵃ (begin
    ⟦ x ⊗ reduce b ⟧ ≈⟨ mul-hom x (reduce b) ⟩
    ⟦ x ⟧ * ⟦ reduce b ⟧ ≈⟨ *ʳ ⟦ x ⟧ (≋-in (reduce-≈ b)) ⟩
    ⟦ x ⟧ * b ≈⟨ ≋-in xb≈1 ⟩
    1 ≈⟨ symᵃ one-hom ⟩
    ⟦ 𝟙 ⟧ ∎)

nontrivial : 𝟙 ≢ 𝟘
nontrivial h = PF.one-nonzero (R.trans {1} {⟦ 𝟙 ⟧} {0}
  (R.sym {⟦ 𝟙 ⟧} {1} (≋-out one-hom))
  (R.trans {⟦ 𝟙 ⟧} {⟦ 𝟘 ⟧} {0} (subst (λ z → ⟦ 𝟙 ⟧ ≈ ⟦ z ⟧) h (R.refl {⟦ 𝟙 ⟧})) (≋-out zero-hom)))

------------------------------------------------------------------------
-- The prime subring: `reduce i` is `i · 1`, and the residues 1, …, p − 1 are the nonzero elements.

reduce-suc : ∀ i → reduce (ℕ.suc i) ≡ reduce i ⊕ 𝟙
reduce-suc i = fin-eqᵃ (begin
  ⟦ reduce (ℕ.suc i) ⟧   ≈⟨ ≋-in (reduce-≈ (ℕ.suc i)) ⟩
  ℕ.suc i                ≈⟨ ≋-in (subst (λ z → ℕ.suc i ≈ z) (sym (NP.+-comm i 1)) (R.refl {ℕ.suc i})) ⟩
  i + 1                  ≈⟨ symᵃ (+ʳ i one-hom) ⟩
  i + ⟦ 𝟙 ⟧              ≈⟨ symᵃ (+ˡ ⟦ 𝟙 ⟧ (≋-in (reduce-≈ i))) ⟩
  ⟦ reduce i ⟧ + ⟦ 𝟙 ⟧   ≈⟨ symᵃ (add-hom (reduce i) 𝟙) ⟩
  ⟦ reduce i ⊕ 𝟙 ⟧       ∎)

reduce-p : reduce p ≡ 𝟘
reduce-p = fin-eqᵃ (begin
  ⟦ reduce p ⟧   ≈⟨ ≋-in (reduce-≈ p) ⟩
  p              ≈⟨ ≋-in (R.sym {0} {p} (subst (λ z → 0 ≈ z) (NP.+-identityʳ p) (M.modulus-shift 0))) ⟩
  0              ≈⟨ symᵃ zero-hom ⟩
  ⟦ 𝟘 ⟧          ∎)

reduce-nonzero : ∀ m → 0 ℕ.< m → m ℕ.< p → reduce m ≢ 𝟘
reduce-nonzero m 0<m m<p h = NP.<⇒≢ 0<m (sym m≡0)
  where
  m≡0 : m ≡ 0
  m≡0 = M.canonical-unique m 0 m<p (s≤s z≤n) (≋-out (begin
    m               ≈⟨ symᵃ (≋-in (reduce-≈ m)) ⟩
    ⟦ reduce m ⟧    ≈⟨ ≋-in (subst (λ z → ⟦ reduce m ⟧ ≈ ⟦ z ⟧) h (R.refl {⟦ reduce m ⟧})) ⟩
    ⟦ 𝟘 ⟧           ≈⟨ ≋-in (≋-out zero-hom) ⟩
    0               ∎))

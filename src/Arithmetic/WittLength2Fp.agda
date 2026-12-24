{-# OPTIONS --safe --without-K #-}
-- W₂(𝔽_p) ≅ ℤ/p² for p = 2 and p = 3, by enumeration.
--
-- Reference: Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5 (W₂(𝔽_p) ≅ ℤ/p²).
-- Φ(x₀,x₁) = (toℕ x₀)^p + p · toℕ x₁ (the ghost component w₁, equal to the Teichmüller lift of x₀ plus p·x₁ mod p²) maps `Fin p × Fin p` to ℕ. For p = 2, 3 the following are decided by
-- exhaustive enumeration of the finite domain (`all?`), with W₂ taken from `Arithmetic.WittLength2CarryInstances`:
--   Φ (a ⊕ b) ≡ Φ a + Φ b   (mod p²),   Φ (a ⊗ b) ≡ Φ a · Φ b   (mod p²),   Φ 𝟙 = 1,   Φ 𝟘 = 0,
--   Φ is injective, and every residue below p² is some Φ a (surjective).
-- Every prime p is covered by `Arithmetic.WittLength2FpIso`, which uses the binomial divisibility
-- `Algebra.Frobenius.prime-divides` (Mathlib `Nat.Prime.dvd_choose_self`) and integer Fermat.
module Arithmetic.WittLength2Fp where

open import Data.Nat.Base using (ℕ; _+_; _*_; _<_)
import Data.Nat.Base as ℕ
open import Data.Nat.DivMod using (_%_)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (all?; any?)
open import Data.Fin.Properties using () renaming (_≟_ to _≟F_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable using (Dec; toWitness; from-yes; _×?_; _→?_)
open import Algebra.Bundles using (CommutativeRing)
open import Modular.Base using (modulus)

open import Level using (0ℓ)
import Arithmetic.WittLength2Carry as WC
import Arithmetic.WittLength2CarryInstances as WI
open import Relation.Binary.PropositionalEquality using (refl)

module Check (k : ℕ) (prime : Prime (modulus k))
             (pick : (R : CommutativeRing 0ℓ 0ℓ) → WC.Carry R) where
  import Arithmetic.FinPrimeField k prime as F

  p : ℕ
  p = modulus k

  Fp : CommutativeRing 0ℓ 0ℓ
  Fp = record
    { Carrier = F.F ; _≈_ = _≡_ ; _+_ = F._⊕_ ; _*_ = F._⊗_ ; -_ = F.⊖_
    ; 0# = F.𝟘 ; 1# = F.𝟙 ; isCommutativeRing = F.isCommutativeRing }

  C : WC.Carry Fp
  C = pick Fp

  private module W = WC Fp
  _⊕′_ _⊗′_ : F.F × F.F → F.F × F.F → F.F × F.F
  _⊕′_ = W._⊕_ C
  _⊗′_ = W._⊗_ C

  F₀ : Set
  F₀ = F.F

  Φ : F₀ → F₀ → ℕ
  Φ x₀ x₁ = toℕ x₀ ℕ.^ modulus k + modulus k * toℕ x₁

  infix 4 _≡[p²]_
  _≡[p²]_ : ℕ → ℕ → Set
  m ≡[p²] n = m % (modulus k * modulus k) ≡ n % (modulus k * modulus k)

  _≟p²_ : ∀ m n → Dec (m ≡[p²] n)
  m ≟p² n = (m % (modulus k * modulus k)) ≟ℕ (n % (modulus k * modulus k))

  all4? : {P : F₀ → F₀ → F₀ → F₀ → Set} → (∀ a b c d → Dec (P a b c d)) → Dec (∀ a b c d → P a b c d)
  all4? dec = all? (λ a → all? (λ b → all? (λ c → all? (λ d → dec a b c d))))

  -- Φ turns the W₂ sum and product into sum and product modulo p².
  ⊕-hom : Set
  ⊕-hom = ∀ a b c d → Φ (proj₁ ((a , b) ⊕′ (c , d))) (proj₂ ((a , b) ⊕′ (c , d))) ≡[p²] (Φ a b + Φ c d)

  ⊗-hom : Set
  ⊗-hom = ∀ a b c d → Φ (proj₁ ((a , b) ⊗′ (c , d))) (proj₂ ((a , b) ⊗′ (c , d))) ≡[p²] (Φ a b * Φ c d)

  injective : Set
  injective = ∀ a b c d → Φ a b ≡[p²] Φ c d → a ≡ c × b ≡ d

  surjective : Set
  surjective = ∀ (n : Fin (modulus k * modulus k)) → ∃₂ λ a b → Φ a b ≡[p²] toℕ n

  ⊕-hom? : Dec ⊕-hom
  ⊕-hom? = all4? (λ a b c d → Φ (proj₁ ((a , b) ⊕′ (c , d))) (proj₂ ((a , b) ⊕′ (c , d))) ≟p² (Φ a b + Φ c d))

  ⊗-hom? : Dec ⊗-hom
  ⊗-hom? = all4? (λ a b c d → Φ (proj₁ ((a , b) ⊗′ (c , d))) (proj₂ ((a , b) ⊗′ (c , d))) ≟p² (Φ a b * Φ c d))

  injective? : Dec injective
  injective? = all4? (λ a b c d → (Φ a b ≟p² Φ c d) →? ((a ≟F c) ×? (b ≟F d)))

  surjective? : Dec surjective
  surjective? = all? (λ n → any? (λ a → any? (λ b → Φ a b ≟p² toℕ n)))

  units : Set
  units = Φ F.𝟙 F.𝟘 ≡[p²] 1 × Φ F.𝟘 F.𝟘 ≡[p²] 0

  units? : Dec units
  units? = (Φ F.𝟙 F.𝟘 ≟p² 1) ×? (Φ F.𝟘 F.𝟘 ≟p² 0)

module P2 where
  prime2 : Prime 2
  prime2 = toWitness {a? = prime? 2} _
  open Check 0 prime2 (λ R → WI.p2 R)

  ⊕-hom-proved : ⊕-hom
  ⊕-hom-proved = from-yes ⊕-hom?
  ⊗-hom-proved : ⊗-hom
  ⊗-hom-proved = from-yes ⊗-hom?
  injective-proved : injective
  injective-proved = from-yes injective?
  surjective-proved : surjective
  surjective-proved = from-yes surjective?
  units-proved : units
  units-proved = from-yes units?

module P3 where
  prime3 : Prime 3
  prime3 = toWitness {a? = prime? 3} _
  open Check 1 prime3 (λ R → WI.p3 R)

  ⊕-hom-proved : ⊕-hom
  ⊕-hom-proved = from-yes ⊕-hom?
  ⊗-hom-proved : ⊗-hom
  ⊗-hom-proved = from-yes ⊗-hom?
  injective-proved : injective
  injective-proved = from-yes injective?
  surjective-proved : surjective
  surjective-proved = from-yes surjective?
  units-proved : units
  units-proved = from-yes units?

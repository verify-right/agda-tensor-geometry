{-# OPTIONS --safe --without-K #-}
-- The ring ℤ_(p) of integers localised at a prime p: the rationals whose denominator is
-- prime to p.
--
-- q ∈ ℤ_(p) is stated without denominators: there are an integer m and a natural number n
-- with p ∤ n and q · n = m (`Local`).  Closure under 0, 1, +, ·, − uses only Euclid's lemma
-- (p ∣ n₁n₂ ⇒ p ∣ n₁ or p ∣ n₂), so `local-subring` is an `IsSubring` of ℚ and `ℤ₍ₚ₎` is the
-- commutative ring `Algebra.SubcommutativeRing.Subring`.  ℤ embeds by `fromℤ`, and every
-- integer prime to p is a unit (`unit`).  ℤ_(p) is the substitute for ℤ_p (p-adic integers) in
-- the local statements of Chen–Yuan: it is constructive, and Cauchy–Binet
-- (`Arithmetic.LocalCauchyBinet`) holds over it because it holds over any commutative ring.
-- Reference: Atiyah–Macdonald, Introduction to Commutative Algebra, Ch. 3 (localisation, Ex. 1.1–3.1).
module Arithmetic.LocalInteger where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Divisibility using (_∣_; ∣1⇒≡1)
open import Data.Nat.Primality using (Prime; euclidsLemma; ¬prime[1])
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as ℚ using (ℚ)
open import Data.Rational.Properties as ℚP using (+-*-commutativeRing)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.RationalInclusion
import Algebra.SubcommutativeRing as Sub

private
  module ℚR = CommutativeRing +-*-commutativeRing
  ιn : ℕ → ℚ
  ιn n = ι (+ n)

module _ (p : ℕ) (pp : Prime p) where

  Local : ℚ → Set
  Local q = Σ[ m ∈ ℤ ] Σ[ n ∈ ℕ ] (¬ p ∣ n) × (q ℚ.* ιn n ≡ ι m)

  private
    ¬p∣1 : ¬ p ∣ 1
    ¬p∣1 d with ∣1⇒≡1 d
    ... | refl = ¬prime[1] pp

    ιn-* : ∀ a b → ιn (a ℕ.* b) ≡ ιn a ℚ.* ιn b
    ιn-* a b = trans (cong ι (ℤP.pos-* a b)) (ι-* (+ a) (+ b))

    ¬p∣* : ∀ {a b} → ¬ p ∣ a → ¬ p ∣ b → ¬ p ∣ (a ℕ.* b)
    ¬p∣* na nb d with euclidsLemma _ _ pp d
    ... | inj₁ x = na x
    ... | inj₂ y = nb y

    lem+ : ∀ x y u v → (x ℚ.+ y) ℚ.* (u ℚ.* v) ≡ (x ℚ.* u) ℚ.* v ℚ.+ (y ℚ.* v) ℚ.* u
    lem+ = solve-∀
    lem* : ∀ x y u v → (x ℚ.* y) ℚ.* (u ℚ.* v) ≡ (x ℚ.* u) ℚ.* (y ℚ.* v)
    lem* = solve-∀
    lemneg : ∀ x u → (ℚ.- x) ℚ.* u ≡ ℚ.- (x ℚ.* u)
    lemneg = solve-∀

    L+ : ∀ {x y} → Local x → Local y → Local (x ℚ.+ y)
    L+ {x} {y} (m₁ , n₁ , c₁ , e₁) (m₂ , n₂ , c₂ , e₂) =
        m₁ ℤ.* + n₂ ℤ.+ m₂ ℤ.* + n₁ , n₁ ℕ.* n₂ , ¬p∣* c₁ c₂
      , trans (cong ((x ℚ.+ y) ℚ.*_) (ιn-* n₁ n₂))
          (trans (lem+ x y (ιn n₁) (ιn n₂))
            (trans (cong₂ (λ a b → a ℚ.* ιn n₂ ℚ.+ b ℚ.* ιn n₁) e₁ e₂)
              (sym (trans (ι-+ (m₁ ℤ.* + n₂) (m₂ ℤ.* + n₁))
                          (cong₂ ℚ._+_ (ι-* m₁ (+ n₂)) (ι-* m₂ (+ n₁)))))))

    L* : ∀ {x y} → Local x → Local y → Local (x ℚ.* y)
    L* {x} {y} (m₁ , n₁ , c₁ , e₁) (m₂ , n₂ , c₂ , e₂) =
        m₁ ℤ.* m₂ , n₁ ℕ.* n₂ , ¬p∣* c₁ c₂
      , trans (cong ((x ℚ.* y) ℚ.*_) (ιn-* n₁ n₂))
          (trans (lem* x y (ιn n₁) (ιn n₂))
            (trans (cong₂ ℚ._*_ e₁ e₂) (sym (ι-* m₁ m₂))))

    L- : ∀ {x} → Local x → Local (ℚ.- x)
    L- {x} (m , n , c , e) =
        ℤ.- m , n , c , trans (lemneg x (ιn n)) (trans (cong ℚ.-_ e) (sym (ι-neg m)))

    L0 : Local ℚ.0ℚ
    L0 = + 0 , 1 , ¬p∣1 , ℚP.*-zeroˡ (ιn 1)

    L1 : Local ℚ.1ℚ
    L1 = + 1 , 1 , ¬p∣1 , ℚP.*-identityˡ (ιn 1)

  local-subring : Sub.IsSubring +-*-commutativeRing Local
  local-subring = record { P-0 = L0 ; P-1 = L1 ; P-+ = λ {x} {y} → L+ {x} {y} ; P-* = λ {x} {y} → L* {x} {y} ; P-neg = λ {x} → L- {x} }

  ℤ₍ₚ₎ : CommutativeRing _ _
  ℤ₍ₚ₎ = Sub.Subring +-*-commutativeRing local-subring

  open Sub +-*-commutativeRing using (_,ₛ_; Sub)

  -- ℤ embeds.
  fromℤ : ℤ → Sub local-subring
  fromℤ z = ι z ,ₛ (z , 1 , ¬p∣1 , ℚP.*-identityʳ (ι z))

  -- An integer prime to p is a unit: 1/n ∈ ℤ_(p).
  unit : ∀ k → ¬ p ∣ suc k → Σ[ x ∈ Sub local-subring ]
           (Sub.val x ℚ.* ι (+ suc k) ≡ ℚ.1ℚ)
  unit k c = ((ℚ.1/ ι (+ suc k)) ,ₛ (+ 1 , suc k , c , ℚP.*-inverseˡ (ι (+ suc k))))
           , ℚP.*-inverseˡ (ι (+ suc k))

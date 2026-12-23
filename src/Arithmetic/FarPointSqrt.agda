{-# OPTIONS --safe --without-K #-}
-- Rational enclosure of a root a = √(u²+r²) in an ordered domain.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d), far-point estimate:
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Let a² = u² + r². Then (a − u)² ≥ 0 expands to
--
--     2u·a ≤ 2u² + r²                                 (`newton-domain`)
--
-- in every ordered domain; neither a ≥ 0 nor u > 0 is needed. A square root
-- of a rational q with 2u·q = 2u² + r² is then an upper bound
--
--     a ≤ ι q,   q = u + r²/(2u),   u > 0               (`sqrt-enclosure`)
--
-- by cancelling the positive factor ι(2u). No division occurs in the domain.
-- Arithmetic.EuclidNewton proves the first inequality in ℚ only.
module Arithmetic.FarPointSqrt where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (¬_)

module Domain (K : OrderedDomain) where
  open OrderedDomain K
  open Lemmas K
  open S using (solve; _:+_; _:*_; :-_; _:=_)

  -- a² = u² + r² gives 2u·a ≤ 2u² + r².
  newton-domain : ∀ u r a → a * a ≡ u * u + r * r → (u + u) * a ≤ (u + u) * u + r * r
  newton-domain u r a eq = nonneg-sub (≤-trans (square≥0 (a + - u)) (≤-reflexive (expand u r a eq)))
    where
    expand : ∀ u r a → a * a ≡ u * u + r * r →
      (a + - u) * (a + - u) ≡ ((u + u) * u + r * r) + - ((u + u) * a)
    expand u r a eq =
      trans (solve 2 (λ a u → ((a :+ (:- u)) :* (a :+ (:- u))) := ((a :* a) :+ (u :* u)) :+ (:- ((u :+ u) :* a))) refl a u)
        (trans (cong (λ z → (z + u * u) + - ((u + u) * a)) eq)
               (solve 3 (λ u r a → (((u :* u) :+ (r :* r)) :+ (u :* u)) :+ (:- ((u :+ u) :* a))
                                 := (((u :+ u) :* u) :+ (r :* r)) :+ (:- ((u :+ u) :* a))) refl u r a))

  -- With an embedding of ℚ: a ≤ ι q whenever 2u·q = 2u² + r² and u > 0.
  module _ (E : Embedding K) where
    open Embedding E

    private
      ι-2 : ∀ x → ι (x +ℚ x) ≡ ι x + ι x
      ι-2 x = ι-+ x x

      ι-sum : ∀ x y → ι (x *ℚ x +ℚ y *ℚ y) ≡ ι x * ι x + ι y * ι y
      ι-sum x y = trans (ι-+ _ _) (cong₂ _+_ (ι-* x x) (ι-* y y))

      ι-newton : ∀ u r → ι ((u +ℚ u) *ℚ u +ℚ r *ℚ r) ≡ (ι u + ι u) * ι u + ι r * ι r
      ι-newton u r = trans (ι-+ _ _) (cong₂ _+_ (trans (ι-* _ _) (cong (_* ι u) (ι-2 u))) (ι-* r r))

    sqrt-enclosure : ∀ (u r q : ℚ) {a} → 0ℚ <ℚ u → a * a ≡ ι (u *ℚ u +ℚ r *ℚ r) →
      (u +ℚ u) *ℚ q ≡ (u +ℚ u) *ℚ u +ℚ r *ℚ r → a ≤ ι q
    sqrt-enclosure u r q {a} 0<u eq rel =
      *-cancelˡ-≤-pos {a} {ι q} (ι (u +ℚ u)) pos
        (≤-trans (≤-reflexive (cong (_* a) (ι-2 u)))
          (≤-trans (newton-domain (ι u) (ι r) a (trans eq (ι-sum u r)))
            (≤-trans (≤-reflexive (sym (ι-newton u r)))
              (≤-reflexive (trans (cong ι (sym rel)) (ι-* (u +ℚ u) q))))))
      where
      0≤2u : 0ℚ ≤ℚ u +ℚ u
      0≤2u = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ (Q.<⇒≤ 0<u) (Q.<⇒≤ 0<u))
      2u≢0 : ¬ (0ℚ ≡ u +ℚ u)
      2u≢0 e = Q.<-irrefl e (Q.<-≤-trans 0<u (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ u))) (Q.+-monoʳ-≤ u (Q.<⇒≤ 0<u))))
      pos : 0# < ι (u +ℚ u)
      pos = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ 0≤2u) , λ e → 2u≢0 (sym (ι-inj0 (sym e)))

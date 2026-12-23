{-# OPTIONS --safe --without-K #-}
-- The Archimedean property of ℚ in the form needed for ordered domains with
-- ℚ embedded: for q > 0 and every D there is n with D ≤ (n + 1)·q.
--
-- Proof. A nonnegative rational is a quotient of natural numbers
-- (Arithmetic.RationalFraction). If D ≤ r = a/b and q = c/d with a, b, c, d
-- natural and b, c ≥ 1, then D ≤ a ≤ a c = (a d) q.
module Arithmetic.RationalArchimedean where

open import Arithmetic.PrimeRadicands using (ℕ→ℚ-nonneg)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-*)
open import Arithmetic.RationalFraction using (Fraction; fraction)
open import Arithmetic.RationalSquareOrder using () renaming (mul⁺ to ℚ-mul⁺)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; -_ to -ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

private
  0≤1 : 0ℚ ≤ℚ 1ℚ
  0≤1 = Q.nonNegative⁻¹ 1ℚ

  -- x ≤ x · y when x ≥ 0 and y ≥ 1
  grow : ∀ x y → 0ℚ ≤ℚ x → 1ℚ ≤ℚ y → x ≤ℚ x *ℚ y
  grow x y 0≤x 1≤y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ x)))
    (Q.≤-trans (Q.+-monoʳ-≤ x (ℚ-mul⁺ 0≤x (Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ 1ℚ))) (Q.+-monoˡ-≤ (-ℚ 1ℚ) 1≤y))))
      (Q.≤-reflexive (sym (id x y))))
    where
    id : ∀ x y → x *ℚ y ≡ x +ℚ x *ℚ (y +ℚ -ℚ 1ℚ)
    id = solve-∀

  1≤ℕ→ℚ : ∀ n → 0ℚ <ℚ ℕ→ℚ n → 1ℚ ≤ℚ ℕ→ℚ n
  1≤ℕ→ℚ zero h = ⊥-elim (Q.<-irrefl refl h)
  1≤ℕ→ℚ (suc n) _ = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 1ℚ))) (Q.+-monoʳ-≤ 1ℚ (ℕ→ℚ-nonneg n))

  1≤suc : ∀ n → 1ℚ ≤ℚ ℕ→ℚ (suc n)
  1≤suc n = 1≤ℕ→ℚ (suc n) (Q.<-≤-trans (Q.positive⁻¹ 1ℚ {{_}})
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 1ℚ))) (Q.+-monoʳ-≤ 1ℚ (ℕ→ℚ-nonneg n))))

  nb : ∀ x → Σ[ r ∈ ℚ ] (0ℚ ≤ℚ r × x ≤ℚ r)
  nb x with Q.≤-total x 0ℚ
  ... | inj₁ x≤0 = 0ℚ , Q.≤-refl , x≤0
  ... | inj₂ 0≤x = x , 0≤x , Q.≤-refl

  den-ge1 : ∀ {r} (F : Fraction r) → 1ℚ ≤ℚ ℕ→ℚ (Fraction.den F)
  den-ge1 F with Fraction.den F | Fraction.den≢0 F
  ... | zero  | n0 = ⊥-elim (n0 refl)
  ... | suc n | _  = 1≤suc n

-- D ≤ (n + 1) q
ℚ-arch : ∀ q D → 0ℚ <ℚ q → Σ[ n ∈ ℕ ] (D ≤ℚ ℕ→ℚ (suc n) *ℚ q)
ℚ-arch q D 0<q = m , D≤
  where
  r = proj₁ (nb D)
  0≤r = proj₁ (proj₂ (nb D))
  D≤r = proj₂ (proj₂ (nb D))
  Fr : Fraction r
  Fr = fraction r 0≤r
  Fq : Fraction q
  Fq = fraction q (Q.<⇒≤ 0<q)
  a = Fraction.num Fr
  c = Fraction.num Fq
  d′ = Fraction.den Fq
  m : ℕ
  m = a ℕ.* d′
  r≤a : r ≤ℚ ℕ→ℚ a
  r≤a = subst (r ≤ℚ_) (Fraction.eq Fr) (grow r (ℕ→ℚ (Fraction.den Fr)) 0≤r (den-ge1 Fr))
  q≤c : q ≤ℚ ℕ→ℚ c
  q≤c = subst (q ≤ℚ_) (Fraction.eq Fq) (grow q (ℕ→ℚ d′) (Q.<⇒≤ 0<q) (den-ge1 Fq))
  1≤c : 1ℚ ≤ℚ ℕ→ℚ c
  1≤c = 1≤ℕ→ℚ c (Q.<-≤-trans 0<q q≤c)
  a≤ac : ℕ→ℚ a ≤ℚ ℕ→ℚ a *ℚ ℕ→ℚ c
  a≤ac = grow (ℕ→ℚ a) (ℕ→ℚ c) (ℕ→ℚ-nonneg a) 1≤c
  swap : ∀ x y z → x *ℚ (z *ℚ y) ≡ (x *ℚ y) *ℚ z
  swap = solve-∀
  ac≡ : ℕ→ℚ a *ℚ ℕ→ℚ c ≡ ℕ→ℚ m *ℚ q
  ac≡ = trans (cong (ℕ→ℚ a *ℚ_) (sym (Fraction.eq Fq)))
    (trans (swap (ℕ→ℚ a) (ℕ→ℚ d′) q) (cong (_*ℚ q) (sym (ℕ→ℚ-* a d′))))
  step : ∀ x → x *ℚ q ≤ℚ (1ℚ +ℚ x) *ℚ q
  sid : ∀ x q → (1ℚ +ℚ x) *ℚ q ≡ x *ℚ q +ℚ q
  sid = solve-∀
  step x = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (x *ℚ q))))
    (Q.≤-trans (Q.+-monoʳ-≤ (x *ℚ q) (Q.<⇒≤ 0<q)) (Q.≤-reflexive (sym (sid x q))))
  D≤ : D ≤ℚ ℕ→ℚ (suc m) *ℚ q
  D≤ = Q.≤-trans D≤r (Q.≤-trans r≤a (Q.≤-trans a≤ac
    (Q.≤-trans (Q.≤-reflexive ac≡) (step (ℕ→ℚ m)))))

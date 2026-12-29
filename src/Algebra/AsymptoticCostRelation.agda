{-# OPTIONS --safe --without-K #-}
-- Rational prices from asymptotic comparison with powers of a fixed class k.
--
-- In a commutative semiring with a Strassen preorder, x has price r when x^q ≲ k^p
-- asymptotically (AsymptoticLe) for some natural p and q > 0 with p ≤ q r.  The prices of
-- x are upward closed, add under products, and satisfy the root rule, so this is a
-- CostRelation on the multiplicative monoid.  Quantifying over all representations p/q
-- makes well-definedness under equal fractions automatic.
-- Reference: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988),
-- the asymptotic order x ≲ y ⇔ x^n ≤ 2^o(n) y^n.
module Algebra.AsymptoticCostRelation where

open import Algebra.Bundles using (CommutativeSemiring; CommutativeMonoid)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Algebra.AsymptoticComparison using (AsymptoticLe; asymptotic-refl; natCast-*)
open import Algebra.AsymptoticCatalytic using (asymptotic-mul; pow-*)
open import Algebra.AsymptoticRoot using (pow-+; pow-pow)
open import Algebra.CostSaturation using (CostRelation; natQ; rep)
open import Relation.Binary.Core using (Rel)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; NonNegative; _≤_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-zeroʳ; *-zeroˡ; nonNeg+nonNeg⇒nonNeg)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

module NatLemmas {c ℓ} (M : CommutativeMonoid c ℓ) where
  nq : ℕ → ℚ
  nq = natQ M

  nq-+ : ∀ m n → nq (m ℕ.+ n) ≡ nq m +ℚ nq n
  nq-+ zero n = solve-∀′ (nq n)
    where solve-∀′ : ∀ x → x ≡ 0ℚ +ℚ x
          solve-∀′ = solve-∀
  nq-+ (suc m) n = ≡.trans (≡.cong (1ℚ +ℚ_) (nq-+ m n)) (assoc 1ℚ (nq m) (nq n))
    where assoc : ∀ a b c → a +ℚ (b +ℚ c) ≡ (a +ℚ b) +ℚ c
          assoc = solve-∀

  nq-* : ∀ m n → nq (m ℕ.* n) ≡ nq m *ℚ nq n
  nq-* zero n = ≡.sym (*-zeroˡ (nq n))
  nq-* (suc m) n = ≡.trans (nq-+ n (m ℕ.* n)) (≡.trans (≡.cong (nq n +ℚ_) (nq-* m n)) (lem (nq n) (nq m)))
    where lem : ∀ a b → a +ℚ b *ℚ a ≡ (1ℚ +ℚ b) *ℚ a
          lem = solve-∀

  nq-nn : ∀ n → NonNegative (nq n)
  nq-nn zero = _
  nq-nn (suc n) = nonNeg+nonNeg⇒nonNeg 1ℚ {{_}} (nq n) {{nq-nn n}}


module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    AL = AsymptoticLe R isPreorder mul-mono

  asymptotic-pow : ∀ {a b} → AL a b → ∀ m → AL (pow R a m) (pow R b m)
  asymptotic-pow h zero = asymptotic-refl R isPreorder mul-mono {1#}
  asymptotic-pow h (suc m) = asymptotic-mul R S h (asymptotic-pow h m)

  pow-cong : ∀ {x y} → x ≈ y → ∀ n → pow R x n ≈ pow R y n
  pow-cong x≈y zero = refl
  pow-cong x≈y (suc n) = *-cong x≈y (pow-cong x≈y n)

  asymptotic-≈ˡ : ∀ {a a′ b} → a′ ≈ a → AL a b → AL a′ b
  asymptotic-≈ˡ e (f , sf , hf) = f , sf , λ n n≥1 → ≲-trans (≲-reflexive (pow-cong e n)) (hf n n≥1)

  asymptotic-≈ʳ : ∀ {a b b′} → b ≈ b′ → AL a b → AL a b′
  asymptotic-≈ʳ e (f , sf , hf) = f , sf , λ n n≥1 →
    ≲-trans (hf n n≥1) (mul-mono ≲-refl (≲-reflexive (pow-cong e n)))

  module _ (κ : Carrier) where
    private
      M = *-commutativeMonoid
      open NatLemmas M

    -- x^q ≲ k^p asymptotically, for q = suc q′.
    Rep : Carrier → ℕ → ℕ → Set ℓ′
    Rep x p q = AL (pow R x (suc q)) (pow R κ p)

    -- A price r of x: a representation p/(q′+1) of x with p ≤ (q′+1) r.
    Price : Carrier → ℚ → Set ℓ′
    Price x r = Σ ℕ λ p → Σ ℕ λ q → nq p ≤ nq (suc q) *ℚ r × Rep x p q


    rep-pow : ∀ n x → rep M n x ≈ pow R x (suc n)
    rep-pow zero x = sym (*-identityʳ x)
    rep-pow (suc n) x = *-cong refl (rep-pow n x)

    price-cong : ∀ {x y r} → x ≈ y → Price x r → Price y r
    price-cong x≈y (p , q , le , h) = p , q , le , asymptotic-≈ˡ (pow-cong (sym x≈y) (suc q)) h

    price-up : ∀ {x r s} → Price x r → r ≤ s → Price x s
    price-up (p , q , le , h) r≤s = p , q , ≤-trans le (*-monoˡ-≤-nonNeg (nq (suc q)) {{nq-nn (suc q)}} r≤s) , h

    price-unit : Price 1# 0ℚ
    price-unit = 0 , 0 , ≤-reflexive (≡.sym (*-zeroʳ (nq 1))) , asymptotic-≈ˡ (*-identityˡ 1#) (asymptotic-refl R isPreorder mul-mono {1#})

    price-add : ∀ {x y r s} → Price x r → Price y s → Price (x * y) (r +ℚ s)
    price-add {x} {y} {r} {s} (p , q , le , h) (p′ , q′ , le′ , h′) =
      p ℕ.* suc q′ ℕ.+ p′ ℕ.* suc q , q′ ℕ.+ q ℕ.* suc q′ , bound , rep′
      where
      Q = suc q
      Q′ = suc q′
      bound : nq (p ℕ.* Q′ ℕ.+ p′ ℕ.* Q) ≤ nq (Q ℕ.* Q′) *ℚ (r +ℚ s)
      bound = ≤-trans (≤-reflexive (≡.trans (nq-+ (p ℕ.* Q′) (p′ ℕ.* Q)) (≡.cong₂ _+ℚ_ (nq-* p Q′) (nq-* p′ Q))))
              (≤-trans (+-mono-≤ (*-monoʳ-≤-nonNeg (nq Q′) {{nq-nn Q′}} le) (*-monoʳ-≤-nonNeg (nq Q) {{nq-nn Q}} le′))
                       (≤-reflexive (≡.trans (arith (nq Q) (nq Q′) r s) (≡.cong (_*ℚ (r +ℚ s)) (≡.sym (nq-* Q Q′))))))
        where arith : ∀ a b r s → (a *ℚ r) *ℚ b +ℚ (b *ℚ s) *ℚ a ≡ (a *ℚ b) *ℚ (r +ℚ s)
              arith = solve-∀
      hx : AL (pow R x (Q ℕ.* Q′)) (pow R κ (p ℕ.* Q′))
      hx = asymptotic-≈ˡ (pow-pow R x Q Q′) (asymptotic-≈ʳ (sym (pow-pow R κ p Q′)) (asymptotic-pow h Q′))
      hy : AL (pow R y (Q ℕ.* Q′)) (pow R κ (p′ ℕ.* Q))
      hy = asymptotic-≈ˡ (trans (reflexive (≡.cong (pow R y) (NP.*-comm Q Q′))) (pow-pow R y Q′ Q))
             (asymptotic-≈ʳ (sym (pow-pow R κ p′ Q)) (asymptotic-pow h′ Q))
      rep′ : AL (pow R (x * y) (suc (q′ ℕ.+ q ℕ.* suc q′))) (pow R κ (p ℕ.* Q′ ℕ.+ p′ ℕ.* Q))
      rep′ = asymptotic-≈ˡ (pow-* R S x y (Q ℕ.* Q′)) (asymptotic-≈ʳ (sym (pow-+ R κ (p ℕ.* Q′) (p′ ℕ.* Q))) (asymptotic-mul R S hx hy))

    price-root : ∀ {x r} n → Price (rep M n x) (nq (suc n) *ℚ r) → Price x r
    price-root {x} {r} n (p , q , le , h) = p , q ℕ.+ n ℕ.* suc q , bound , rep′
      where
      Q = suc q
      bound : nq p ≤ nq (suc n ℕ.* Q) *ℚ r
      bound = ≤-trans le (≤-reflexive (≡.trans (arith (nq Q) (nq (suc n)) r)
                (≡.cong (_*ℚ r) (≡.sym (≡.trans (nq-* (suc n) Q) (mulc (nq (suc n)) (nq Q)))))))
        where arith : ∀ a b r → a *ℚ (b *ℚ r) ≡ (a *ℚ b) *ℚ r
              arith = solve-∀
              mulc : ∀ a b → a *ℚ b ≡ b *ℚ a
              mulc = solve-∀
      rep′ : AL (pow R x (suc n ℕ.* Q)) (pow R κ p)
      rep′ = asymptotic-≈ˡ (trans (pow-pow R x (suc n) Q) (pow-cong (sym (rep-pow n x)) Q)) h

    asymptoticCost : CostRelation M ℓ′
    asymptoticCost = record
      { C = Price
      ; cong = price-cong
      ; up = price-up
      ; unit = price-unit
      ; add = price-add
      ; root = price-root
      }

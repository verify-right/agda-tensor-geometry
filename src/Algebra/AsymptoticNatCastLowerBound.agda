{-# OPTIONS --safe --without-K #-}
-- Lower bounds for the asymptotic price (Algebra.AsymptoticCostRelation) of powers of ⟨2⟩.
--
-- In a Strassen preorder (Algebra.StrassenPreorder), take the base class κ = natCast 2.
-- If x^(q+1) ≲ κ^p asymptotically and x = κ, then q + 1 ≤ p: otherwise ⟨2⟩^((q+1)n) ≲ f(n) ⟨2⟩^(pn) with
-- f subexponential gives, by `natCast-reflects`, 2^(n(p+1)) ≤ f(n) 2^(pn), hence 2^n ≤ f(n), hence
-- 4^n ≤ f(n) 2^n ≤ 3^n (Subexp at k = 2), which is false for n ≥ 1.
-- Consequently every price of κ is at least 1 (`price-κ-lb`), and every price of any class is at least 0
-- (`price-nonneg`, since p is a natural number).  With `Algebra.CostSatLift.lb-lift` these are the lower
-- bounds that Algebra.CostPinTable.Input asks for.
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Relation.Binary.Core using (Rel)

module Algebra.AsymptoticNatCastLowerBound {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
  (S : IsStrassenPreorder R _≲_) where

open import Algebra.AsymptoticComparison using (AsymptoticLe; natCast-*)
open import Algebra.AsymptoticRoot using (pow-pow; natCast-pow)
open import Algebra.AsymptoticCostRelation using (module NatLemmas)
open import Algebra.CostSaturation using (CostRelation; natQ)
open import Algebra.SubexponentialSequence using (Subexp)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; Positive; NonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Properties using (*-cancelˡ-≤-pos)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (yes; no)

open CommutativeSemiring R
open IsStrassenPreorder S

private
  κ = natCast R 2
  AL = AsymptoticLe R isPreorder mul-mono

-- Natural-number core: the contradiction from a subexponential factor.
module _ (f p m n : ℕ) where
  nat-contra : suc p ≤ m → f ℕ.* 2 ℕ.^ n ℕ.≤ 3 ℕ.^ n → 1 ≤ n →
               2 ℕ.^ (m ℕ.* n) ≤ f ℕ.* 2 ℕ.^ (p ℕ.* n) → ⊥
  nat-contra sp≤m hf n≥1 h = NP.<⇒≱ lt (NP.≤-trans (NP.≤-reflexive eq) (NP.≤-trans (NP.*-monoˡ-≤ (2 ℕ.^ n) two≤f) hf))
    where
    two≤f : 2 ℕ.^ n ≤ f
    two≤f = NP.*-cancelʳ-≤ (2 ℕ.^ n) f (2 ℕ.^ (p ℕ.* n)) {{ℕ.>-nonZero (NP.m^n>0 2 (p ℕ.* n))}}
      (NP.≤-trans (NP.≤-reflexive (≡.sym (NP.^-distribˡ-+-* 2 n (p ℕ.* n))))
        (NP.≤-trans (NP.^-monoʳ-≤ 2 (NP.*-monoˡ-≤ n sp≤m)) h))
    eq : 4 ℕ.^ n ≡ 2 ℕ.^ n ℕ.* 2 ℕ.^ n
    eq = ≡.trans (NP.^-*-assoc 2 2 n) (≡.trans (≡.cong (2 ℕ.^_) (≡.cong (n ℕ.+_) (NP.+-identityʳ n))) (NP.^-distribˡ-+-* 2 n n))
    lt : 3 ℕ.^ n < 4 ℕ.^ n
    lt = NP.^-monoˡ-< n {{ℕ.>-nonZero n≥1}} {3} {4} (s≤s (s≤s (s≤s (s≤s z≤n))))

-- x^(q+1) ≲ κ^p asymptotically with x = κ forces q + 1 ≤ p.
κ-rep : ∀ p q → AL (pow R κ (suc q)) (pow R κ p) → suc q ≤ p
κ-rep p q (f , sf , h) with suc q NP.≤? p
... | yes sq≤p = sq≤p
... | no ¬sq≤p with sf 2 (s≤s z≤n)
...   | N , hN = ⊥-elim (nat-contra (f n) p (suc q) n (NP.≰⇒> ¬sq≤p) (proj₁ (hN n (NP.n≤1+n N))) (s≤s z≤n) 2^≤)
  where
  n = suc N
  e1 : natCast R (2 ℕ.^ (suc q ℕ.* n)) ≈ pow R (pow R κ (suc q)) n
  e1 = trans (natCast-pow R 2 (suc q ℕ.* n)) (pow-pow R κ (suc q) n)
  e2 : natCast R (f n ℕ.* 2 ℕ.^ (p ℕ.* n)) ≈ (natCast R (f n) * pow R (pow R κ p) n)
  e2 = trans (natCast-* R (f n) (2 ℕ.^ (p ℕ.* n))) (*-cong refl (trans (natCast-pow R 2 (p ℕ.* n)) (pow-pow R κ p n)))
  2^≤ : 2 ℕ.^ (suc q ℕ.* n) ≤ f n ℕ.* 2 ℕ.^ (p ℕ.* n)
  2^≤ = natCast-reflects (≲-trans (≲-reflexive e1) (≲-trans (h n (s≤s z≤n)) (≲-reflexive (sym e2))))

open import Algebra.AsymptoticCostRelation using (asymptoticCost)
open CostRelation (asymptoticCost R S κ) using () renaming (C to Price)
open NatLemmas (CommutativeSemiring.*-commutativeMonoid R) using (nq; nq-nn)

private
  nq-mono : ∀ {a b} → a ≤ b → nq a ℚ.≤ nq b
  nq-mono {b = b} z≤n = QP.nonNegative⁻¹ (nq b) {{nq-nn b}}
  nq-mono (s≤s a≤b) = QP.+-mono-≤ (QP.≤-refl {1ℚ}) (nq-mono a≤b)

  nq-pos : ∀ q → Positive (nq (suc q))
  nq-pos q = QP.pos+nonNeg⇒pos 1ℚ (nq q) {{nq-nn q}}

-- Every price is nonnegative.
price-nonneg : ∀ {x u} → Price x u → 0ℚ ℚ.≤ u
price-nonneg {u = u} (p , q , le , _) = *-cancelˡ-≤-pos {0ℚ} {u} (nq (suc q)) {{nq-pos q}}
  (QP.≤-trans (QP.≤-reflexive (QP.*-zeroʳ (nq (suc q)))) (QP.≤-trans (QP.nonNegative⁻¹ (nq p) {{nq-nn p}}) le))

-- Every price of κ = ⟨2⟩ is at least 1.
price-κ-lb : ∀ {u} → Price κ u → 1ℚ ℚ.≤ u
price-κ-lb {u} (p , q , le , h) = *-cancelˡ-≤-pos {1ℚ} {u} (nq (suc q)) {{nq-pos q}}
  (QP.≤-trans (QP.≤-reflexive (QP.*-identityʳ (nq (suc q)))) (QP.≤-trans (nq-mono (κ-rep p q h)) le))

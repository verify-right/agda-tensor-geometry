{-# OPTIONS --safe --without-K #-}
-- A constructive counterpart of SemiringPreorder.asymptoticLe_of_forall_pow_asymptoticLe
-- https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Algebra/Semiring/AsymptoticSpectrum.lean#L369
-- The first comparison at exponent one gives a ≲ D·b. This controls
-- the remainder without a zero test or a lower bound for b. Minimize
-- over n+1 explicit costs instead of taking an infimum over witnesses.
module Algebra.AsymptoticDiagonal where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; pow; natCast)
open import Algebra.AsymptoticComparison using (AsymptoticLe; natCast-*)
open import Algebra.AsymptoticRoot using (pow-+; pow-pow; natCast-pow; fixzero; subexp-fixzero)
open import Algebra.AsymptoticCatalytic using (pow-*; catalytic-asymptotic)
open import Algebra.SubexponentialSequence using (Subexp; subexp-mul)
open import Algebra.SubexponentialConstant using (subexp-const)
open import Algebra.SubexponentialQuotient using (subexp-quot)
open import Algebra.SubexponentialDiagonal using (pick; diagonal; split; block-cost; block-diagonal)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Base as Nat
import Data.Nat.Properties as N
open import Data.Nat.DivMod using (_/_; _%_; m%n<n)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality.Core as P

module _ {c ℓ p} (R : CommutativeSemiring c ℓ)
    {_≲_ : Rel (CommutativeSemiring.Carrier R) p}
    (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)
  private
    nat = natCast R
    pw = pow R
    _≲ₐ_ = AsymptoticLe R isPreorder mul-mono
    pos : ∀ {i} → 1 ≤ suc i
    pos = s≤s z≤n

  module _ (a b : Carrier) (g : ℕ → ℕ) (sg : Subexp g)
    (blocks : ∀ m → 1 ≤ m → pw a m ≲ₐ (nat (g m) * pw b m)) where
    private
      f : ℕ → ℕ → ℕ
      f i = proj₁ (blocks (suc i) pos)

      -- q copies of a block of length m = i+1. For q = 0 choose 1.
      raw : ∀ i q → let m = suc i in
        pw (pw a m) q ≲ (nat (fixzero R S (f i) q) * pw (nat (g m) * pw b m) q)
      raw i zero = ≲-reflexive (sym (trans (*-congʳ (+-identityʳ 1#)) (*-identityˡ 1#)))
      raw i (suc q) = proj₂ (proj₂ (blocks (suc i) pos)) (suc q) pos

      repeat-block : ∀ i q → let m = suc i in
        pw a (m Nat.* q) ≲ (nat (fixzero R S (f i) q Nat.* g m Nat.^ q) * pw b (m Nat.* q))
      repeat-block i q = ≲-trans (≲-reflexive (pow-pow R a m q))
        (≲-trans (raw i q) (≲-reflexive
          (trans (*-congˡ (trans (pow-* R S (nat (g m)) (pw b m) q)
            (*-cong (sym (natCast-pow R (g m) q)) (sym (pow-pow R b m q)))))
          (trans (sym (*-assoc _ _ _)) (*-congʳ (sym (natCast-* R (fixzero R S (f i) q) (g m Nat.^ q))))))))
        where m = suc i

      D = suc (f 0 1 Nat.* g 1 Nat.^ 1)
      step : a ≲ (nat D * b)
      step = ≲-trans (≲-reflexive (sym (*-identityʳ a)))
        (≲-trans (repeat-block 0 1)
          (mul-mono (natCast-monotone (N.n≤1+n (f 0 1 Nat.* g 1 Nat.^ 1)))
            (≲-reflexive (*-identityʳ b))))

      remainder : ∀ r m → r ≤ m → pw a r ≲ (nat (D Nat.^ m) * pw b r)
      remainder r m le = ≲-trans (pow-mono r step)
        (≲-trans (≲-reflexive (pow-* R S (nat D) b r))
          (mul-mono (≲-trans (≲-reflexive (sym (natCast-pow R D r)))
            (natCast-monotone (N.^-monoʳ-≤ D le))) ≲-refl))

      combine : ∀ i r q → let m = suc i in r ≤ m →
        pw a (r Nat.+ m Nat.* q) ≲
        (nat ((D Nat.^ m Nat.* fixzero R S (f i) q) Nat.* g m Nat.^ q) * pw b (r Nat.+ m Nat.* q))
      combine i r q le = ≲-trans (≲-reflexive (pow-+ R a r t))
        (≲-trans (mul-mono (remainder r m le) (repeat-block i q))
          (≲-reflexive (trans (medial (nat C) (pw b r) (nat (u Nat.* v)) (pw b t))
            (*-cong (trans (sym (natCast-* R C (u Nat.* v)))
              (reflexive (P.cong nat (P.sym (N.*-assoc C u v))))) (sym (pow-+ R b r t))))))
        where
        m = suc i
        t = m Nat.* q
        C = D Nat.^ m
        u = fixzero R S (f i) q
        v = g m Nat.^ q

      h : ℕ → ℕ → ℕ
      h i n = D Nat.^ suc i Nat.* fixzero R S (f i) (n / suc i)
      sh : ∀ i → Subexp (h i)
      sh i = subexp-mul {λ _ → D Nat.^ suc i} {λ n → fixzero R S (f i) (n / suc i)}
        (subexp-const (D Nat.^ suc i) (N.m^n>0 D (suc i)))
        (subexp-quot i {fixzero R S (f i)} (subexp-fixzero R S {f i} (proj₁ (proj₂ (blocks (suc i) pos)))))

      trial : ∀ i n → pw a n ≲ (nat (block-cost g h i n) * pw b n)
      trial i n = P.subst (λ t → pw a t ≲ (nat (block-cost g h i n) * pw b t))
        (P.sym (split n i)) (combine i (n % suc i) (n / suc i) (N.<⇒≤ (m%n<n n (suc i))))

    asymptotic-diagonal : a ≲ₐ b
    asymptotic-diagonal = diagonal (block-cost g h) , block-diagonal g h sg sh , λ n _ →
      ≲-trans (trial (pick (block-cost g h) n) n)
        (mul-mono (natCast-monotone (N.m≤n⊔m 1 (block-cost g h (pick (block-cost g h) n) n))) ≲-refl)

  catalytic-diagonal : ∀ a b →
    (∀ m → 1 ≤ m → ∃ λ K → (1# ≲ K) × ((pw a m * K) ≲ ((nat 2 * pw b m) * K))) →
    a ≲ₐ b
  catalytic-diagonal a b cert = asymptotic-diagonal a b (λ _ → 2) (subexp-const 2 pos) use
    where
    use : ∀ m → 1 ≤ m → pw a m ≲ₐ (nat 2 * pw b m)
    use m mp with cert m mp
    ... | K , kp , proof = catalytic-asymptotic R S {N = proj₁ (bounded K)}
      kp (proj₂ (bounded K)) proof

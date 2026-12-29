{-# OPTIONS --safe --without-K #-}
-- Root rule for Strassen's asymptotic comparison: if aᵐ ≲ᵃ bᵐ (m ≥ 1) and 1 ≲ b, then a ≲ᵃ b.
-- Proof.  Let (aᵐ)ᑫ ≲ f(q)·(bᵐ)ᑫ (q ≥ 1) be the hypothesis and h(0) = 1, h(q) = f(q) for q ≥ 1.  Write n = r + m·q
-- with r < m.  Since a ≲ ⟨c⟩ (boundedness), aʳ ≲ ⟨c^m⟩ =: ⟨C⟩, so
--   aⁿ = aʳ·(aᵐ)ᑫ ≲ ⟨C⟩·h(q)·bᵐᑫ ≲ ⟨C·h(q)⟩·bⁿ,   the last step by 1 ≲ bʳ.
-- The factor C·h(⌊n/m⌋) is subexponential: Algebra.SubexponentialQuotient and
-- Algebra.SubexponentialConstant.  Source: Strassen 1988, "The asymptotic spectrum of tensors", §2.
module Algebra.AsymptoticRoot where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Algebra.AsymptoticComparison using (AsymptoticLe; natCast-*)
open import Algebra.SubexponentialSequence using (Subexp; subexp-mul)
open import Algebra.SubexponentialConstant using (subexp-const)
open import Algebra.SubexponentialQuotient using (subexp-quot)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (Preorder)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R

  pow-+ : ∀ x i j → pow R x (i ℕ.+ j) ≈ (pow R x i * pow R x j)
  pow-+ x zero j = sym (*-identityˡ _)
  pow-+ x (suc i) j = trans (*-cong refl (pow-+ x i j)) (sym (*-assoc _ _ _))

  pow-pow : ∀ x i k → pow R x (i ℕ.* k) ≈ pow R (pow R x i) k
  pow-pow x i zero = reflexive (≡.cong (pow R x) (NP.*-zeroʳ i))
  pow-pow x i (suc k) = trans (reflexive (≡.cong (pow R x) (NP.*-suc i k)))
                              (trans (pow-+ x i (i ℕ.* k)) (*-cong refl (pow-pow x i k)))

  natCast-pow : ∀ x n → natCast R (x ℕ.^ n) ≈ pow R (natCast R x) n
  natCast-pow x zero = trans (+-identityʳ 1#) refl
  natCast-pow x (suc n) = trans (natCast-* R x (x ℕ.^ n)) (*-cong refl (natCast-pow x n))

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private nat = natCast R

  -- 1 ≲ b gives 1 ≲ bʳ
  one≲pow : ∀ {b} → 1# ≲ b → ∀ r → 1# ≲ pow R b r
  one≲pow one≲b zero = ≲-refl
  one≲pow {b} one≲b (suc r) = ≲-trans (≲-reflexive (sym (*-identityˡ 1#))) (mul-mono one≲b (one≲pow one≲b r))

  -- a ≲ ⟨c⟩ gives aʳ ≲ ⟨c^m⟩ for r ≤ m, c ≥ 1
  pow-bound : ∀ {a N} r m → r ℕ.≤ m → a ≲ nat (suc N) → pow R a r ≲ nat (suc N ℕ.^ m)
  pow-bound {a} {N} r m r≤m a≲c = ≲-trans (pow-mono r a≲c)
    (≲-trans (≲-reflexive (sym (natCast-pow R (suc N) r)))
             (natCast-monotone (NP.^-monoʳ-≤ (suc N) r≤m)))

  -- h(0) = 1, h(q) = f(q): positive on the index set that matters, subexponential if f is
  fixzero : (ℕ → ℕ) → ℕ → ℕ
  fixzero f zero = 1
  fixzero f (suc q) = f (suc q)

  subexp-fixzero : ∀ {f} → Subexp f → Subexp (fixzero f)
  subexp-fixzero {f} sf k k≥1 with sf k k≥1
  ... | N , H = suc N , λ where
    zero ()
    (suc n) N≤n → H (suc n) (NP.≤-trans (NP.n≤1+n N) N≤n)

  preorder : Preorder c ℓ ℓ′
  preorder = record { isPreorder = isPreorder }

  asymptotic-root : ∀ {a b} p → 1# ≲ b → AsymptoticLe R isPreorder mul-mono (pow R a (suc p)) (pow R b (suc p))
                  → AsymptoticLe R isPreorder mul-mono a b
  asymptotic-root {a} {b} p one≲b (f , sf , hf) with bounded a
  ... | N , a≲N = (λ n → C ℕ.* h (n / m)) ,
      subexp-mul {λ _ → C} {λ n → h (n / m)} (subexp-const C (NP.m^n>0 (suc N) m)) (subexp-quot p {fixzero f} (subexp-fixzero {f} sf)) ,
      λ n n≥1 → ≲-trans (≲-reflexive (reflexive-pow a n))
        (≲-trans (core (n % m) (n / m) (NP.<⇒≤ (m%n<n n m))) (≲-reflexive (*-cong refl (sym (reflexive-pow b n)))))
    where
    open import Relation.Binary.Reasoning.Preorder preorder
    m = suc p
    C = suc N ℕ.^ m
    h = fixzero f
    a≲c : a ≲ nat (suc N)
    a≲c = ≲-trans a≲N (natCast-monotone (NP.n≤1+n N))

    split : ∀ n → n ≡ (n % m) ℕ.+ m ℕ.* (n / m)
    split n = ≡.trans (m≡m%n+[m/n]*n n m) (≡.cong ((n % m) ℕ.+_) (NP.*-comm (n / m) m))

    reflexive-pow : ∀ x n → pow R x n ≈ pow R x (n % m ℕ.+ m ℕ.* (n / m))
    reflexive-pow x n = reflexive (≡.cong (pow R x) (split n))

    hq : ∀ q → pow R (pow R a m) q ≲ (nat (h q) * pow R (pow R b m) q)
    hq zero = ≲-reflexive (sym (trans (*-cong (+-identityʳ 1#) refl) (*-identityˡ 1#)))
    hq (suc q) = hf (suc q) (s≤s z≤n)

    core : ∀ r q → r ℕ.≤ m → pow R a (r ℕ.+ m ℕ.* q) ≲ (nat (C ℕ.* h q) * pow R b (r ℕ.+ m ℕ.* q))
    core r q r≤m = begin
      pow R a (r ℕ.+ m ℕ.* q)
        ≈⟨ pow-+ R a r (m ℕ.* q) ⟩
      pow R a r * pow R a (m ℕ.* q)
        ≈⟨ *-cong refl (pow-pow R a m q) ⟩
      pow R a r * pow R (pow R a m) q
        ∼⟨ mul-mono (pow-bound r m r≤m a≲c) (hq q) ⟩
      nat C * (nat (h q) * pow R (pow R b m) q)
        ≈⟨ sym (*-assoc _ _ _) ⟩
      (nat C * nat (h q)) * pow R (pow R b m) q
        ≈⟨ *-cong (sym (natCast-* R C (h q))) (sym (pow-pow R b m q)) ⟩
      nat (C ℕ.* h q) * pow R b (m ℕ.* q)
        ≈⟨ *-cong refl (sym (*-identityˡ _)) ⟩
      nat (C ℕ.* h q) * (1# * pow R b (m ℕ.* q))
        ∼⟨ mul-mono ≲-refl (mul-mono (one≲pow one≲b r) ≲-refl) ⟩
      nat (C ℕ.* h q) * (pow R b r * pow R b (m ℕ.* q))
        ≈⟨ *-cong refl (sym (pow-+ R b r (m ℕ.* q))) ⟩
      nat (C ℕ.* h q) * pow R b (r ℕ.+ m ℕ.* q) ∎

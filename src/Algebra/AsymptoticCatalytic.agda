{-# OPTIONS --safe --without-K #-}
-- Catalytic comparison implies Strassen's asymptotic comparison.
--
-- Let ≲ be a Strassen preorder on a commutative semiring R and flip it to ≳ for `Algebra.CatalyticOrder`.
--   * ≳ is `Monotone` (`monotone`), so `Algebra.CatalyticSum.root` and the catalytic calculus apply;
--   * if y·k ≲ x·k for a catalyst k with 1 ≲ k (the meaning of "k is nonzero") and k ≲ ⟨N⟩, then
--     yⁿ ≲ (N+1)·xⁿ for all n, so y is asymptotically below x with a constant subexponential factor
--     (`catalytic-asymptotic`; Strassen 1988, "The asymptotic spectrum of tensors", §2).
module Algebra.AsymptoticCatalytic where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; natCast; pow)
open import Algebra.AsymptoticComparison using (AsymptoticLe; natCast-*)
open import Algebra.SubexponentialSequence using (subexp-mul)
open import Algebra.SubexponentialConstant using (subexp-const)
import Algebra.CatalyticOrder as CO
open import Relation.Binary.Core using (Rel)
open import Function.Base using (flip)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
import Data.Nat.Properties as NP

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
    _≳_ = flip _≲_

  monotone : CO.Monotone R _≳_
  monotone = record
    { incl = λ e → ≲-reflexive (sym e)
    ; chain = λ p q → ≲-trans q p
    ; +-monoʳ = λ a p → add-mono ≲-refl p
    ; *-monoʳ = λ a p → mul-mono ≲-refl p
    }

  private
    power-catalysis : ∀ {x y k} → (y * k) ≲ (x * k) → ∀ n → (pow R y n * k) ≲ (pow R x n * k)
    power-catalysis h zero = ≲-refl
    power-catalysis {x} {y} {k} h (suc n) =
      ≲-trans (≲-reflexive (trans (*-assoc y (pow R y n) k) (trans (*-cong refl (*-comm (pow R y n) k)) (sym (*-assoc y k (pow R y n))))))
      (≲-trans (mul-mono h ≲-refl)
      (≲-trans (≲-reflexive (trans (*-assoc x k (pow R y n)) (*-cong refl (*-comm k (pow R y n)))))
      (≲-trans (mul-mono (≲-refl {x}) (power-catalysis h n))
               (≲-reflexive (sym (*-assoc x (pow R x n) k))))))

  catalytic-asymptotic : ∀ {x y k N} → 1# ≲ k → k ≲ nat N → (y * k) ≲ (x * k)
                       → AsymptoticLe R isPreorder mul-mono y x
  catalytic-asymptotic {x} {y} {k} {N} one≲k k≲N h = (λ _ → suc N) , subexp-const (suc N) (ℕ.s≤s ℕ.z≤n) , λ n _ →
    ≲-trans (≲-reflexive (sym (*-identityʳ (pow R y n))))
    (≲-trans (mul-mono (≲-refl {pow R y n}) one≲k)
    (≲-trans (power-catalysis h n)
    (≲-trans (mul-mono (≲-refl {pow R x n}) (≲-trans k≲N (natCast-monotone (NP.n≤1+n N))))
             (≲-reflexive (*-comm (pow R x n) (nat (suc N)))))))

  private
    pow-* : ∀ a b n → pow R (a * b) n ≈ (pow R a n * pow R b n)
    pow-* a b zero = sym (*-identityˡ 1#)
    pow-* a b (suc n) = trans (*-cong refl (pow-* a b n)) (rearrange a b (pow R a n) (pow R b n))
      where
      rearrange : ∀ a b p q → (a * b) * (p * q) ≈ ((a * p) * (b * q))
      rearrange a b p q = trans (*-assoc a b (p * q)) (trans (*-cong refl (trans (sym (*-assoc b p q)) (trans (*-cong (*-comm b p) refl) (*-assoc p b q))))
        (sym (*-assoc a p (b * q))))

    four : ∀ u v w z → ((u * v) * (w * z)) ≈ ((u * w) * (v * z))
    four u v w z = trans (*-assoc u v (w * z)) (trans (*-cong refl (trans (sym (*-assoc v w z)) (trans (*-cong (*-comm v w) refl) (*-assoc w v z))))
      (sym (*-assoc u w (v * z))))

  -- Asymptotic comparison is compatible with products.
  asymptotic-mul : ∀ {a b a′ b′} → AsymptoticLe R isPreorder mul-mono a b → AsymptoticLe R isPreorder mul-mono a′ b′
                 → AsymptoticLe R isPreorder mul-mono (a * a′) (b * b′)
  asymptotic-mul {a} {b} {a′} {b′} (f , sf , hf) (g , sg , hg) =
    (λ n → f n ℕ.* g n) , subexp-mul {f} {g} sf sg , λ n n≥1 →
    ≲-trans (≲-reflexive (pow-* a a′ n))
    (≲-trans (mul-mono (hf n n≥1) (hg n n≥1))
    (≲-trans (≲-reflexive (four (nat (f n)) (pow R b n) (nat (g n)) (pow R b′ n)))
             (≲-reflexive (*-cong (sym (natCast-* R (f n) (g n))) (sym (pow-* b b′ n))))))

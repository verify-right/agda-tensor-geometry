{-# OPTIONS --safe --without-K #-}
-- A quadratic border overhead can be absorbed into a factor two at
-- any block length. Root extraction retains the auxiliary power of
-- two as part of the catalyst. No raw restriction is cancelled.
module Algebra.BinomialBlock where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; pow; natCast)
open import Algebra.AsymptoticRoot using (pow-pow; natCast-pow; one≲pow)
open import Algebra.AsymptoticCatalytic using (monotone; pow-*)
open import Algebra.BinomialTransport using (binomial)
import Algebra.CatalyticOrder as CO
import Algebra.CatalyticSum as CS
open import Arithmetic.TermCoefficient using (NZ; nz-one; nz-mul; nz-add)
open import Tensor.Overhead using (good-power)
open import Data.Nat.Base as ℕ using (ℕ; suc; zero; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality.Core as P
open import Function.Base using (flip)
open import Level using (lift; lower)

cost : ℕ → ℕ → ℕ
cost h i = suc (i ℕ.* h) ℕ.^ 2

-- The strict inequality leaves room for a relaxed polynomial row.
window : ∀ n h → ∃ λ j → 1 ≤ j × cost h (2 ℕ.* (n ℕ.* (2 ℕ.* j))) < 2 ℕ.^ j
window n h = use (good-power 2 (4 ℕ.* n ℕ.* h) 2)
  where
  open import Data.Nat.Base using (_*_; _^_)
  commute : ∀ a b d → (2 * (a * (2 * b))) * d P.≡ b * (4 * a * d)
  commute = solve-∀
  strict : ∀ j b → 1 ≤ j → 2 * b ≤ j → b < j
  strict j zero p q = p
  strict j (suc b) p q = N.≤-trans (s≤s (N.≤-trans (N.m≤m+n (suc b) 0) (N.m≤n+m _ b))) q
  use : (∃ λ j → ∃ λ b → 1 ≤ j × 2 * b ≤ j × cost (4 * n * h) j ≤ 2 ^ b) →
        ∃ λ j → 1 ≤ j × cost h (2 * (n * (2 * j))) < 2 ^ j
  use (j , b , p , q , e) = j , p , N.≤-<-trans
    (N.≤-trans (N.≤-reflexive (P.cong (λ i → suc i ^ 2) (commute n j h))) e)
    (N.^-monoʳ-< 2 N.≤-refl (strict j b p q))

module _ {c ℓ p} (R : CommutativeSemiring c ℓ)
    {_≲_ : Rel (CommutativeSemiring.Carrier R) p}
    (S : IsStrassenPreorder R _≲_) (least : ∀ a → CommutativeSemiring.0# R ≲ a) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
    pw = pow R
    two = nat 2
    cp = CO.pow R (flip _≲_)
    convert : ∀ x n → cp x n ≈ pw x n
    convert x zero = refl
    convert x (suc n) = *-congˡ (convert x n)

  positive-root : ∀ x y m → 1# ≲ x →
    (∃ λ k → (1# ≲ k) × ((pw y (suc m) * k) ≲ (pw x (suc m) * k))) →
    ∃ λ k → (1# ≲ k) × ((y * k) ≲ (x * k))
  positive-root x y m pos (k , kp , step) =
    proj₁ out , lower (proj₁ (proj₂ out)) , proj₂ (proj₂ out)
    where
    out = CS.root R (flip _≲_) (monotone R S) (NZ R S least)
      (nz-one R S least) (nz-mul R S least) (nz-add R S least)
      x y m (lift pos) (k , lift kp ,
        ≲-trans (≲-reflexive (*-congʳ (convert y (suc m))))
          (≲-trans step (≲-reflexive (*-congʳ (sym (convert x (suc m)))))))

  two-active : 1# ≲ two
  two-active = ≲-trans (≲-reflexive (sym (+-identityʳ 1#)))
    (natCast-monotone {1} {2} (s≤s z≤n))

  binomial-active : ∀ X → 1# ≲ (two + X)
  binomial-active X = ≲-trans (≲-reflexive (sym (+-identityʳ 1#)))
    (add-mono two-active (least X))

  doubled-active : ∀ X n → 1# ≲ (two * pw (two + X) n)
  doubled-active X n = ≲-trans (≲-reflexive (sym (*-identityˡ 1#)))
    (mul-mono two-active (one≲pow R S (binomial-active X) n))

  binomial-block : ∀ X h →
    (∀ i → pw X i ≲ nat (2 ℕ.^ i ℕ.* cost h i)) →
    ∀ n → ∃ λ k → (1# ≲ k) × ((pw (X * X) n * k) ≲ ((two * pw (two + X) n) * k))
  binomial-block X h rows n = choose (window n h)
    where
    a = X * X
    b = two + X
    finish : ∀ m → cost h (2 ℕ.* (n ℕ.* m)) ≤ 2 ℕ.^ m →
      (pw (pw a n) m * pw two (n ℕ.* m)) ≲ (pw (two * pw b n) m * pw two (n ℕ.* m))
    finish m budget = ≲-trans (≲-reflexive (*-congʳ (sym (pow-pow R a n m))))
      (≲-trans (binomial R S X B l upper)
        (mul-mono (≲-trans
          (mul-mono (≲-trans (natCast-monotone budget) (≲-reflexive (natCast-pow R 2 m)))
            (≲-reflexive (pow-pow R b n m)))
          (≲-reflexive (sym (pow-* R S two (pw b n) m)))) ≲-refl))
      where
      l = n ℕ.* m
      B = cost h (2 ℕ.* l)
      upper : ∀ i → i ≤ 2 ℕ.* l → pw X i ≲ nat (B ℕ.* 2 ℕ.^ i)
      upper i le = ≲-trans (rows i) (natCast-monotone (N.≤-trans
        (N.*-monoʳ-≤ (2 ℕ.^ i) (N.^-monoˡ-≤ 2 (s≤s (N.*-monoˡ-≤ h le))))
        (N.≤-reflexive (N.*-comm (2 ℕ.^ i) B))))
    choose : (∃ λ j → 1 ≤ j × cost h (2 ℕ.* (n ℕ.* (2 ℕ.* j))) < 2 ℕ.^ j) →
      ∃ λ k → (1# ≲ k) × ((pw a n * k) ≲ ((two * pw b n) * k))
    choose (suc i , _ , bound) =
      positive-root (two * pw b n) (pw a n) (i ℕ.+ (suc i ℕ.+ 0))
        (doubled-active X n)
        (pw two (n ℕ.* m) , one≲pow R S two-active (n ℕ.* m) ,
        finish m (N.≤-trans (N.<⇒≤ bound) (N.^-monoʳ-≤ 2 (N.m≤m+n (suc i) (suc i ℕ.+ 0)))))
      where m = 2 ℕ.* suc i

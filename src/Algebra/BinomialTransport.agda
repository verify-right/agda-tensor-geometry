{-# OPTIONS --safe --without-K #-}
-- Suppose X^j ≲ B·2^j in one finite window. Expanding (2+X)^i
-- implicitly, each step compares two copies of the same left side.
-- This keeps the common factor 2^i until it can serve as a catalyst.
module Algebra.BinomialTransport where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; pow; natCast)
open import Algebra.AsymptoticRoot using (pow-+; natCast-pow)
open import Algebra.AsymptoticCatalytic using (pow-*)
open import Algebra.AsymptoticComparison using (natCast-*)
open import Data.Nat.Base using (ℕ; suc; _≤_) renaming (zero to z; _+_ to _+ₙ_; _*_ to _*ₙ_; _^_ to _^ₙ_)
import Data.Nat.Properties as N
import Relation.Binary.PropositionalEquality.Core as P
open import Relation.Binary.Core using (Rel)

module _ {c ℓ p} (R : CommutativeSemiring c ℓ)
         {_≲_ : Rel (CommutativeSemiring.Carrier R) p}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
    pw = pow R
    two = nat 2

    swap : ∀ a b d → a * (b * d) ≈ b * (a * d)
    swap a b d = trans (sym (*-assoc a b d))
      (trans (*-congʳ (*-comm a b)) (*-assoc b a d))

    twice : ∀ a → two * a ≈ a + a
    twice a = trans (distribʳ a 1# (nat 1))
      (+-cong (*-identityˡ a) (trans (*-congʳ (+-identityʳ 1#)) (*-identityˡ a)))

  module _ (X : Carrier) (B m : ℕ)
           (upper : ∀ j → j ≤ m → pw X j ≲ nat (B *ₙ 2 ^ₙ j)) where

    -- The proof uses upper only at j between a and i+a.
    transport : ∀ i a → i +ₙ a ≤ m →
      (pw two i * pw X (i +ₙ a)) ≲ (pw two a * (pw (two + X) i * nat B))
    transport z a h =
      ≲-trans (≲-reflexive (*-identityˡ _))
      (≲-trans (upper a h)
        (≲-reflexive (trans (natCast-* R B (2 ^ₙ a))
          (trans (*-comm _ _) (*-cong (natCast-pow R 2 a) (sym (*-identityˡ _)))))))
    transport (suc i) a h =
      ≲-trans (≲-reflexive (trans (*-assoc two u (X * v)) (twice _)))
        (≲-trans (add-mono left right) (≲-reflexive finish))
      where
      u = pw two i
      v = pw X (i +ₙ a)
      w = pw two a
      t = pw (two + X) i
      d = t * nat B

      left : (u * (X * v)) ≲ (two * (w * d))
      left = ≲-trans (≲-reflexive (*-congˡ (reflexive (P.cong (pw X) (P.sym eq)))))
        (≲-trans (transport i (suc a) (N.≤-trans (N.≤-reflexive eq) h))
          (≲-reflexive (*-assoc two w d)))
        where eq = N.+-suc i a

      right : (u * (X * v)) ≲ (X * (w * d))
      right = ≲-trans (≲-reflexive (swap u X v))
        (mul-mono ≲-refl (transport i a (N.≤-trans (N.n≤1+n _) h)))

      finish : two * (w * d) + X * (w * d) ≈ w * (((two + X) * t) * nat B)
      finish = trans (sym (distribʳ (w * d) two X))
        (trans (swap (two + X) w d) (*-congˡ (sym (*-assoc (two + X) t (nat B)))))

  binomial : ∀ X B l →
    (∀ j → j ≤ 2 *ₙ l → pw X j ≲ nat (B *ₙ 2 ^ₙ j)) →
    (pw (X * X) l * pw two l) ≲ ((nat B * pw (two + X) l) * pw two l)
  binomial X B l upper =
    ≲-trans (≲-reflexive (trans (*-comm _ _) (*-congˡ expand)))
      (≲-trans (transport X B (2 *ₙ l) upper l l (N.≤-reflexive eq))
        (≲-reflexive (trans (*-comm _ _) (*-congʳ (*-comm _ _)))))
    where
    eq = P.cong (l +ₙ_) (P.sym (N.+-identityʳ l))
    expand : pw (X * X) l ≈ pw X (l +ₙ l)
    expand = trans (pow-* R S X X l) (sym (pow-+ R X l l))

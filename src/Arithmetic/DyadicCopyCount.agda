{-# OPTIONS --safe --without-K #-}
-- Copy counts for the rate condition of `Approx`.
--
-- A tensor with R index tuples per level j needs R^j direct copies, one for each output index of Xʲ.  The
-- comparison `Approx h s c n` asks m^(s+1) ≤ 2^n for m copies.  Take D = R^(s+1), so R^(s+1) ≤ 2^D since
-- n < 2^n.  Then (R^j)^(s+1) = (R^(s+1))^j ≤ 2^(D·j), which is at most 2^n as soon as D·j ≤ n.  No primitivity
-- or growth assumption on the tensor is needed; the threshold D only depends on R and s.
module Arithmetic.DyadicCopyCount where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _<_; _^_) renaming (_*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; ∃)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)

n<2^n : ∀ n → n < 2 ^ n
n<2^n ℕ.zero = ℕ.s≤s ℕ.z≤n
n<2^n (suc n) = NP.≤-trans (NP.+-mono-≤ (NP.m^n>0 2 n) (n<2^n n))
  (NP.≤-reflexive (sym (cong (2 ^ n ℕ.+_) (NP.+-identityʳ (2 ^ n)))))

-- R^(s+1) ≤ 2^D for D = R^(s+1).
copy-exponent : ∀ R s → R ^ suc s ≤ 2 ^ (R ^ suc s)
copy-exponent R s = NP.<⇒≤ (n<2^n (R ^ suc s))

-- (R^j)^(s+1) ≤ 2^n once D·j ≤ n.
copies-fit : ∀ R s j n → (R ^ suc s) ×ₙ j ≤ n → (R ^ j) ^ suc s ≤ 2 ^ n
copies-fit R s j n le = NP.≤-trans
  (NP.≤-reflexive (trans (NP.^-*-assoc R j (suc s)) (trans (cong (R ^_) (NP.*-comm j (suc s)))
    (sym (NP.^-*-assoc R (suc s) j)))))
  (NP.≤-trans (NP.^-monoˡ-≤ j (copy-exponent R s))
    (NP.≤-trans (NP.≤-reflexive (NP.^-*-assoc 2 (R ^ suc s) j)) (NP.^-monoʳ-≤ 2 le)))

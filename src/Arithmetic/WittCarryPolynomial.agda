{-# OPTIONS --safe --without-K #-}
-- Universal Witt carry polynomial of a prime p, with coefficients in ℕ:
--   (x + y)^p = x^p + y^p + p · c_p(x,y),   c_p(x,y) = Σ_{0<k<p} (C(p,k)/p) · x^k · y^(p−k).
-- The identity holds in every commutative semiring, so in every commutative ring R the carry is
--   (x^p + y^p − (x+y)^p)/p = −c_p(x,y).
-- Integrality uses p ∣ C(p,k) (`Arithmetic.BinomialPrimeDivisibility`); the expansion is
-- `Algebra.Properties.CommutativeSemiring.Binomial.theorem`.
-- Reference: Witt (1936); Hazewinkel, "Witt vectors. Part 1", §5 (https://arxiv.org/abs/0804.3888).
module Arithmetic.WittCarryPolynomial where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ; inject₁)
import Data.Fin.Base as F
open import Data.Fin.Properties using (toℕ<n; toℕ-inject₁; toℕ-fromℕ)
open import Data.Nat.Base as ℕ using (ℕ; suc; _∸_)
open import Data.Nat.Combinatorics using (_C_; nCn≡1)
open import Data.Nat.DivMod using (_/_; m*[n/m]≡n)
open import Data.Nat.Primality using (Prime; prime⇒nonZero)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Data.Nat.Divisibility using (_∣_)
open import Arithmetic.BinomialPrimeDivisibility using (prime-∣-choose)

module _ {a ℓ} (S : CommutativeSemiring a ℓ) where
  open CommutativeSemiring S
  open import Algebra.Properties.Semiring.Exp semiring using (_^_)
  open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-congʳ; ×-cong; ×-homo-1)
  open import Algebra.Properties.Semiring.Mult semiring using (×-assocˡ)
  open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-init-last)
  open import Algebra.Properties.Semiring.Sum semiring using (sum-cong-≋)
  import Algebra.Properties.CommutativeSemiring.Binomial S as B
  open import Relation.Binary.Reasoning.Setoid setoid

  module _ (x y : Carrier) (n : ℕ) where
    -- middle coefficient C(n+1, k)/(n+1) at k = i+1, i < n
    coeff : Fin n → ℕ
    coeff i = (suc n C suc (toℕ i)) / suc n

    mterm : Fin n → Carrier
    mterm i = coeff i × (x ^ suc (toℕ i) * y ^ (suc n ∸ suc (toℕ i)))

    carryPoly : Carrier
    carryPoly = sum mterm

  open import Algebra.Properties.CommutativeMonoid.Mult +-commutativeMonoid using (×-distrib-+)

  -- p × (q × u) = C × u when p ∣ C and q = C / p
  scale : ∀ p c u → .{{_ : ℕ.NonZero p}} → p ∣ c → (p × ((c / p) × u)) ≈ (c × u)
  scale p c u d = trans (×-assocˡ u p (c / p)) (×-cong (m*[n/m]≡n d) refl)

  scale-sum : ∀ m (f : Fin m → Carrier) k → sum (λ i → k × f i) ≈ k × sum f
  scale-sum ℕ.zero f k = sym (zero× k)
    where
      zero× : ∀ k → (k × 0#) ≈ 0#
      zero× ℕ.zero = refl
      zero× (suc q) = trans (+-congˡ (zero× q)) (+-identityˡ 0#)
  scale-sum (suc m) f k =
    trans (+-congˡ (scale-sum m (λ i → f (F.suc i)) k)) (sym (×-distrib-+ (f F.zero) (sum (λ i → f (F.suc i))) k))

  -- Universal carry identity.
  carry-identity : ∀ x y n → Prime (suc n) → (x + y) ^ suc n ≈ (x ^ suc n + y ^ suc n) + suc n × carryPoly x y n
  carry-identity x y n pr = begin
    (x + y) ^ suc n ≈⟨ B.theorem (suc n) x y ⟩
    sum t ≈⟨ refl ⟩
    t F.zero + sum (λ i → t (F.suc i)) ≈⟨ +-cong head (sum-init-last (λ i → t (F.suc i))) ⟩
    y ^ suc n + (sum (λ i → t (F.suc (inject₁ i))) + t (F.suc (fromℕ n))) ≈⟨ +-congˡ (+-cong mid last) ⟩
    y ^ suc n + (suc n × carryPoly x y n + x ^ suc n) ≈⟨ +-congˡ (+-comm _ _) ⟩
    y ^ suc n + (x ^ suc n + suc n × carryPoly x y n) ≈⟨ sym (+-assoc _ _ _) ⟩
    (y ^ suc n + x ^ suc n) + suc n × carryPoly x y n ≈⟨ +-congʳ (+-comm _ _) ⟩
    (x ^ suc n + y ^ suc n) + suc n × carryPoly x y n ∎
    where
    instance _ = prime⇒nonZero pr
    t = B.binomialTerm x y (suc n)
    head : t F.zero ≈ y ^ suc n
    head = trans (×-homo-1 _) (*-identityˡ _)
    last : t (F.suc (fromℕ n)) ≈ x ^ suc n
    last = begin
      (suc n C toℕ (F.suc (fromℕ n))) × (x ^ toℕ (F.suc (fromℕ n)) * y ^ (suc n ∸ toℕ (F.suc (fromℕ n))))
        ≈⟨ reflexive (P.cong (λ k → (suc n C k) × (x ^ k * y ^ (suc n ∸ k))) (P.cong suc (toℕ-fromℕ n))) ⟩
      (suc n C suc n) × (x ^ suc n * y ^ (suc n ∸ suc n))
        ≈⟨ reflexive (P.cong (λ c → c × (x ^ suc n * y ^ (suc n ∸ suc n))) (nCn≡1 (suc n))) ⟩
      1 × (x ^ suc n * y ^ (suc n ∸ suc n))
        ≈⟨ trans (×-homo-1 _) (trans (*-congˡ (reflexive (P.cong (y ^_) (NP.n∸n≡0 (suc n))))) (*-identityʳ _)) ⟩
      x ^ suc n ∎
    mid-i : ∀ i → suc n × mterm x y n i ≈ t (F.suc (inject₁ i))
    mid-i i = trans (scale (suc n) (suc n C suc (toℕ i)) _ (prime-∣-choose n (toℕ i) pr (ℕ.s≤s (toℕ<n i))))
                    (reflexive (P.cong (λ k → (suc n C k) × (x ^ k * y ^ (suc n ∸ k))) (P.sym (P.cong suc (toℕ-inject₁ i)))))
    mid : sum (λ i → t (F.suc (inject₁ i))) ≈ suc n × carryPoly x y n
    mid = trans (sym (sum-cong-≋ mid-i)) (scale-sum n (mterm x y n) (suc n))

{-# OPTIONS --safe --without-K #-}
-- A ring homomorphism h : S → T carries the universal Witt carry polynomial
-- (`Arithmetic.WittCarryPolynomial.carryPoly`) to the carry polynomial of T:
--   h (c_p(x,y)) ≈ c_p(h x, h y),
-- and `carryPoly` respects ≈ in its arguments. Both follow termwise from h preserving sums, n-fold sums and powers.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Arithmetic.WittCarryHom where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Arithmetic.WittCarryPolynomial using (carryPoly)
import Algebra.Properties.Semiring.Exp
import Algebra.Properties.Semiring.Mult
import Algebra.Properties.Semiring.Sum
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.DivMod using (_/_)

-- ≈ in the arguments (same ring).
module Cong {c ℓ} (S : CommutativeRing c ℓ) where
  private
    module S = CommutativeRing S
    module E = Algebra.Properties.Semiring.Exp S.semiring
    module M = Algebra.Properties.Semiring.Mult S.semiring
    module Σ = Algebra.Properties.Semiring.Sum S.semiring

  pow-cong : ∀ {x y} k → x S.≈ y → x E.^ k S.≈ y E.^ k
  pow-cong zero e = S.refl
  pow-cong (suc k) e = S.*-cong e (pow-cong k e)

  carryPoly-cong : ∀ {x x′ y y′} n → x S.≈ x′ → y S.≈ y′ → carryPoly S.commutativeSemiring x y n S.≈ carryPoly S.commutativeSemiring x′ y′ n
  carryPoly-cong n ex ey = Σ.sum-cong-≋ {n} (λ i → M.×-congʳ ((suc n C suc (toℕ i)) / suc n) (S.*-cong (pow-cong (suc (toℕ i)) ex) (pow-cong (suc n ∸ suc (toℕ i)) ey)))

module _ {c ℓ c′ ℓ′} (S : CommutativeRing c ℓ) (T : CommutativeRing c′ ℓ′)
  (h : CommutativeRing.Carrier S → CommutativeRing.Carrier T)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing S) (CommutativeRing.rawRing T) h) where
  private
    module S = CommutativeRing S
    module T = CommutativeRing T
    module H = IsRingHomomorphism hom
    module ES = Algebra.Properties.Semiring.Exp S.semiring
    module ET = Algebra.Properties.Semiring.Exp T.semiring
    module MS = Algebra.Properties.Semiring.Mult S.semiring
    module MT = Algebra.Properties.Semiring.Mult T.semiring
    module SS = Algebra.Properties.Semiring.Sum S.semiring
    module ST = Algebra.Properties.Semiring.Sum T.semiring

  hom-pow : ∀ x k → h (x ES.^ k) T.≈ h x ET.^ k
  hom-pow x zero = H.1#-homo
  hom-pow x (suc k) = T.trans (H.*-homo x _) (T.*-congˡ (hom-pow x k))

  hom-mult : ∀ k u → h (k MS.× u) T.≈ k MT.× h u
  hom-mult zero u = H.0#-homo
  hom-mult (suc k) u = T.trans (H.+-homo u _) (T.+-congˡ (hom-mult k u))

  hom-sum : ∀ m (f : Fin m → S.Carrier) → h (SS.sum f) T.≈ ST.sum (λ i → h (f i))
  hom-sum zero f = H.0#-homo
  hom-sum (suc m) f = T.trans (H.+-homo (f F.zero) _) (T.+-congˡ (hom-sum m (λ i → f (F.suc i))))

  hom-carryPoly : ∀ x y n → h (carryPoly S.commutativeSemiring x y n) T.≈ carryPoly T.commutativeSemiring (h x) (h y) n
  hom-carryPoly x y n = T.trans (hom-sum n _) (ST.sum-cong-≋ {n} (λ i →
    T.trans (hom-mult ((suc n C suc (toℕ i)) / suc n) _)
      (MT.×-congʳ ((suc n C suc (toℕ i)) / suc n) (T.trans (H.*-homo _ _) (T.*-cong (hom-pow x (suc (toℕ i))) (hom-pow y (suc n ∸ suc (toℕ i))))))))

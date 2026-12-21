{-# OPTIONS --safe --without-K #-}
-- An injective e : Fin m → Fin n selects columns of a rectangular matrix.
-- Row i of the selection matrix is the standard basis row at column e i, and
-- the scatter matrix is its transpose (a 1 in row e i of column i). Over a
-- commutative semiring, selection · scatter equals the identity.
--
-- Assumption. e is injective: e i ≡ e j implies i ≡ j.
--
-- This is the rectangular semiring form of the permutation identity
-- Pσ · Qσ ≋ I in Matrix.DeterminantReindex. Lang, Algebra, GTM 211, Ch. XIII §4
-- is the square source; the rectangular identity is elementary. Not a port of
-- a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SelectionScatter {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; sum-zero; delta-left)

I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
I-diag zero    = refl
I-diag (suc a) = I-diag a

I-off : ∀ {n} {a b : Fin n} → a ≢ b → I a b ≈ 0#
I-off {a = zero}  {zero}  ne = ⊥-elim (ne P.refl)
I-off {a = zero}  {suc b} ne = refl
I-off {a = suc a} {zero}  ne = refl
I-off {a = suc a} {suc b} ne = I-off (λ eq → ne (P.cong suc eq))

-- One nonzero summand. The zero-index tail is a sum of zeros.
sum-single : ∀ {m} (t : Fin m) (f : Fin m → Carrier) → (∀ s → s ≢ t → f s ≈ 0#) → sum f ≈ f t
sum-single zero f z = trans (+-cong refl (zeros (λ i → z (suc i) (λ ())))) (+-identityʳ _)
  where
  zeros : ∀ {n} {g : Fin n → Carrier} → (∀ i → g i ≈ 0#) → sum g ≈ 0#
  zeros {n} zg = trans (sum-cong-≋ {n} zg) (sum-zero n)
sum-single (suc t) f z =
  trans (+-cong (z zero (λ ()))
                (sum-single t (λ i → f (suc i))
                  (λ s ne → z (suc s) (λ eq → ne (suc-injective eq)))))
        (+-identityˡ _)

module Injective {m n} (e : Fin m → Fin n) (inj : ∀ {i j} → e i ≡ e j → i ≡ j) where

  -- Row i has its 1 in column e i.
  selection : Matrix m n
  selection i j = I (e i) j

  -- Column i has its 1 in row e i.
  scatter : Matrix n m
  scatter j i = I j (e i)

  selection-scatter : selection · scatter ≋ I
  selection-scatter i k = trans (delta-left (e i) (λ j → I j (e k))) (same (e i ≟ e k))
    where
    on-diag : ∀ {p} {a b : Fin p} → a ≡ b → I a b ≈ 1#
    on-diag {a = a} P.refl = I-diag a

    same : Dec (e i ≡ e k) → I (e i) (e k) ≈ I i k
    same (yes eq) = trans (on-diag eq) (sym (on-diag (inj eq)))
    same (no ne)  = trans (I-off ne) (sym (I-off (λ eq → ne (P.cong e eq))))

  -- Scatter applied on the left to the column v.
  extend : (Fin m → Carrier) → Fin n → Carrier
  extend v j = sum (λ i → I j (e i) * v i)

  extend-miss : ∀ v j → (∀ i → j ≢ e i) → extend v j ≈ 0#
  extend-miss v j miss =
    trans (sum-cong-≋ {m} (λ i → trans (*-congʳ (I-off (miss i))) (zeroˡ (v i))))
          (sum-zero m)

  extend-hit : ∀ v i → extend v (e i) ≈ v i
  extend-hit v i =
    trans (sum-single i (λ k → I (e i) (e k) * v k) off)
          (trans (*-congʳ (I-diag (e i))) (*-identityˡ (v i)))
    where
    off : ∀ k → k ≢ i → I (e i) (e k) * v k ≈ 0#
    off k ne = trans (*-congʳ (I-off (λ eq → ne (P.sym (inj eq))))) (zeroˡ (v k))

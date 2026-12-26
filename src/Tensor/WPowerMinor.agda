{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.WPowerMinor {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; _^_; _≤_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
import Relation.Binary.PropositionalEquality as Eq
open import Data.Fin.Properties using (remQuot-combine)
open import Tensor.WBorderTwo R P L nontrivial using (W)
open import Tensor.Legwise using (module Ops)
open Ops commutativeSemiring using (power)
open import Matrix.Base semiring using (I)
import Matrix.Kronecker commutativeSemiring as K
import Tensor.BorderFlattening R P L nontrivial as BF
import Tensor.Decomposition commutativeSemiring as E
open import Tensor.Degeneration commutativeSemiring (CommutativeRing.commutativeSemiring P) L using (Approx; embed)

private
  flipBit : Fin 2 → Fin 2
  flipBit zero = suc zero
  flipBit (suc zero) = zero

  bit : ∀ i j → W (i , flipBit j , zero , tt) ≈ I i j
  bit zero zero = refl
  bit zero (suc zero) = refl
  bit (suc zero) zero = refl
  bit (suc zero) (suc zero) = refl

  -- Select the second and third coordinates one bit at a time.
  digits : (Fin 2 → Fin 2) → (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k)
  digits f N.zero _ = zero
  digits f (N.suc k) i =
    let a , b = remQuot {2} (2 ^ k) i
    in combine (f a) (digits f k b)

  low : Fin 2 → Fin 2
  low _ = zero

-- Row i and column (bitwise complement of j, all zeros) give δᵢⱼ.
W-minor : ∀ k (i j : Fin (2 ^ k)) →
  power W k (i , digits flipBit k j , digits low k j , tt) ≈ I i j
W-minor N.zero zero zero = refl
W-minor (N.suc k) i j = trans step (K.identity {2} {2 ^ k} i j)
  where
  a = proj₁ (remQuot {2} (2 ^ k) i)
  b = proj₂ (remQuot {2} (2 ^ k) i)
  entry : (Fin 2 × Fin (2 ^ k)) → (Fin 2 × Fin (2 ^ k)) → Carrier
  entry (u , v) (w , z) = W (a , u , w , tt) * power W k (b , v , z , tt)
  expand : (u : Fin 2) (v : Fin (2 ^ k)) →
    power W (N.suc k) (i , combine (flipBit u) (digits flipBit k v) ,
      combine (low u) (digits low k v) , tt) ≈ I a u * I b v
  expand u v = trans (reflexive (Eq.cong₂ entry
    (remQuot-combine {k = 2 ^ k} (flipBit u) (digits flipBit k v))
    (remQuot-combine {k = 2 ^ k} (low u) (digits low k v))))
    (*-cong (bit a u) (W-minor k b v))
  step = expand (proj₁ (remQuot {2} (2 ^ k) j)) (proj₂ (remQuot {2} (2 ^ k) j))

W-power-border-lower : ∀ k {h r} → Approx (power W k) h r → 2 ^ k ≤ r
W-power-border-lower k ap = BF.border-cut {ds = (2 ^ k) ∷ []}
  {es = (2 ^ k) ∷ (2 ^ k) ∷ []} ap (λ i → i , tt)
  (λ j → digits flipBit k j , digits low k j , tt) (W-minor k)

W-power-lower : ∀ k {r} → E.Exact (power W k) r → 2 ^ k ≤ r
W-power-lower k e = W-power-border-lower k (embed e)

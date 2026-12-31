{-# OPTIONS --safe --without-K #-}
-- Row form of the allocation bound for the three lines of a two-site
-- frame. For any k expanded rows ρ and k columns,
--
--   |minor| ≤ ∏ₜ Σᵢ |V (block ρₜ) i|        (`row-minor-bound`),
--
-- and for the whole 2r×2r frame |det| ≤ (∏ⱼ Σᵢ |V j i|)²
-- (`row-allocation-bound`).
--
-- Proof. Write the transposed minor as W · B, where W t (i , a) is
-- V (block ρₜ) i when a is the coordinate of ρₜ and 0 otherwise, and
-- B (i , a) s = [i = col s] · lin(s)ₐ. The minors of B are minors of
-- the frame of the identity matrix, so `minor-bound` puts them in
-- {-1,0,1}. Cauchy–Binet (`IncidenceMixture.mixture`) then bounds the
-- determinant by the product of the row norms of W. No Laplace
-- expansion by row blocks or multinomial count is needed.
module Arithmetic.AllocationRowBound where

open import Data.Nat.Base as Nat using (ℕ; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_]; ∣_∣)
import Data.Integer.Properties as IP
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; quotient; remainder)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Vec.Base using (tabulate)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Matrix.Base as Mat
open Mat IP.+-*-semiring using (Matrix; _·_; I; delta-right; sum; sum-cong-≋)
private module MN = Mat N.+-*-semiring
import Matrix.Kronecker as Kron
open import Matrix.IncidenceMinors using (Small; neg; nil; pos)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; det-cong)
open import Matrix.Determinant.Transpose IP.+-*-commutativeRing using (det-transpose)
open import Arithmetic.IncidenceMixture using (volume; mixture)
open import Arithmetic.MinorProductBound using (sumN)
open import Arithmetic.MixedEdgeDeterminant using (abs-I; sumN≡sum; volume-cong-rows)
open import Arithmetic.AllocationBound using (Line; vec; frame; minor; minor-bound)

private
  small : ∀ x → ∣ x ∣ ≤ 1 → Small x
  small (+ 0) _ = nil
  small (+ 1) _ = pos
  small (+ (Nat.suc (Nat.suc _))) (s≤s ())
  small -[1+ 0 ] _ = neg
  small -[1+ Nat.suc _ ] (s≤s ())

  unit-volume : ∀ {k m} (col : Fin k → Fin m) → volume (tabulate (λ s i → I i (col s))) ≡ 1
  unit-volume {Nat.zero} col = refl
  unit-volume {Nat.suc k} col = cong₂ _*_ one (unit-volume (λ s → col (suc s)))
    where
    c = col zero
    one = trans (sumN≡sum (λ i → ∣ I i c ∣))
      (trans (MN.sum-cong-≋ (λ i → trans (abs-I i c) (sym (N.*-identityˡ (MN.I i c)))))
        (MN.delta-right c (λ _ → 1)))

  collect : ∀ v p q z → (v Z.* p) Z.* (q Z.* z) ≡ (v Z.* (q Z.* z)) Z.* p
  collect v p q z = trans (IP.*-assoc v p (q Z.* z))
    (trans (cong (v Z.*_) (IP.*-comm p (q Z.* z))) (sym (IP.*-assoc v (q Z.* z) p)))

  turn : ∀ v q z → v Z.* (q Z.* z) ≡ (v Z.* z) Z.* q
  turn v q z = trans (cong (v Z.*_) (IP.*-comm q z)) (sym (IP.*-assoc v z q))

module _ {r m k : ℕ} (V : Matrix r m) (col : Fin k → Fin m)
         (lin : Fin k → Line) (ρ : Fin k → Fin (r * 2)) where

  private
    block : Fin k → Fin r
    block t = quotient 2 (ρ t)

    coord : Fin k → Fin 2
    coord t = remainder {r} 2 (ρ t)

    entry : Fin k → Fin m → Fin 2 → ℤ
    entry t i a = V (block t) i Z.* I a (coord t)

    W : Matrix k (m * 2)
    W t x = entry t (quotient 2 x) (remainder {m} 2 x)

    B : Matrix (m * 2) k
    B x s = frame I col lin s x

    W-at : ∀ t i a → W t (combine i a) ≡ entry t i a
    W-at t i a = cong₂ (λ x y → entry t x y)
      (cong proj₁ (remQuot-combine i a)) (cong proj₂ (remQuot-combine i a))

    B-at : ∀ i a s → B (combine i a) s ≡ I i (col s) Z.* vec (lin s) a
    B-at i a s = cong₂ (λ x y → I x (col s) Z.* vec (lin s) y)
      (cong proj₁ (remQuot-combine i a)) (cong proj₂ (remQuot-combine i a))

    product : ∀ t s → (W · B) t s ≡ minor V col lin ρ s t
    product t s = trans (Kron.sum-combine IP.+-*-commutativeSemiring m {2} (λ x → W t x Z.* B x s))
      (trans (sum-cong-≋ inner)
        (delta-right (col s) (λ i → V (block t) i Z.* vec (lin s) (coord t))))
      where
      inner : ∀ i → sum (λ a → W t (combine i a) Z.* B (combine i a) s)
        ≡ (V (block t) i Z.* vec (lin s) (coord t)) Z.* I i (col s)
      inner i = trans (sum-cong-≋ (λ a → trans (cong₂ Z._*_ (W-at t i a) (B-at i a s))
          (collect (V (block t) i) (I a (coord t)) (I i (col s)) (vec (lin s) a))))
        (trans (delta-right (coord t) (λ a → V (block t) i Z.* (I i (col s) Z.* vec (lin s) a)))
          (turn (V (block t) i) (I i (col s)) (vec (lin s) (coord t))))

    cost : ∀ t → MN.sum (λ x → ∣ W t x ∣) ≡ MN.sum (λ i → ∣ V (block t) i ∣)
    cost t = trans (Kron.sum-combine N.+-*-commutativeSemiring m {2} (λ x → ∣ W t x ∣))
      (MN.sum-cong-≋ (λ i → trans (MN.sum-cong-≋ (each i))
        (MN.delta-right (coord t) (λ _ → ∣ V (block t) i ∣))))
      where
      each : ∀ i a → ∣ W t (combine i a) ∣ ≡ ∣ V (block t) i ∣ * MN.I a (coord t)
      each i a = trans (cong ∣_∣ (W-at t i a))
        (trans (IP.abs-* (V (block t) i) (I a (coord t)))
          (cong (∣ V (block t) i ∣ *_) (abs-I a (coord t))))

    B-small : (e : Fin k → Fin (m * 2)) → Small (det (λ i j → B (e i) j))
    B-small e = small _ (N.≤-trans
      (N.≤-reflexive (cong ∣_∣ (det-transpose (minor I col lin e))))
      (N.≤-trans (minor-bound I col lin e) (N.≤-reflexive (unit-volume col))))

  row-minor-bound : ∣ det (minor V col lin ρ) ∣
    ≤ volume (tabulate (λ t i → V (quotient 2 (ρ t)) i))
  row-minor-bound = N.≤-trans
    (N.≤-reflexive (cong ∣_∣ (sym (trans (det-cong product) (det-transpose (minor V col lin ρ))))))
    (N.≤-trans (mixture W B B-small)
      (N.≤-reflexive (volume-cong-rows W (λ t i → V (block t) i) cost)))

private
  doubled : ∀ r {m} (V : Matrix r m) →
    volume (tabulate {n = r * 2} (λ l → V (quotient 2 l))) ≡ volume (tabulate V) * volume (tabulate V)
  doubled Nat.zero V = refl
  doubled (Nat.suc r) V = trans (cong (λ x → a * (a * x)) (doubled r (λ j → V (suc j))))
    (trans (sym (N.*-assoc a a (b * b)))
      (trans (N.*-assoc a a (b * b))
        (trans (cong (a *_) (trans (sym (N.*-assoc a b b))
          (trans (cong (_* b) (N.*-comm a b)) (N.*-assoc b a b))))
          (sym (N.*-assoc a b (a * b))))))
    where
    a = sumN (λ i → ∣ V zero i ∣)
    b = volume (tabulate (λ j → V (suc j)))

-- |det frame| ≤ (∏ⱼ Σᵢ |V j i|)².
row-allocation-bound : ∀ {r m} (V : Matrix r m) (col : Fin (r * 2) → Fin m) (lin : Fin (r * 2) → Line) →
  ∣ det (frame V col lin) ∣ ≤ volume (tabulate V) * volume (tabulate V)
row-allocation-bound {r} V col lin = N.≤-trans (row-minor-bound V col lin (λ l → l))
  (N.≤-reflexive (doubled r V))

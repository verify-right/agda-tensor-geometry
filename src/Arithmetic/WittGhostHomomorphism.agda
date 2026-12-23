{-# OPTIONS --safe --without-K #-}
-- Witt addition and multiplication over ℤ are compatible with ghost components modulo p^L.
--
-- Let S_i, P_i ∈ ℤ[x₀..x_{K−1}, y₀..y_{K−1}] be the Witt addition and multiplication polynomials
-- (`Polynomial.WittAddition`, Hazewinkel, Witt vectors I, §5) and, for integer sequences u, v,
--     (u ⊞ v) i = S_i(u,v),   (u ⊠ v) i = P_i(u,v)                         (`sumW`, `prodW`).
-- Evaluation at integers is a ring homomorphism commuting with ghost components, so for m < K
--     w_m(u ⊞ v) = w_m(u) + w_m(v),   w_m(u ⊠ v) = w_m(u) · w_m(v)          (`ghost-sumW`, `ghost-prodW`).
-- With `Arithmetic.GhostFactorisation` (w_m mod p^L depends on the first L coordinates mod p) this gives, for
-- L ≤ m+1, m < K, and any integer sequence z whose first L coordinates are congruent mod p to those of u ⊞ v:
--     p^L ∣ w_m(z) − (w_m(u) + w_m(v))                                      (`theta-additive`),
-- and likewise for ⊠ (`theta-multiplicative`). So θ_m = w_m mod p^L : W_L(ℤ/p) → ℤ/p^L, defined on residue vectors
-- by any integer lift, turns Witt sum and product (computed on lifts) into sum and product in ℤ/p^L.
-- Not proved: that the residues of u ⊞ v depend only on the residues of u, v (the W_L(ℤ/p) ring structure);
-- the statements above do not need it, since they are phrased on integer lifts.
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _<_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittGhostHomomorphism (K n : ℕ) (prime : Prime (suc n)) where

open import Data.Fin.Base using (Fin; splitAt; toℕ; _↑ˡ_; _↑ʳ_; fromℕ<)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; toℕ-fromℕ<)
open import Data.Sum.Base using ([_,_]′)
open import Data.Integer.Base as ℤ using (ℤ; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Properties using () renaming (_<?_ to _<?ⁿ_)
import Data.Nat.Properties as NP
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Morphism.Construct.Identity as Id
open import Finite.SumZ using (sumZ-cong)
open import Arithmetic.DiagonalNecessity using (pw)
import Arithmetic.GhostLift as GL
open import Arithmetic.GhostFactorisation using (residue; ghost-residue-invariant)
import Arithmetic.WittGhostBridge as Br
import Polynomial.Multivariate ZP.+-*-commutativeRing as MV
import Polynomial.WittAddition K n prime as W2
import Polynomial.GhostMap
import Polynomial.Dwork

private
  ℤR = ZP.+-*-commutativeRing
  k2 = K ℕ.+ K
  module A2 = CommutativeRing (MV.Multi k2)

import Polynomial.WittDwork k2 n prime as D2
import Polynomial.Dwork ℤR n (λ x → x) (Id.isRingHomomorphism (CommutativeRing.rawRing ℤR) (CommutativeRing.refl ℤR)) as PD

-- Evaluation of polynomials in 2K variables at a pair of integer sequences.
module EZ = MV.Eval ℤR (λ x → x) (Id.isRingHomomorphism (CommutativeRing.rawRing ℤR) (CommutativeRing.refl ℤR))

ρ : (ℕ → ℤ) → (ℕ → ℤ) → Fin k2 → ℤ
ρ u v j = [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt K j)

ev : (ℕ → ℤ) → (ℕ → ℤ) → A2.Carrier → ℤ
ev u v F = EZ.ev k2 F (ρ u v)

ev-hom : ∀ u v → IsRingHomomorphism (CommutativeRing.rawRing (MV.Multi k2)) (CommutativeRing.rawRing ℤR) (ev u v)
ev-hom u v = EZ.ev-hom k2 (ρ u v)

module GM (u v : ℕ → ℤ) = Polynomial.GhostMap (MV.Multi k2) ℤR n (ev u v) (ev-hom u v)

-- Witt sum and product of integer sequences: evaluate S_i, P_i.
sumW prodW : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ
sumW u v i = ev u v (W2.S i)
prodW u v i = ev u v (W2.P i)

ev-X : ∀ u v i → i < K → ev u v (W2.X i) ≡ u i
ev-X u v i i<K with i <?ⁿ K
... | yes i<K′ = trans (EZ.ev-var (fromℕ< i<K′ ↑ˡ K) (ρ u v))
    (trans (cong [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt-↑ˡ K (fromℕ< i<K′) K))
           (cong u (toℕ-fromℕ< i<K′)))
... | no ¬ = ⊥-elim (¬ i<K)

ev-Y : ∀ u v i → i < K → ev u v (W2.Y i) ≡ v i
ev-Y u v i i<K with i <?ⁿ K
... | yes i<K′ = trans (EZ.ev-var (K ↑ʳ fromℕ< i<K′) (ρ u v))
    (trans (cong [ (λ a → u (toℕ a)) , (λ a → v (toℕ a)) ]′ (splitAt-↑ʳ K K (fromℕ< i<K′)))
           (cong v (toℕ-fromℕ< i<K′)))
... | no ¬ = ⊥-elim (¬ i<K)

-- Ghost components over ℤ are determined by the coordinates i ≤ m.
ghost-ext : ∀ m (x y : ℕ → ℤ) → (∀ i → i ≤ m → x i ≡ y i) → GL.ghost (suc n) m x ≡ GL.ghost (suc n) m y
ghost-ext m x y h = sumZ-cong (suc m) (λ i i<sm → cong (λ t → pw (suc n) i * GL.zpow t (suc n ℕ.^ (m ℕ.∸ i))) (h i (NP.≤-pred i<sm)))

private
  lt : ∀ {i m} → i ≤ m → m < K → i < K
  lt i≤m m<K = NP.≤-trans (ℕ.s≤s i≤m) m<K

  bridge : ∀ m x → PD.ghost m x ≡ GL.ghost (suc n) m x
  bridge = Br.ghost-bridge n

-- w_m(u ⊞ v) = w_m(u) + w_m(v) for m < K.
ghost-sumW : ∀ u v m → m < K → GL.ghost (suc n) m (sumW u v) ≡ GL.ghost (suc n) m u + GL.ghost (suc n) m v
ghost-sumW u v m m<K = trans (sym (bridge m (sumW u v)))
  (trans (sym (GM.ghost-map u v m W2.S))
  (trans (H.⟦⟧-cong (W2.ghost-S m))
  (trans (H.+-homo _ _)
  (cong₂ _+_
    (trans (GM.ghost-map u v m W2.X) (trans (bridge m _) (ghost-ext m _ u (λ i i≤m → ev-X u v i (lt i≤m m<K)))))
    (trans (GM.ghost-map u v m W2.Y) (trans (bridge m _) (ghost-ext m _ v (λ i i≤m → ev-Y u v i (lt i≤m m<K)))))))))
  where module H = IsRingHomomorphism (ev-hom u v)

-- w_m(u ⊠ v) = w_m(u) · w_m(v) for m < K.
ghost-prodW : ∀ u v m → m < K → GL.ghost (suc n) m (prodW u v) ≡ GL.ghost (suc n) m u * GL.ghost (suc n) m v
ghost-prodW u v m m<K = trans (sym (bridge m (prodW u v)))
  (trans (sym (GM.ghost-map u v m W2.P))
  (trans (H.⟦⟧-cong (W2.ghost-P m))
  (trans (H.*-homo _ _)
  (cong₂ _*_
    (trans (GM.ghost-map u v m W2.X) (trans (bridge m _) (ghost-ext m _ u (λ i i≤m → ev-X u v i (lt i≤m m<K)))))
    (trans (GM.ghost-map u v m W2.Y) (trans (bridge m _) (ghost-ext m _ v (λ i i≤m → ev-Y u v i (lt i≤m m<K)))))))))
  where module H = IsRingHomomorphism (ev-hom u v)

-- A sequence z that agrees with u ⊞ v modulo p in the first L coordinates has w_m(z) ≡ w_m(u)+w_m(v) mod p^L.
theta-additive : ∀ u v z m L → m < K → L ≤ suc m →
  (∀ i → i < L → residue n (z i) ≡ residue n (sumW u v i)) →
  pw (suc n) L ∣ (GL.ghost (suc n) m z - (GL.ghost (suc n) m u + GL.ghost (suc n) m v))
theta-additive u v z m L m<K le h =
  subst (λ t → pw (suc n) L ∣ (GL.ghost (suc n) m z - t)) (ghost-sumW u v m m<K) (ghost-residue-invariant n m L z (sumW u v) le h)

theta-multiplicative : ∀ u v z m L → m < K → L ≤ suc m →
  (∀ i → i < L → residue n (z i) ≡ residue n (prodW u v i)) →
  pw (suc n) L ∣ (GL.ghost (suc n) m z - (GL.ghost (suc n) m u * GL.ghost (suc n) m v))
theta-multiplicative u v z m L m<K le h =
  subst (λ t → pw (suc n) L ∣ (GL.ghost (suc n) m z - t)) (ghost-prodW u v m m<K) (ghost-residue-invariant n m L z (prodW u v) le h)

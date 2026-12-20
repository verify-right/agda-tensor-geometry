{-# OPTIONS --safe --without-K #-}
-- Tail bound for discarded high-height terms of a sign-restricted sum.
--
-- Let R_j (j < J) be sign restrictions of T^⊠n, that is, R_j = act B_j (T^⊠n) with every matrix of B_j having
-- entries in {−1, 0, 1}, and let h_j ≥ L. Then every entry satisfies
--   ∣Σ_j 2^(−h_j) R_j(x)∣ ≤ J · ‖T‖₁^n / 2^L.
-- To keep the statement integral, write the terms over a common denominator 2^D with h_j = D − g_j, so that
-- h_j ≥ L becomes L + g_j ≤ D. Multiplying both sides by 2^(L+D) gives `sign-tail`:
--   2^L · ∣Σ_j 2^(g_j) R_j(x)∣ ≤ J · ‖T‖₁^n · 2^D.
-- Proof: the triangle inequality (`abs-sum-le`), ∣R_j(x)∣ ≤ ‖T^⊠n‖₁ (`sign-entry`), ‖T^⊠n‖₁ = ‖T‖₁^n
-- (`abs-sum-power`), and 2^L · 2^(g_j) = 2^(L+g_j) ≤ 2^D. The first three steps are independent of the
-- tensor and are stated as `weighted-tail` for any integers bounded by N.
-- Source: T. Eto, The Integers We Thought We Knew, v1, proof of Theorem 4.3(a), the estimate for the terms
-- with h_j > (c + b)n via (E3), https://hexagonmath.org/pdf/2612.04265v1#page=17 .
module Arithmetic.SignTail where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣) renaming (_*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (map)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
  using (Tensor; Maps; act; sum)
import Tensor.Legwise
open Tensor.Legwise.Ops (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing) using (power)
open import Arithmetic.HeightCalculus using (Bound; bound-*)
open import Arithmetic.SignEntry using (abs-sum; abs-sum-le; sumℕ; sumℕ-mono; UnitMaps; sign-entry)
open import Arithmetic.SignNormPower using (abs-sum-power)

-- c · Σ_j f_j ≤ J · B when every c · f_j ≤ B.
scale-sum-le : ∀ J c (f : Fin J → ℕ) {B} → (∀ j → c * f j ≤ B) → c * sumℕ {J} f ≤ J * B
scale-sum-le ℕ.zero    c f le = NP.≤-reflexive (NP.*-zeroʳ c)
scale-sum-le (ℕ.suc J) c f le =
  NP.≤-trans (NP.≤-reflexive (NP.*-distribˡ-+ c (f zero) (sumℕ {J} (λ j → f (suc j)))))
             (NP.+-mono-≤ (le zero) (scale-sum-le J c (λ j → f (suc j)) (λ j → le (suc j))))

-- 2^L · (2^g · N) ≤ 2^D · N when L + g ≤ D.
shift-le : ∀ L g D N → L + g ≤ D → 2 ^ L * (2 ^ g * N) ≤ 2 ^ D * N
shift-le L g D N le =
  NP.≤-trans (NP.≤-reflexive (trans (sym (NP.*-assoc (2 ^ L) (2 ^ g) N))
                                    (cong (_* N) (sym (NP.^-distribˡ-+-* 2 L g)))))
             (NP.*-monoˡ-≤ N (NP.^-monoʳ-≤ 2 le))

-- Integer form of the tail estimate for any integers r_j with ∣r_j∣ ≤ N.
weighted-tail : ∀ J L D (g : Fin J → ℕ) (r : Fin J → ℤ) N →
  (∀ j → L + g j ≤ D) → (∀ j → Bound N (r j)) →
  2 ^ L * ∣ sum {J} (λ j → + (2 ^ g j) *ᶻ r j) ∣ ≤ J * (2 ^ D * N)
weighted-tail J L D g r N hg hr =
  NP.≤-trans (NP.*-monoʳ-≤ (2 ^ L)
               (NP.≤-trans (abs-sum-le J (λ j → + (2 ^ g j) *ᶻ r j))
                           (sumℕ-mono J (λ j → bound-* (+ (2 ^ g j)) (r j) NP.≤-refl (hr j)))))
             (scale-sum-le J (2 ^ L) (λ j → 2 ^ g j * N) (λ j → shift-le L (g j) D N (hg j)))

-- Discarded terms of heights h_j = D − g_j ≥ L, cleared of denominators:
-- 2^L · ∣Σ_j 2^(g_j) (B_j T^⊠n)(x)∣ ≤ J · ‖T‖₁^n · 2^D.
sign-tail : ∀ {es ds} (T : Tensor ds) n J L D (g : Fin J → ℕ) (Bs : Fin J → Maps es (map (_^ n) ds)) →
  (∀ j → UnitMaps (Bs j)) → (∀ j → L + g j ≤ D) → ∀ x →
  2 ^ L * ∣ sum {J} (λ j → + (2 ^ g j) *ᶻ act (Bs j) (power T n) x) ∣ ≤ J * abs-sum T ^ n * 2 ^ D
sign-tail T n J L D g Bs hB hg x =
  NP.≤-trans (weighted-tail J L D g (λ j → act (Bs j) (power T n) x) (abs-sum T ^ n) hg
               (λ j → NP.≤-trans (sign-entry (Bs j) (hB j) (power T n) x)
                                 (NP.≤-reflexive (abs-sum-power T n))))
             (NP.≤-reflexive (trans (cong (J *_) (NP.*-comm (2 ^ D) (abs-sum T ^ n)))
                                    (sym (NP.*-assoc J (abs-sum T ^ n) (2 ^ D)))))

{-# OPTIONS --safe --without-K #-}
-- Integer congruences behind the ghost map W₂(𝔽_p) → ℤ/p².
--
-- (1) `lift-p`:  N ∣ a − b  ⇒  N² ∣ a^N − b^N  for N = n+1 (`Arithmetic.GhostLift.lift-pow` with j = 0).
-- (2) `comb⊕`, `comb⊗`: if S ≡ xP·yP-type ghost values modulo N², and the second coordinate t agrees with the
--     carry/cross term modulo N, then S + N·t is congruent modulo N² to the ghost value of the sum/product.
--     These are the ghost components w₁(x) = x₀^p + p·x₁ of the Witt addition and multiplication laws of
--     length 2 (Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5).
-- No primality and no field structure are used.
module Arithmetic.WittLength2FpGhost where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n; ∣-refl; ∣m⇒∣m*n; *-monoʳ-∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.WittCarry using (_^_)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.GhostLift using (zpow; pw-suc; lift-pow)

zpow≡^ : ∀ a n → zpow a n ≡ a ^ n
zpow≡^ a zero = refl
zpow≡^ a (suc n) = cong (a *_) (zpow≡^ a n)

pw1 : ∀ n → pw (suc n) 1 ≡ + suc n
pw1 n = cong +_ (NP.^-identityʳ (suc n))

pw2 : ∀ n → pw (suc n) 2 ≡ + suc n * + suc n
pw2 n = trans (pw-suc (suc n) 1) (cong (+ suc n *_) (pw1 n))

lift-p : ∀ n a b → (+ suc n) ∣ (a - b) → (+ suc n * + suc n) ∣ (a ^ suc n - b ^ suc n)
lift-p n a b d =
  subst (_∣ (a ^ suc n - b ^ suc n)) (pw2 n)
    (subst (pw (suc n) 2 ∣_) (cong₂′ (zpow≡^ a (suc n)) (zpow≡^ b (suc n)))
      (lift-pow n 0 a b (subst (_∣ (a - b)) (sym (pw1 n)) d)))
  where
  cong₂′ : ∀ {u u′ v v′} → u ≡ u′ → v ≡ v′ → (u - v) ≡ (u′ - v′)
  cong₂′ refl refl = refl

comb⊕ : ∀ N S xP yP Q c t u v →
  N * c ≡ (xP + yP) - Q → (N * N) ∣ (S - Q) → N ∣ (t - (u + v + c)) →
  (N * N) ∣ ((S + N * t) - ((xP + N * u) + (yP + N * v)))
comb⊕ N S xP yP Q c t u v h1 h2 h3 = subst ((N * N) ∣_) (sym eq) dv
  where
  zero-term : (Q + N * c) - (xP + yP) ≡ + 0
  zero-term = trans (cong (λ w → (Q + w) - (xP + yP)) h1) (aux Q xP yP)
    where
    aux : ∀ q a b → (q + ((a + b) - q)) - (a + b) ≡ + 0
    aux = solve-∀
  split : ∀ S′ N′ t′ u′ v′ c′ Q′ xP′ yP′ → ((S′ + N′ * t′) - ((xP′ + N′ * u′) + (yP′ + N′ * v′)))
    ≡ (((S′ - Q′) + N′ * (t′ - (u′ + v′ + c′))) + ((Q′ + N′ * c′) - (xP′ + yP′)))
  split = solve-∀
  dv : (N * N) ∣ ((S - Q) + N * (t - (u + v + c)))
  dv = ∣m∣n⇒∣m+n h2 (*-monoʳ-∣ N h3)
  eq : ((S + N * t) - ((xP + N * u) + (yP + N * v))) ≡ ((S - Q) + N * (t - (u + v + c)))
  eq = trans (split S N t u v c Q xP yP)
       (trans (cong (λ w → ((S - Q) + N * (t - (u + v + c))) + w) zero-term) (ZP.+-identityʳ _))

comb⊗ : ∀ N S xP yP t u v →
  (N * N) ∣ (S - xP * yP) → N ∣ (t - (xP * v + yP * u)) →
  (N * N) ∣ ((S + N * t) - ((xP + N * u) * (yP + N * v)))
comb⊗ N S xP yP t u v h2 h3 = subst ((N * N) ∣_) (sym eq) dv
  where
  split : ∀ S′ N′ t′ u′ v′ xP′ yP′ → ((S′ + N′ * t′) - ((xP′ + N′ * u′) * (yP′ + N′ * v′)))
    ≡ (((S′ - xP′ * yP′) + N′ * (t′ - (xP′ * v′ + yP′ * u′))) - (N′ * N′) * (u′ * v′))
  split = solve-∀
  dv : (N * N) ∣ (((S - xP * yP) + N * (t - (xP * v + yP * u))) - (N * N) * (u * v))
  dv = ∣m∣n⇒∣m-n (∣m∣n⇒∣m+n h2 (*-monoʳ-∣ N h3)) (∣m⇒∣m*n (u * v) (∣-refl))
  eq : ((S + N * t) - ((xP + N * u) * (yP + N * v))) ≡ (((S - xP * yP) + N * (t - (xP * v + yP * u))) - (N * N) * (u * v))
  eq = split S N t u v xP yP

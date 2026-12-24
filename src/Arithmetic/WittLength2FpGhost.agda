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
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n; ∣-refl; ∣-trans; ∣m⇒∣m*n; *-monoʳ-∣; *-cancelˡ-∣)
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

-- Injectivity of Φ.  For N = n+1 and M = N·N:
-- M ∣ (X + N·u) − (Y + N·v) and N ∣ X − Y give N ∣ u − v after cancelling N.
inj-b : ∀ n X Y u v → (+ suc n * + suc n) ∣ ((X + + suc n * u) - (Y + + suc n * v)) →
        (+ suc n * + suc n) ∣ (X - Y) → + suc n ∣ (u - v)
inj-b n X Y u v h1 h2 =
  *-cancelˡ-∣ (+ suc n) (subst (λ w → (+ suc n * + suc n) ∣ w) (eq X Y u v) (∣m∣n⇒∣m-n h1 h2))
  where
  eq : ∀ X Y u v → ((X + + suc n * u) - (Y + + suc n * v)) - (X - Y) ≡ + suc n * (u - v)
  eq X Y u v = eqN (+ suc n) X Y u v
    where
    eqN : ∀ N X Y u v → ((X + N * u) - (Y + N * v)) - (X - Y) ≡ N * (u - v)
    eqN = solve-∀

-- N ∣ X − Y from M ∣ (X + N·u) − (Y + N·v).
inj-a : ∀ n X Y u v → (+ suc n * + suc n) ∣ ((X + + suc n * u) - (Y + + suc n * v)) → + suc n ∣ (X - Y)
inj-a n X Y u v h = subst (λ w → + suc n ∣ w) (eq X Y u v) (∣m∣n⇒∣m-n h1 h2)
  where
  eq : ∀ X Y u v → ((X + + suc n * u) - (Y + + suc n * v)) - + suc n * (u - v) ≡ X - Y
  eq X Y u v = eqN (+ suc n) X Y u v
    where
    eqN : ∀ N X Y u v → ((X + N * u) - (Y + N * v)) - N * (u - v) ≡ X - Y
    eqN = solve-∀
  h1 : + suc n ∣ ((X + + suc n * u) - (Y + + suc n * v))
  h1 = ∣-trans (divides (+ suc n) refl) h
  h2 : + suc n ∣ (+ suc n * (u - v))
  h2 = divides (u - v) (ZP.*-comm (+ suc n) (u - v))

-- x ≡ y mod N from x^P ≡ x, y^P ≡ y and x^P ≡ y^P (modulo N).
cancel-pow : ∀ N x y X Y → N ∣ (X - x) → N ∣ (Y - y) → N ∣ (X - Y) → N ∣ (x - y)
cancel-pow N x y X Y h1 h2 h3 =
  subst (N ∣_) (eq x y X Y) (∣m∣n⇒∣m+n (∣m∣n⇒∣m-n h3 h1) h2)
  where
  eq : ∀ x y X Y → ((X - Y) - (X - x)) + (Y - y) ≡ x - y
  eq = solve-∀

-- Surjectivity: n − X = w·N and N ∣ y − w give M ∣ (X + N·y) − n.
sur-lem : ∀ N m X w y → N ∣ (m - X) → (m - X ≡ w * N) → N ∣ (y - w) → (N * N) ∣ ((X + N * y) - m)
sur-lem N m X w y _ e d = subst (λ t → (N * N) ∣ t) (sym eq) (*-monoʳ-∣ N d)
  where
  e′ : m ≡ X + w * N
  e′ = trans (solve-∀′ m X) (cong (λ t → X + t) e)
    where solve-∀′ : ∀ m X → m ≡ X + (m - X)
          solve-∀′ = solve-∀
  eq : (X + N * y) - m ≡ N * (y - w)
  eq = trans (cong (λ t → (X + N * y) - t) e′) (aux X N y w)
    where aux : ∀ X N y w → (X + N * y) - (X + w * N) ≡ N * (y - w)
          aux = solve-∀

-- N ∣ m − x and N ∣ x^P − x give N ∣ m − x^P.
sub3 : ∀ N m x X → N ∣ (X - x) → N ∣ (x - m) → N ∣ (m - X)
sub3 N m x X h1 h2 = subst (N ∣_) (eq m x X) (∣m∣n⇒∣m+n (∣m⇒∣m*n (ℤ.- ℤ.+ 1) h1) (∣m⇒∣m*n (ℤ.- ℤ.+ 1) h2))
  where eq : ∀ m x X → (X - x) * (ℤ.- ℤ.+ 1) + (x - m) * (ℤ.- ℤ.+ 1) ≡ m - X
        eq = solve-∀

-- Units: M ∣ X − e and N ∣ u give M ∣ (X + N·u) − e.
unit-lem : ∀ N X u e → (N * N) ∣ (X - e) → N ∣ (u - + 0) → (N * N) ∣ ((X + N * u) - e)
unit-lem N X u e h1 h2 = subst (λ t → (N * N) ∣ t) (eq X N u e) (∣m∣n⇒∣m+n h1 (*-monoʳ-∣ N h2))
  where eq : ∀ X N u e → (X - e) + N * (u - + 0) ≡ (X + N * u) - e
        eq = solve-∀

one-pow : ∀ n → (+ 1) ^ n ≡ + 1
one-pow zero = refl
one-pow (suc n) = trans (cong (+ 1 *_) (one-pow n)) refl

zero-pow : ∀ n → (+ 0) ^ suc n ≡ + 0
zero-pow n = ZP.*-zeroˡ ((+ 0) ^ n)

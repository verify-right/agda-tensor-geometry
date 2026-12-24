{-# OPTIONS --safe --without-K #-}
-- Properties of the integer Witt carry `Arithmetic.WittCarryPrime.carry` (p = n+1 prime) needed to
-- reduce it modulo p:
--   `carry-congˡ`, `carry-congʳ`: p ∣ a' − a  ⇒  p ∣ carry a' y − carry a y  (and in the second argument);
--   `carry-hom`: carry (a·x) (a·y) = a^p · carry x y.
-- Congruence follows from `Arithmetic.GhostLift.lift-pow` (p ∣ a − b ⇒ p² ∣ a^p − b^p), applied to
-- p·carry a y = a^p + y^p − (a+y)^p and cancellation of p.
-- Hazewinkel, "Witt vectors. Part 1", arXiv:0804.3888, §5 (carry polynomials of W₂ and their reduction).
module Arithmetic.WittCarryPrimeMod where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ)
import Data.Integer.Properties as ZP
import Data.Nat.Properties as NP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Relation.Binary.PropositionalEquality as P using (_≡_; cong; cong₂; trans; sym; subst)
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:-_; _:*_; :-_)
open import Arithmetic.WittCarry using (_^_)
open import Arithmetic.GhostLift using (zpow; lift-pow; pw-suc)
open import Arithmetic.DiagonalNecessity using (pw)
import Arithmetic.WittCarryPrime as WCP

module _ (n : ℕ) (prime : Prime (suc n)) where
  carry : ℤ → ℤ → ℤ
  carry = WCP.carry n prime

  carry-eq : ∀ x y → + suc n * carry x y ≡ (x ^ suc n + y ^ suc n) - (x + y) ^ suc n
  carry-eq = WCP.carry-eq n prime

  symmetric : ∀ x y → carry x y ≡ carry y x
  symmetric = WCP.symmetric n prime

  private
    p = suc n
    N = + p

    cancel : ∀ {a b} → N * a ≡ N * b → a ≡ b
    cancel = ZP.*-cancelˡ-≡ N _ _

    zpow≡^ : ∀ a k → zpow a k ≡ a ^ k
    zpow≡^ a ℕ.zero = P.refl
    zpow≡^ a (suc k) = cong (a *_) (zpow≡^ a k)

    pw1 : pw p 1 ≡ N
    pw1 = cong +_ (NP.^-identityʳ p)

    pw2 : pw p 2 ≡ N * N
    pw2 = trans (pw-suc p 1) (cong (N *_) pw1)

    -- p ∣ a − b ⇒ p² ∣ a^p − b^p.
    lift : ∀ a b → N ∣ (a - b) → (N * N) ∣ (a ^ p - b ^ p)
    lift a b (divides q eq) = fin (lift-pow n 0 a b (divides q (trans eq (cong (q *_) (sym pw1)))))
      where
      fin : pw p 2 ∣ (zpow a p - zpow b p) → (N * N) ∣ (a ^ p - b ^ p)
      fin (divides s eq′) = divides s (trans (sym (cong₂ _-_ (zpow≡^ a p) (zpow≡^ b p))) (trans eq′ (cong (s *_) pw2)))

    sub-lemma : ∀ N c₁ c₂ x₁ x₂ → N * c₁ ≡ x₁ → N * c₂ ≡ x₂ → N * (c₁ - c₂) ≡ x₁ - x₂
    sub-lemma N c₁ c₂ x₁ x₂ e₁ e₂ = trans
      (S.solve 3 (λ n a b → n :* (a :- b) := (n :* a) :- (n :* b)) P.refl N c₁ c₂)
      (cong₂ _-_ e₁ e₂)

  carry-congˡ-aux : ∀ a′ a y s₁ s₂ → (a′ ^ p - a ^ p) ≡ s₁ * (N * N) → ((a′ + y) ^ p - (a + y) ^ p) ≡ s₂ * (N * N)
                  → N ∣ (carry a′ y - carry a y)
  carry-congˡ-aux a′ a y s₁ s₂ e₁ e₂ = divides (s₁ - s₂) (cancel (trans (sub-lemma N _ _ _ _ (carry-eq a′ y) (carry-eq a y))
      (trans (S.solve 6 (λ A B C D Y U → ((A :+ Y) :- C) :- ((B :+ Y) :- D) := (A :- B) :- (C :- D)) P.refl
                (a′ ^ p) (a ^ p) ((a′ + y) ^ p) ((a + y) ^ p) (y ^ p) 0ℤ)
        (trans (cong₂ _-_ e₁ e₂)
          (S.solve 3 (λ q r m → (q :* (m :* m)) :- (r :* (m :* m)) := m :* ((q :- r) :* m)) P.refl s₁ s₂ N)))))

  carry-congˡ : ∀ a′ a y → N ∣ (a′ - a) → N ∣ (carry a′ y - carry a y)
  carry-congˡ a′ a y h = go (lift a′ a h) (lift (a′ + y) (a + y) (subst (N ∣_) (sym d) h))
    where
    d : ((a′ + y) - (a + y)) ≡ (a′ - a)
    d = S.solve 3 (λ x z w → (x :+ w) :- (z :+ w) := x :- z) P.refl a′ a y
    go : (N * N) ∣ (a′ ^ p - a ^ p) → (N * N) ∣ ((a′ + y) ^ p - (a + y) ^ p) → N ∣ (carry a′ y - carry a y)
    go (divides s₁ e₁) (divides s₂ e₂) = carry-congˡ-aux a′ a y s₁ s₂ e₁ e₂

  carry-congʳ : ∀ x b′ b → N ∣ (b′ - b) → N ∣ (carry x b′ - carry x b)
  carry-congʳ x b′ b h = subst₂′ (carry-congˡ b′ b x h)
    where
    subst₂′ = subst (N ∣_) (cong₂ _-_ (symmetric b′ x) (symmetric b x))

  ^-* : ∀ a x k → (a * x) ^ k ≡ a ^ k * x ^ k
  ^-* a x ℕ.zero = P.refl
  ^-* a x (suc k) = trans (cong ((a * x) *_) (^-* a x k))
    (S.solve 4 (λ a x s t → (a :* x) :* (s :* t) := (a :* s) :* (x :* t)) P.refl a x (a ^ k) (x ^ k))

  carry-hom : ∀ a x y → carry (a * x) (a * y) ≡ a ^ p * carry x y
  carry-hom a x y = cancel (trans (carry-eq (a * x) (a * y)) (sym (trans
    (S.solve 3 (λ m c k → m :* (c :* k) := c :* (m :* k)) P.refl N (a ^ p) (carry x y))
    (trans (cong (a ^ p *_) (carry-eq x y))
      (trans (S.solve 4 (λ A X Y Z → A :* ((X :+ Y) :- Z) := ((A :* X) :+ (A :* Y)) :- (A :* Z)) P.refl (a ^ p) (x ^ p) (y ^ p) ((x + y) ^ p))
        (cong₂ _-_ (cong₂ _+_ (sym (^-* a x p)) (sym (^-* a y p)))
          (trans (sym (^-* a (x + y) p)) (cong (_^ p) (ZP.*-distribˡ-+ a x y)))))))))

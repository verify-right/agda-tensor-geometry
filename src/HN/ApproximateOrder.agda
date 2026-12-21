{-# OPTIONS --safe --without-K #-}

-- Integer scores also cover rational data after clearing a common denominator.
-- Approximate optimality is needed only against the meet and the join.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.ApproximateOrder {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; -_; +≤+; nonNegative)
  renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation; rel; rel-meet; rel-zero⇒≤)

private
  exchange : ∀ a b m n t x y →
    ((a + x * (m + t)) + (b + y * n)) + (y - x) * t ≡
    (a + b) + (x * m + y * (n + t))
  exchange = solve-∀

  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap = solve-∀

  undo : ∀ x y → - x + (x + y) ≡ y
  undo = solve-∀

  cancel : ∀ x {u v} → x + u ≤ᶻ x + v → u ≤ᶻ v
  cancel x {u} {v} h = E.subst₂ _≤ᶻ_ (undo x u) (undo x v) (Z.+-monoʳ-≤ (- x) h)

  small : ∀ g e (t : ℕ) → 0ℤ ≤ᶻ g → g * + t ≤ᶻ e → e <ᶻ g → t ≡ 0
  small g e zero _ _ _ = E.refl
  small g e (suc n) pos bound lt = ⊥-elim (Z.<⇒≱ lt
    (Z.≤-trans (Z.≤-reflexive (E.sym (Z.*-identityʳ g)))
      (Z.≤-trans (Z.*-monoˡ-≤-nonNeg g {{nonNegative pos}} (+≤+ (s≤s z≤n))) bound)))

module Scores (V : Valuation) (D : A → ℤ)
  (super : ∀ X Y → D X + D Y ≤ᶻ D (X ∧ Y) + D (X ∨ Y)) where
  open Valuation V

  F : ℤ → A → ℤ
  F x X = D X + x * + val X

  bound : ∀ x y X Y e f →
    F x (X ∧ Y) ≤ᶻ F x X + e → F y (X ∨ Y) ≤ᶻ F y Y + f →
    (y - x) * + rel V X Y ≤ᶻ e + f
  bound x y X Y e f h k = cancel (F x X + F y Y) (begin
    (F x X + F y Y) + (y - x) * t
      ≡⟨ E.cong (λ r → ((D X + x * r) + F y Y) + (y - x) * t) splitX ⟩
    ((D X + x * (m + t)) + F y Y) + (y - x) * t
      ≡⟨ exchange (D X) (D Y) m n t x y ⟩
    (D X + D Y) + (x * m + y * (n + t))
      ≤⟨ Z.+-mono-≤ (super X Y) Z.≤-refl ⟩
    (D M + D J) + (x * m + y * (n + t))
      ≡⟨ E.cong (λ r → (D M + D J) + (x * m + y * r)) (E.sym splitJ) ⟩
    (D M + D J) + (x * m + y * + val J)
      ≡⟨ swap (D M) (D J) (x * m) (y * + val J) ⟩
    F x M + F y J
      ≤⟨ Z.+-mono-≤ h k ⟩
    (F x X + e) + (F y Y + f)
      ≡⟨ swap (F x X) e (F y Y) f ⟩
    (F x X + F y Y) + (e + f) ∎)
    where
    open Z.≤-Reasoning
    M = X ∧ Y
    J = X ∨ Y
    m = + val M
    n = + val Y
    t = + rel V X Y

    splitX : + val X ≡ m + t
    splitX = E.trans (E.cong +_ (E.sym (N.m+[n∸m]≡n (val-mono (x∧y≤x X Y)))))
      (E.trans (Z.pos-+ (val M) _) (E.cong (λ r → m + + r) (E.sym (rel-meet V X Y))))

    splitJ : + val J ≡ n + t
    splitJ = E.trans (E.cong +_ (E.sym (N.m+[n∸m]≡n (val-mono (y≤x∨y X Y)))))
      (Z.pos-+ (val Y) (rel V X Y))

  inclusion : Strict V → ∀ x y X Y e f → x ≤ᶻ y → e + f <ᶻ y - x →
    F x (X ∧ Y) ≤ᶻ F x X + e → F y (X ∨ Y) ≤ᶻ F y Y + f → X ≤ Y
  inclusion strict x y X Y e f xy lt h k = rel-zero⇒≤ V strict
    (small (y - x) (e + f) (rel V X Y) (Z.i≤j⇒0≤j-i xy) (bound x y X Y e f h k) lt)

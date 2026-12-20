{-# OPTIONS --safe --without-K #-}
-- The Chinese remainder step (`Arithmetic.CRTPriceBound`) over ℤ, with the support size as price.
--
-- The support size |supp T| = #{j : T j ≠ 0} is subadditive, vanishes at 0 and does not increase
-- under any integer scalar, so it satisfies the hypotheses of the step. Moduli 4 = 2² and 9 = 3²,
-- multipliers e = (9, 28), target X = (9, 4, 1) and approximants
--     Y₂ = (1, 0, 1) ≡ X (mod 4),   Y₃ = (0, 4, 1) ≡ X (mod 9),
-- each of support size 2. The step gives Z = 9 Y₂ + 28 Y₃ = (9, 112, 37) ≡ X (mod 36) with
-- |supp Z| ≤ 2 + 2; the actual value is 3.
module Arithmetic.CRTPriceBoundExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; -_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as Z
open import Data.Vec.Functional using (Vector; toList)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst; sym)
open import Arithmetic.CRTPriceBound using (module Combination; module ChineseRemainderStep)

open Combination Z.+-*-commutativeRing using (Multipliers; _∣_; _,_)
open ChineseRemainderStep Z.+-*-commutativeRing (Fin 3) N.≤-preorder ℕ._+_ 0 N.+-mono-≤
  using (Tensor; _•_; _≡_[mod_]; crt; Subadditive; chinese-remainder-step)

-- Support size.
nz : ℤ → ℕ
nz (+ zero) = 0
nz (+ suc _) = 1
nz -[1+ _ ] = 1

nz≤1 : ∀ a → nz a ≤ 1
nz≤1 (+ zero) = z≤n
nz≤1 (+ suc _) = s≤s z≤n
nz≤1 -[1+ _ ] = s≤s z≤n

nz-+ : ∀ a b → nz (a +ᶻ b) ≤ nz a ℕ.+ nz b
nz-+ (+ zero) b = subst (λ t → nz t ≤ nz b) (sym (Z.+-identityˡ b)) N.≤-refl
nz-+ (+ suc n) b = N.≤-trans (nz≤1 _) (N.m≤m+n 1 (nz b))
nz-+ -[1+ n ] b = N.≤-trans (nz≤1 _) (N.m≤m+n 1 (nz b))

nz-* : ∀ k a → nz (k *ᶻ a) ≤ nz a
nz-* k (+ zero) = subst (λ t → nz t ≤ 0) (sym (Z.*-zeroʳ k)) z≤n
nz-* k (+ suc n) = nz≤1 _
nz-* k -[1+ n ] = nz≤1 _

support : Tensor → ℕ
support T = nz (T zero) ℕ.+ (nz (T (suc zero)) ℕ.+ (nz (T (suc (suc zero))) ℕ.+ 0))

support-subadditive : Subadditive support
support-subadditive = record
  { zero-law = z≤n
  ; sum-law = λ X Y → N.≤-trans
      (N.+-mono-≤ (nz-+ (X zero) (Y zero)) (N.+-mono-≤ (nz-+ (X (suc zero)) (Y (suc zero)))
        (N.+-mono-≤ (nz-+ (X (suc (suc zero))) (Y (suc (suc zero)))) z≤n)))
      (N.≤-reflexive (shuffle (nz (X zero)) (nz (Y zero)) (nz (X (suc zero))) (nz (Y (suc zero)))
        (nz (X (suc (suc zero)))) (nz (Y (suc (suc zero))))))
  }
  where
  open import Data.Nat.Tactic.RingSolver using (solve-∀)
  shuffle : ∀ a b c d e f → (a ℕ.+ b) ℕ.+ ((c ℕ.+ d) ℕ.+ ((e ℕ.+ f) ℕ.+ 0)) ≡
                            (a ℕ.+ (c ℕ.+ (e ℕ.+ 0))) ℕ.+ (b ℕ.+ (d ℕ.+ (f ℕ.+ 0)))
  shuffle = solve-∀

support-scalar : ∀ k T → support (k • T) ≤ support T
support-scalar k T = N.+-mono-≤ (nz-* k (T zero)) (N.+-mono-≤ (nz-* k (T (suc zero)))
                       (N.+-mono-≤ (nz-* k (T (suc (suc zero)))) z≤n))

-- The data.
tensor : ℤ → ℤ → ℤ → Tensor
tensor a b c zero = a
tensor a b c (suc zero) = b
tensor a b c (suc (suc zero)) = c

moduli : Vector ℤ 2
moduli zero = + 4
moduli (suc zero) = + 9

X : Tensor
X = tensor (+ 9) (+ 4) (+ 1)

Y : Vector Tensor 2
Y zero = tensor (+ 1) (+ 0) (+ 1)
Y (suc zero) = tensor (+ 0) (+ 4) (+ 1)

M : Multipliers moduli
M = record { e = e ; unit = unit ; vanish = vanish }
  where
  e : Vector ℤ 2
  e zero = + 9
  e (suc zero) = + 28
  unit : ∀ p → moduli p ∣ (e p +ᶻ - (+ 1))
  unit zero = + 2 , refl
  unit (suc zero) = + 3 , refl
  vanish : ∀ p q → p ≢ q → moduli p ∣ e q
  vanish zero zero ne = ⊥-elim (ne refl)
  vanish zero (suc zero) _ = + 7 , refl
  vanish (suc zero) zero _ = + 1 , refl
  vanish (suc zero) (suc zero) ne = ⊥-elim (ne refl)

congruent : ∀ p → Y p ≡ X [mod moduli p ]
congruent zero zero = - (+ 2) , refl
congruent zero (suc zero) = - (+ 1) , refl
congruent zero (suc (suc zero)) = + 0 , refl
congruent (suc zero) zero = - (+ 1) , refl
congruent (suc zero) (suc zero) = + 0 , refl
congruent (suc zero) (suc (suc zero)) = + 0 , refl

Z : Tensor
Z = crt (Multipliers.e M) Y

-- Computation: Z = (9, 112, 37), of support size 3.
_ : toList Z ≡ + 9 ∷ + 112 ∷ + 37 ∷ []
_ = refl

_ : support Z ≡ 3
_ = refl

-- The step: Z ≡ X modulo 4 · 9 = 36, and support Z ≤ 2 · 2.
step = chinese-remainder-step M Y X congruent support support-subadditive
         (λ p → support-scalar (Multipliers.e M p) (Y p)) {B = 2} (λ { zero → N.≤-refl ; (suc zero) → N.≤-refl })

-- The quotient of Z − X = (0, 108, 36) by 36, read off the proof.
quotient : ∀ {m x} → m ∣ x → ℤ
quotient (q , _) = q

_ : toList (λ j → quotient (proj₁ step j)) ≡ + 0 ∷ + 3 ∷ + 1 ∷ []
_ = refl

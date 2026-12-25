{-# OPTIONS --safe --without-K #-}
-- Natural-number forms of the integer statements of Arithmetic.TiltWindow at j ≥ 256,
-- h = 256 j⁴.  Each lemma is generic in its constants.
module Arithmetic.TiltWindowNat where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s)
  renaming (_+_ to _+ₙ_; _*_ to _*ₙ_; _^_ to _^ₙ_; _≤_ to _≤ₙ_)
open import Data.Nat.Properties as ℕ using (≤-trans; ≤-reflexive; ≤ᵇ⇒≤; *-monoˡ-≤; *-monoʳ-≤; +-monoʳ-≤; *-distribʳ-+; +-comm)
import Data.Nat.Tactic.RingSolver as NR
open import Data.Integer.Base using (ℤ; _+_; _*_; _-_; _≤_; +_; +≤+; 0ℤ; -[1+_])
import Data.Integer.Properties as ℤ
import Data.Integer.Tactic.RingSolver as ZR
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Arithmetic.GeometricSizing using (pw)
open import Arithmetic.TiltModes using (ZZ)
open import Arithmetic.TiltNumer using (ZZ-numer)
open import Arithmetic.FermionAsymptoticUpper using (oddWeights)
open import Arithmetic.EnergyCounting using (numer)

pw-pos : ∀ r e → pw (+ r) e ≡ + (r ^ₙ e)
pw-pos r zero    = refl
pw-pos r (suc e) = trans (cong (+ r *_) (pw-pos r e)) (ℤ.pos-distrib-* r (r ^ₙ e))

cast3 : ∀ a b c → + (a *ₙ b *ₙ c) ≡ + a * + b * + c
cast3 a b c = sym (trans (cong (_* + c) (ℤ.pos-distrib-* a b)) (ℤ.pos-distrib-* (a *ₙ b) c))

cast4 : ∀ a b c d → + (a *ₙ (b *ₙ c) *ₙ d) ≡ + a * (+ b * + c) * + d
cast4 a b c d = sym (trans (cong (_* + d) (trans (cong (+ a *_) (ℤ.pos-distrib-* b c)) (ℤ.pos-distrib-* a (b *ₙ c))))
  (ℤ.pos-distrib-* (a *ₙ (b *ₙ c)) d))

-- The window inequality for the tilt p / h, in ℕ.
win-ℕ : ∀ N L d p h →
  + 3 * ZZ (+ p) (+ h) N * pw (+ h) L ≤ + 4 * (pw (+ p) L * pw (+ h) (N *ₙ N)) * + d →
  3 *ₙ numer p h (oddWeights 0 N) *ₙ h ^ₙ L ≤ₙ 4 *ₙ (p ^ₙ L *ₙ h ^ₙ (N *ₙ N)) *ₙ d
win-ℕ N L d p h w = ℤ.drop‿+≤+ (subst₂ _≤_ (sym lhs) (sym rhs) w)
  where
  Z = numer p h (oddWeights 0 N)
  lhs : + (3 *ₙ Z *ₙ h ^ₙ L) ≡ + 3 * ZZ (+ p) (+ h) N * pw (+ h) L
  lhs = trans (cast3 3 Z (h ^ₙ L)) (cong₂ (λ u v → + 3 * u * v) (sym (ZZ-numer p h N)) (sym (pw-pos h L)))
  rhs : + (4 *ₙ (p ^ₙ L *ₙ h ^ₙ (N *ₙ N)) *ₙ d) ≡ + 4 * (pw (+ p) L * pw (+ h) (N *ₙ N)) * + d
  rhs = trans (cast4 4 (p ^ₙ L) (h ^ₙ (N *ₙ N)) d)
          (cong₂ (λ u v → + 4 * (u * v) * + d) (sym (pw-pos p L)) (sym (pw-pos h (N *ₙ N))))

-- h − p ≤ c in ℤ gives h ≤ p + c in ℕ.
gap-ℕ : ∀ p h c → + h - + p ≤ + c → h ≤ₙ p +ₙ c
gap-ℕ p h c d = ≤-trans (ℤ.drop‿+≤+ step) (≤-reflexive (+-comm c p))
  where
  e : ∀ a b → (a - b) + b ≡ a
  e = ZR.solve-∀
  step : + h ≤ + (c +ₙ p)
  step = subst₂ _≤_ (e (+ h) (+ p)) (sym (ℤ.pos-+ c p)) (ℤ.+-monoˡ-≤ (+ p) d)

-- The hypothesis of Lemma 14 for L + 53312 j³ = 256 j⁴ and j ≥ 256.
poly-gen : ∀ a c e j → 256 ≤ₙ j → a +ₙ e ≤ₙ c →
  a *ₙ (j *ₙ j *ₙ j) +ₙ e *ₙ 256 *ₙ (j *ₙ j) ≤ₙ c *ₙ (j *ₙ j *ₙ j)
poly-gen a c e j hj ae = ≤-trans (+-monoʳ-≤ (a *ₙ x) (≤-trans (≤-reflexive (e1 e (j *ₙ j)))
    (≤-trans (*-monoʳ-≤ e (*-monoˡ-≤ (j *ₙ j) hj)) (≤-reflexive (e2 e j)))))
  (≤-trans (≤-reflexive (sym (*-distribʳ-+ x a e))) (*-monoˡ-≤ x ae))
  where
  x = j *ₙ j *ₙ j
  e1 : ∀ e b → e *ₙ 256 *ₙ b ≡ e *ₙ (256 *ₙ b)
  e1 = NR.solve-∀
  e2 : ∀ e j → e *ₙ (j *ₙ (j *ₙ j)) ≡ e *ₙ (j *ₙ j *ₙ j)
  e2 = NR.solve-∀

poly : ∀ j → 256 ≤ₙ j → 51200 *ₙ (j *ₙ j *ₙ j) +ₙ 524288 *ₙ (j *ₙ j) ≤ₙ 53312 *ₙ (j *ₙ j *ₙ j)
poly j hj = poly-gen 51200 53312 2048 j hj (≤ᵇ⇒≤ 53248 53312 tt)

private
  cast2 : ∀ j → + (j *ₙ j) ≡ + j * + j
  cast2 j = sym (ℤ.pos-distrib-* j j)

  cast22 : ∀ j → + (j *ₙ j *ₙ (j *ₙ j)) ≡ + j * + j * (+ j * + j)
  cast22 j = sym (trans (cong₂ _*_ (ℤ.pos-distrib-* j j) (ℤ.pos-distrib-* j j)) (ℤ.pos-distrib-* (j *ₙ j) (j *ₙ j)))

  lin : ∀ a x → + (a *ₙ x) ≡ + a * + x
  lin a x = sym (ℤ.pos-distrib-* a x)

  -- The coefficients are variables: the solver computes with literals in unary.
  ring : ∀ (l J a c : ℤ) →
    (l + a * (J * J * J)) + (a * (J * J * J) + c * (J * J))
      ≡ l + ((a + a) * (J * J * J) + c * (J * J))
  ring = ZR.solve-∀

-- Hypothesis of Lemma 14 (Arithmetic.TiltWindow.Window.window), in the form it has at J = + j.
hyp : ∀ j L → 256 ≤ₙ j → L +ₙ 53312 *ₙ (j *ₙ j *ₙ j) ≡ 256 *ₙ (j *ₙ j *ₙ (j *ₙ j)) →
  (+ L + + 25600 * (+ j * + j * + j)) + (+ 25600 * (+ j * + j * + j) + + 524288 * (+ j * + j))
    ≤ + 256 * (+ j * + j * (+ j * + j))
hyp j L hj eL =
  subst₂ _≤_ (sym (ring (+ L) (+ j) (+ 25600) (+ 524288))) rhs-eq (ℤ.+-monoʳ-≤ (+ L) step1)
  where
  xeq : + (51200 *ₙ (j *ₙ j *ₙ j) +ₙ 524288 *ₙ (j *ₙ j))
        ≡ + 51200 * (+ j * + j * + j) + + 524288 * (+ j * + j)
  xeq = trans (ℤ.pos-+ (51200 *ₙ (j *ₙ j *ₙ j)) (524288 *ₙ (j *ₙ j))) (cong₂ _+_ (trans (lin 51200 (j *ₙ j *ₙ j)) (cong (+ 51200 *_) (cast3 j j j)))
                                       (trans (lin 524288 (j *ₙ j)) (cong (+ 524288 *_) (cast2 j))))
  yeq : + (53312 *ₙ (j *ₙ j *ₙ j)) ≡ + 53312 * (+ j * + j * + j)
  yeq = trans (lin 53312 (j *ₙ j *ₙ j)) (cong (+ 53312 *_) (cast3 j j j))
  beq : + (256 *ₙ (j *ₙ j *ₙ (j *ₙ j))) ≡ + 256 * (+ j * + j * (+ j * + j))
  beq = trans (lin 256 (j *ₙ j *ₙ (j *ₙ j))) (cong (+ 256 *_) (cast22 j))
  step1 : + 51200 * (+ j * + j * + j) + + 524288 * (+ j * + j) ≤ + 53312 * (+ j * + j * + j)
  step1 = subst₂ _≤_ xeq yeq (+≤+ (poly j hj))
  rhs-eq : + L + + 53312 * (+ j * + j * + j) ≡ + 256 * (+ j * + j * (+ j * + j))
  rhs-eq = trans (cong (λ z → + L + z) (sym yeq)) (trans (sym (ℤ.pos-+ L (53312 *ₙ (j *ₙ j *ₙ j)))) (trans (cong +_ eL) beq))

-- The same for t, Q and B given by equations: comparing two forms of 524288 Q unfolds the literal.
hyp-at : ∀ j L t Q B → t ≡ + 25600 * (+ j * + j * + j) → Q ≡ + j * + j → B ≡ + 256 * (+ j * + j * (+ j * + j)) →
  256 ≤ₙ j → L +ₙ 53312 *ₙ (j *ₙ j *ₙ j) ≡ 256 *ₙ (j *ₙ j *ₙ (j *ₙ j)) →
  (+ L + t) + (t + + 524288 * Q) ≤ B
hyp-at j L _ _ _ refl refl refl = hyp j L

-- C = 64 j² of the window, as a natural number.
C-nat : ∀ j → + 64 * (+ j * + j) ≡ + (64 *ₙ (j *ₙ j))
C-nat j = sym (trans (lin 64 (j *ₙ j)) (cong (+ 64 *_) (cast2 j)))

-- 53312 j³ ≤ 256 j⁴ for j ≥ 256, from the constants' relation  a ≤ e j.
cube-le : ∀ a e j → a ≤ₙ e *ₙ j → a *ₙ (j *ₙ j *ₙ j) ≤ₙ e *ₙ (j *ₙ j *ₙ (j *ₙ j))
cube-le a e j h = ≤-trans (*-monoˡ-≤ (j *ₙ j *ₙ j) h) (≤-reflexive (eq e j))
  where
  eq : ∀ e j → e *ₙ j *ₙ (j *ₙ j *ₙ j) ≡ e *ₙ (j *ₙ j *ₙ (j *ₙ j))
  eq = NR.solve-∀

-- Lemma 14's conclusion, for B = h and C = c, as a statement about natural numbers.
tilt-ℕ : ∀ N L d h c (B C : ℤ) → B ≡ + h → C ≡ + c →
  (∃ λ x → (0ℤ ≤ x) × (x ≤ B) × (B - x ≤ C) ×
     (+ 3 * ZZ x B N * pw B L ≤ + 4 * (pw x L * pw B (N *ₙ N)) * + d)) →
  ∃ λ p → (p ≤ₙ h) × (h ≤ₙ p +ₙ c) ×
     (3 *ₙ numer p h (oddWeights 0 N) *ₙ h ^ₙ L ≤ₙ 4 *ₙ (p ^ₙ L *ₙ h ^ₙ (N *ₙ N)) *ₙ d)
tilt-ℕ N L d h c B C refl refl (+ p , _ , xB , Bx , w) =
  p , ℤ.drop‿+≤+ xB , gap-ℕ p h c Bx , win-ℕ N L d p h w
tilt-ℕ N L d h c B C refl refl (-[1+ n ] , () , _)

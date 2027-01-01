{-# OPTIONS --safe --without-K #-}
-- The ultrametric inequality for the p-adic valuation on ℚ.
--
-- Statement (`vℚ-ultrametric`). For a prime p and x, y ∈ ℚ with x, y, x + y ≠ 0, every integer w with
-- w ≤ v_p(x) and w ≤ v_p(y) satisfies w ≤ v_p(x + y). Equivalently min(v_p x, v_p y) ≤ v_p(x + y).
-- The bounded form is the one used for sums of many terms.
-- Proof. Write a = ↥x, b = ↧x, c = ↥y, d = ↧y. By `Data.Rational.Properties.↥-+` and `↧-+` there is an
-- integer g with ↥(x+y)·g = ad + cb and ↧(x+y)·g = bd. The integer ultrametric law
-- (`NumberTheory.IntegerValuation.valuation-ultrametric`) and multiplicativity give
-- min(v a + v d, v c + v b) ≤ v(ad + cb) = v ↥(x+y) + v g, while v ↧(x+y) + v g = v b + v d.
-- From w + v b ≤ v a and w + v d ≤ v c we get w + v b + v d ≤ min(…), and cancelling v g gives
-- w ≤ v ↥(x+y) − v ↧(x+y) = v_p(x+y).
-- Source: N. Koblitz, p-adic Numbers, p-adic Analysis, and Zeta-Functions, GTM 58, Ch. I §1.
open import Data.Nat.Base using (ℕ)
module Arithmetic.RationalValuationUltrametric (q : ℕ) where

open import Data.Nat.Primality using (Prime)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; 0ℤ; NonZero)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base using (ℚ; 0ℚ; ↥_; ↧_; ↧ₙ_)
open import Data.Rational.Base as ℚ using (_+_)
import Data.Rational.Properties as ℚP
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import NumberTheory.Valuation q using (p)
open import NumberTheory.IntegerValuation q using (valuation; valuation-mul; valuation-ultrametric)
open import Arithmetic.RationalValuation q using (vℚ; val-cong; prod-≢0; num≢0; nz-num; den≢0; nz-den)

private
  -- ↥(x+y)·g = ↥x·↧y + ↥y·↧x and ↧(x+y)·g = ↧x·↧y.
  cross+ : ∀ x y → Σ-syntax ℤ (λ g → (↥ (x + y) ℤ.* g ≡ ↥ x ℤ.* ↧ y ℤ.+ ↥ y ℤ.* ↧ x)
                                   × (↧ (x + y) ℤ.* g ≡ ↧ x ℤ.* ↧ y))
  cross+ x y = _ , ℚP.↥-+ x y , ℚP.↧-+ x y

  right-≢0 : ∀ {u g : ℤ} → u ℤ.* g ≢ 0ℤ → g ≢ 0ℤ
  right-≢0 {u} h refl = h (ℤP.*-zeroʳ u)

  -- Integer bookkeeping: w + (C + E) ≤ S, N + G = S, D + G = C + E give w ≤ N − D.
  finish : ∀ w C E S N D G → w ℤ.+ (C ℤ.+ E) ℤ.≤ S → N ℤ.+ G ≡ S → D ℤ.+ G ≡ C ℤ.+ E → w ℤ.≤ N ℤ.- D
  finish w C E S N D G le eN eD = subst₂′ (r1 w D G) (r2 N D G)
      (ℤP.+-monoˡ-≤ (ℤ.- (D ℤ.+ G))
        (subst (λ z → w ℤ.+ z ℤ.≤ N ℤ.+ G) (sym eD) (subst (w ℤ.+ (C ℤ.+ E) ℤ.≤_) (sym eN) le)))
    where
    r1 : ∀ w D G → (w ℤ.+ (D ℤ.+ G)) ℤ.- (D ℤ.+ G) ≡ w
    r1 = solve-∀
    r2 : ∀ N D G → (N ℤ.+ G) ℤ.- (D ℤ.+ G) ≡ N ℤ.- D
    r2 = solve-∀
    subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a ℤ.≤ b → c ℤ.≤ d
    subst₂′ refl refl le = le

  -- w ≤ A − C gives w + (C + E) ≤ A + E.
  shift : ∀ w A C E → w ℤ.≤ A ℤ.- C → w ℤ.+ (C ℤ.+ E) ℤ.≤ A ℤ.+ E
  shift w A C E le = subst (w ℤ.+ (C ℤ.+ E) ℤ.≤_) (r A C E) (ℤP.+-monoˡ-≤ (C ℤ.+ E) le)
    where
    r : ∀ A C E → (A ℤ.- C) ℤ.+ (C ℤ.+ E) ≡ A ℤ.+ E
    r = solve-∀

  pos-+ : ∀ m n → + (m ℕ.+ n) ≡ + m ℤ.+ + n
  pos-+ m n = refl

vℚ-ultrametric : Prime p → ∀ x y (x≢0 : x ≢ 0ℚ) (y≢0 : y ≢ 0ℚ) (s≢0 : x + y ≢ 0ℚ) → ∀ w →
  w ℤ.≤ vℚ x x≢0 → w ℤ.≤ vℚ y y≢0 → w ℤ.≤ vℚ (x + y) s≢0
vℚ-ultrametric pp x y x≢0 y≢0 s≢0 w wx wy with cross+ x y
... | g , eN , eD = finish w (+ vb) (+ vd) (+ vA) (+ vN) (+ vD) (+ vg) lower
      (cong +_ NA) (cong +_ DG)
  where
  a = ↥ x
  c = ↥ y
  b = ↧ x
  d = ↧ y
  instance
    nza : NonZero a
    nza = nz-num x x≢0
    nzc : NonZero c
    nzc = nz-num y y≢0
    nzb : NonZero b
    nzb = nz-den x
    nzd : NonZero d
    nzd = nz-den y
  N = ↥ (x + y)
  D = ↧ (x + y)
  A = a ℤ.* d ℤ.+ c ℤ.* b
  N≢0 : N ≢ 0ℤ
  N≢0 = num≢0 (x + y) s≢0
  D≢0 : D ≢ 0ℤ
  D≢0 = den≢0 (x + y)
  g≢0 : g ≢ 0ℤ
  g≢0 = right-≢0 {N} (λ h → prod-≢0 N≢0 (λ z → prod-≢0 {b} {d} (den≢0 x) (den≢0 y)
          (trans (sym eD) (trans (cong (D ℤ.*_) z) (ℤP.*-zeroʳ D)))) h)
  A≢0 : A ≢ 0ℤ
  A≢0 h = prod-≢0 N≢0 g≢0 (trans eN h)
  instance
    nzN : NonZero N
    nzN = ℤ.≢-nonZero N≢0
    nzD : NonZero D
    nzD = ℤ.≢-nonZero D≢0
    nzg : NonZero g
    nzg = ℤ.≢-nonZero g≢0
    nzA : NonZero A
    nzA = ℤ.≢-nonZero A≢0
    nzad : NonZero (a ℤ.* d)
    nzad = ℤP.i*j≢0 a d
    nzcb : NonZero (c ℤ.* b)
    nzcb = ℤP.i*j≢0 c b
    nzNg : NonZero (N ℤ.* g)
    nzNg = ℤP.i*j≢0 N g
    nzDg : NonZero (D ℤ.* g)
    nzDg = ℤP.i*j≢0 D g
    nzbd : NonZero (b ℤ.* d)
    nzbd = ℤP.i*j≢0 b d
  va = valuation a
  vb = valuation b
  vc = valuation c
  vd = valuation d
  vA = valuation A
  vN = valuation N
  vD = valuation D
  vg = valuation g
  -- v N + v g = v A and v D + v g = v b + v d.
  NA : vN ℕ.+ vg ≡ vA
  NA = trans (sym (valuation-mul pp N g)) (val-cong eN)
  DG : vD ℕ.+ vg ≡ vb ℕ.+ vd
  DG = trans (sym (valuation-mul pp D g)) (trans (val-cong eD) (valuation-mul pp b d))
  -- min(v a + v d, v c + v b) ≤ v A.
  ultra : valuation (a ℤ.* d) ℕ.⊓ valuation (c ℤ.* b) ℕ.≤ vA
  ultra = valuation-ultrametric (a ℤ.* d) (c ℤ.* b)
  ead : valuation (a ℤ.* d) ≡ va ℕ.+ vd
  ead = valuation-mul pp a d
  ecb : valuation (c ℤ.* b) ≡ vc ℕ.+ vb
  ecb = valuation-mul pp c b
  wx′ : w ℤ.≤ + va ℤ.- + vb
  wx′ = wx
  wy′ : w ℤ.≤ + vc ℤ.- + vd
  wy′ = wy
  lower : w ℤ.+ (+ vb ℤ.+ + vd) ℤ.≤ + vA
  lower with ℕP.≤-total (valuation (a ℤ.* d)) (valuation (c ℤ.* b))
  ... | inj₁ le = ℤP.≤-trans (shift w (+ va) (+ vb) (+ vd) wx′)
        (ℤ.+≤+ (subst (ℕ._≤ vA) (trans (ℕP.m≤n⇒m⊓n≡m le) ead) ultra))
  ... | inj₂ le = ℤP.≤-trans (subst (λ z → w ℤ.+ z ℤ.≤ + vc ℤ.+ + vb) (ℤP.+-comm (+ vd) (+ vb))
                               (shift w (+ vc) (+ vd) (+ vb) wy′))
        (ℤ.+≤+ (subst (ℕ._≤ vA) (trans (ℕP.m≥n⇒m⊓n≡n le) ecb) ultra))

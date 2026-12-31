{-# OPTIONS --safe --without-K #-}
-- The p-adic valuation on ℚ \ {0}, for the prime p = q + 2.
--
-- For x ∈ ℚ \ {0} with reduced form x = ↥x / ↧x,
--     v_p(x) = v_p(↥x) − v_p(↧x) ∈ ℤ,
-- where v_p on ℤ \ {0} is `NumberTheory.IntegerValuation.valuation`.
-- Results.
--   * `vℚ`: the valuation. The denominator is positive, so only the numerator needs `≢ 0`.
--   * `vℚ-cong`: equal rationals have equal valuations (the proof argument is irrelevant).
--   * `vℚ-one`: v_p(1) = 0.
--   * `xy≢0`: a product of nonzero rationals is nonzero.
--   * `vℚ-*`: v_p(xy) = v_p(x) + v_p(y) for x, y ≠ 0, given a prime p.
-- Proof of `vℚ-*`: by `Data.Rational.Properties.↥-*` and `↧-*` there is an integer g with
-- ↥(xy)·g = ↥x·↥y and ↧(xy)·g = ↧x·↧y. The integer law `valuation-mul` applied to both products
-- gives v(↥(xy)) + v(g) = v(↥x) + v(↥y) and v(↧(xy)) + v(g) = v(↧x) + v(↧y). Subtracting, the term
-- v(g) cancels. g is nonzero because ↥x·↥y ≠ 0.
-- Provenance: the integer valuation is `NumberTheory.IntegerValuation` (this repository; the p-adic
-- valuation as in N. Koblitz, p-adic Numbers, p-adic Analysis, and Zeta-Functions, GTM 58, Ch. I §1).
-- The cross-multiplication identities are `Data.Rational.Properties.↥-*` and `↧-*` (standard library 2.4).
-- Scope: ℚ only, for one prime p = q + 2.
open import Data.Nat.Base using (ℕ)
module Arithmetic.RationalValuation (q : ℕ) where

open import Data.Nat.Primality using (Prime)
open import NumberTheory.Valuation q using (p)
open import NumberTheory.IntegerValuation q using (valuation; valuation-mul)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; NonZero)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP
import Data.Nat.Base as ℕ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ↥_; ↧_; ↧ₙ_)
open import Data.Rational.Base as ℚ using (_*_)
import Data.Rational.Properties as ℚP
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import Data.Nat.Base as ℕ

------------------------------------------------------------------------
-- Integer helpers

-- Cong for the integer valuation (the nonzero proofs are irrelevant).
val-cong : ∀ {m n} (eq : m ≡ n) .{{nzm : NonZero m}} .{{nzn : NonZero n}} →
  valuation m ≡ valuation n
val-cong refl = refl

prod-≢0 : ∀ {a b : ℤ.ℤ} → a ≢ 0ℤ → b ≢ 0ℤ → a ℤ.* b ≢ 0ℤ
prod-≢0 {a} {b} a≢0 b≢0 ab≡0 with ℤP.i*j≡0⇒i≡0∨j≡0 a ab≡0
... | inj₁ a≡0 = a≢0 a≡0
... | inj₂ b≡0 = b≢0 b≡0

left-≢0 : ∀ {u g : ℤ.ℤ} → u ℤ.* g ≢ 0ℤ → u ≢ 0ℤ
left-≢0 {u} {g} ug≢0 u≡0 = ug≢0 (trans (cong (λ z → z ℤ.* g) u≡0) (ℤP.*-zeroˡ g))

right-≢0 : ∀ {u g : ℤ.ℤ} → u ℤ.* g ≢ 0ℤ → g ≢ 0ℤ
right-≢0 {u} {g} ug≢0 g≡0 = ug≢0 (trans (cong (λ z → u ℤ.* z) g≡0) (ℤP.*-zeroʳ u))

-- (N + g) − (D + g) = N − D, and (A + B) − (C + E) = (A − C) + (B − E).
ring-cancel : ∀ N D g → N ℤ.- D ≡ (N ℤ.+ g) ℤ.- (D ℤ.+ g)
ring-cancel = solve-∀

ring-split : ∀ A B C E → (A ℤ.+ B) ℤ.- (C ℤ.+ E) ≡ (A ℤ.- C) ℤ.+ (B ℤ.- E)
ring-split = solve-∀

pos-add : ∀ {m n a b : ℕ} → m ℕ.+ n ≡ a ℕ.+ b → (+ m) ℤ.+ (+ n) ≡ (+ a) ℤ.+ (+ b)
pos-add {m} {n} {a} {b} e = trans (sym (ℤP.pos-+ m n)) (trans (cong +_ e) (ℤP.pos-+ a b))

-- Subtracting two equal-shift sums: N + g = A + B and D + g = C + E give N − D = (A − C) + (B − E).
core-ℤ : ∀ {N D g A B C E : ℤ.ℤ} → N ℤ.+ g ≡ A ℤ.+ B → D ℤ.+ g ≡ C ℤ.+ E →
  N ℤ.- D ≡ (A ℤ.- C) ℤ.+ (B ℤ.- E)
core-ℤ {N} {D} {g} {A} {B} {C} {E} f1 f2 =
  trans (ring-cancel N D g) (trans (cong₂ ℤ._-_ f1 f2) (ring-split A B C E))

------------------------------------------------------------------------
-- The valuation on ℚ

num≢0 : ∀ x → x ≢ 0ℚ → ↥ x ≢ 0ℤ
num≢0 x x≢0 h = x≢0 (ℚP.↥p≡0⇒p≡0 x h)

nz-num : ∀ x → x ≢ 0ℚ → NonZero (↥ x)
nz-num x x≢0 = ℤ.≢-nonZero (num≢0 x x≢0)

den≢0 : ∀ x → + ↧ₙ x ≢ 0ℤ
den≢0 x ()

nz-den : ∀ x → NonZero (+ ↧ₙ x)
nz-den x = ℤ.≢-nonZero (den≢0 x)

-- v_p(x) = v_p(↥x) − v_p(↧x) for x ≠ 0. The proof of x ≠ 0 is irrelevant, so equal
-- rationals give equal values by `vℚ-cong` without any proof transport.
vℚ : (x : ℚ) → .(x ≢ 0ℚ) → ℤ.ℤ
vℚ x x≢0 = + valuation (↥ x) {{nz-num x x≢0}} ℤ.- + valuation (+ ↧ₙ x) {{nz-den x}}

------------------------------------------------------------------------
-- Congruence: the proof argument is irrelevant.
vℚ-cong : ∀ {x y} → x ≡ y → .(px : x ≢ 0ℚ) → .(py : y ≢ 0ℚ) → vℚ x px ≡ vℚ y py
vℚ-cong refl _ _ = refl

-- v_p(1) = 0.
vℚ-one : ∀ .(nz : 1ℚ ≢ 0ℚ) → vℚ 1ℚ nz ≡ 0ℤ
vℚ-one _ = ℤP.+-inverseʳ (+ valuation (+ 1))

------------------------------------------------------------------------
-- Multiplicativity

-- Cross-multiplication witness: ↥(xy)·g = ↥x·↥y and ↧(xy)·g = ↧x·↧y.
cross : ∀ x y → Σ-syntax ℤ.ℤ (λ g → (↥ (x * y) ℤ.* g ≡ ↥ x ℤ.* ↥ y) × (↧ (x * y) ℤ.* g ≡ ↧ x ℤ.* ↧ y))
cross x y = _ , ℚP.↥-* x y , ℚP.↧-* x y

xy≢0 : ∀ x y → x ≢ 0ℚ → y ≢ 0ℚ → x * y ≢ 0ℚ
xy≢0 x y x≢0 y≢0 xy≡0 with cross x y
... | g , eN , _ = prod-≢0 (num≢0 x x≢0) (num≢0 y y≢0)
  (trans (sym eN) (trans (cong (ℤ._* g) (ℚP.p≡0⇒↥p≡0 (x * y) xy≡0)) (ℤP.*-zeroˡ g)))

-- The multiplicativity argument, for a given cross-multiplication witness g.
vℚ-core : ∀ {x y} → Prime p → (x≢0 : x ≢ 0ℚ) → (y≢0 : y ≢ 0ℚ) (g : ℤ.ℤ) →
  ↥ (x * y) ℤ.* g ≡ ↥ x ℤ.* ↥ y → ↧ (x * y) ℤ.* g ≡ ↧ x ℤ.* ↧ y →
  vℚ (x * y) (xy≢0 _ _ x≢0 y≢0) ≡ vℚ x x≢0 ℤ.+ vℚ y y≢0
vℚ-core {x} {y} pp x≢0 y≢0 g eN eD = core-ℤ {N = + valuation (↥ (x * y)) {{nz-num (x * y) (xy≢0 x y x≢0 y≢0)}}} {D = + valuation (+ ↧ₙ (x * y)) {{nz-den (x * y)}}} {g = + valuation g {{ℤ.≢-nonZero g≢0}}} {A = + valuation (↥ x) {{nz-num x x≢0}}} {B = + valuation (↥ y) {{nz-num y y≢0}}} {C = + valuation (+ ↧ₙ x) {{nz-den x}}} {E = + valuation (+ ↧ₙ y) {{nz-den y}}} f1 f2
  where
    ab≢0 : ↥ x ℤ.* ↥ y ≢ 0ℤ
    ab≢0 = prod-≢0 {↥ x} {↥ y} (num≢0 x x≢0) (num≢0 y y≢0)

    ng≢0 : ↥ (x * y) ℤ.* g ≢ 0ℤ
    ng≢0 h = ab≢0 (trans (sym eN) h)

    N≢0 : ↥ (x * y) ≢ 0ℤ
    N≢0 = left-≢0 {↥ (x * y)} {g} ng≢0

    g≢0 : g ≢ 0ℤ
    g≢0 = right-≢0 {↥ (x * y)} {g} ng≢0

    dg≢0 : ↧ (x * y) ℤ.* g ≢ 0ℤ
    dg≢0 h = prod-≢0 (den≢0 x) (den≢0 y) (trans (sym eD) h)

    -- Numerator and denominator equations in ℕ.
    e1 : valuation (↥ (x * y)) {{ℤ.≢-nonZero N≢0}} ℕ.+ valuation g {{ℤ.≢-nonZero g≢0}}
         ≡ valuation (↥ x) {{nz-num x x≢0}} ℕ.+ valuation (↥ y) {{nz-num y y≢0}}
    e1 = trans (sym (valuation-mul pp (↥ (x * y)) g {{ℤ.≢-nonZero N≢0}} {{ℤ.≢-nonZero g≢0}}))
           (trans (val-cong eN {{ℤ.≢-nonZero ng≢0}} {{ℤ.≢-nonZero ab≢0}})
                  (valuation-mul pp (↥ x) (↥ y) {{nz-num x x≢0}} {{nz-num y y≢0}}))

    e2 : valuation (+ ↧ₙ (x * y)) {{nz-den (x * y)}} ℕ.+ valuation g {{ℤ.≢-nonZero g≢0}}
         ≡ valuation (+ ↧ₙ x) {{nz-den x}} ℕ.+ valuation (+ ↧ₙ y) {{nz-den y}}
    e2 = trans (sym (valuation-mul pp (+ ↧ₙ (x * y)) g {{nz-den (x * y)}} {{ℤ.≢-nonZero g≢0}}))
           (trans (val-cong eD {{ℤ.≢-nonZero dg≢0}} {{ℤ.≢-nonZero (prod-≢0 (den≢0 x) (den≢0 y))}})
                  (valuation-mul pp (+ ↧ₙ x) (+ ↧ₙ y) {{nz-den x}} {{nz-den y}}))

    -- The same identities in ℤ.
    f1 : (+ valuation (↥ (x * y)) {{ℤ.≢-nonZero N≢0}}) ℤ.+ (+ valuation g {{ℤ.≢-nonZero g≢0}})
         ≡ (+ valuation (↥ x) {{nz-num x x≢0}}) ℤ.+ (+ valuation (↥ y) {{nz-num y y≢0}})
    f1 = pos-add {valuation (↥ (x * y)) {{ℤ.≢-nonZero N≢0}}} {valuation g {{ℤ.≢-nonZero g≢0}}}
                 {valuation (↥ x) {{nz-num x x≢0}}} {valuation (↥ y) {{nz-num y y≢0}}} e1

    f2 : (+ valuation (+ ↧ₙ (x * y)) {{nz-den (x * y)}}) ℤ.+ (+ valuation g {{ℤ.≢-nonZero g≢0}})
         ≡ (+ valuation (+ ↧ₙ x) {{nz-den x}}) ℤ.+ (+ valuation (+ ↧ₙ y) {{nz-den y}})
    f2 = pos-add {valuation (+ ↧ₙ (x * y)) {{nz-den (x * y)}}} {valuation g {{ℤ.≢-nonZero g≢0}}}
                 {valuation (+ ↧ₙ x) {{nz-den x}}} {valuation (+ ↧ₙ y) {{nz-den y}}} e2

vℚ-* : ∀ {x y} → Prime p → (x≢0 : x ≢ 0ℚ) → (y≢0 : y ≢ 0ℚ) →
  vℚ (x * y) (xy≢0 x y x≢0 y≢0) ≡ vℚ x x≢0 ℤ.+ vℚ y y≢0
vℚ-* {x} {y} pp x≢0 y≢0 with cross x y
... | g , eN , eD = vℚ-core pp x≢0 y≢0 g eN eD

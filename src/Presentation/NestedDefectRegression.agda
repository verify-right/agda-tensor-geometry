{-# OPTIONS --safe --without-K #-}
-- Regression: a change of nested arithmetic defect changes the HN filtration (divisor lattice, L ≠ ⊥).
--
-- Lattice: exponent vectors (a, b) over two primes, val = a + b (length of the cyclic group of order pᵃqᵇ).
-- Nested pairs (L ⊆ L′), Δ_{L,L′}(x) = val(L′∧x) − val(L∧x) (`HN.NestedLength`):
--   defect ν = Δ_{(1,0),(1,1)}   (L = (1,0) ≠ ⊥, L′ = (1,1); L′/L has length 1),  ν(x) = min(1, x₁);
--   defect κ = Δ_{(0,0),(1,0)}   (L = ⊥),                                         κ(x) = min(1, x₀).
-- (`ν≡ind` proves ν(x) = min(1, x₁); κ(x) = min(1, x₀) is the case L = ⊥, `HN.NestedLength.Δ-bot`.)
-- The degrees  D = 3ν + κ  and  D′ = ν + 3κ  are written in this separable form (`Dw`), which is supermodular. Between 0 and (1,1):
--   D  has HN series 0 ⋖ (0,1) ⋖ (1,1), slopes 3, 1;
--   D′ has HN series 0 ⋖ (1,0) ⋖ (1,1), slopes 3, 1.
-- The breakpoints differ (`flags-differ`), so the filtration depends on the defect weights.
module Presentation.NestedDefectRegression where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊓_; _⊔_; z≤n; s≤s) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-total; m≤n⇒m⊔n≡n; m≤n⇒m⊓n≡m; m≥n⇒m⊔n≡m; m≥n⇒m⊓n≡n; +-comm; +-cancelˡ-≡; +-mono-≤; ≤-antisym; +-identityʳ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base using (ℤ; +_; _-_; _*_) renaming (_+_ to _+ᶻ_; _≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-reflexive; pos-+)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; _∷_; [])
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)
import Lattice.ExponentVectors as E
open E 2 using (Exp; exponent-valuation; L; total; total-mono)
import Lattice.ExponentVectors
module E2 = Lattice.ExponentVectors 2
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
open Valuation exponent-valuation
import HN.Series L as Ser
import HN.Covers L as Cov
import HN.NestedLength L as NL

vec : ℕ → ℕ → Exp
vec a b fz = a
vec a b (fs fz) = b

------------------------------------------------------------------------
-- val is strict on exponent vectors

strict : Strict exponent-valuation
strict {f} {g} h e i = go i
  where
  -- c + d = a + b, a ≤ c, b ≤ d ⇒ c ≤ a
  le : ∀ a b c d → b ≤ₙ d → a + b ≡ c + d → c ≤ₙ a
  le a b c d bd eq = Data.Nat.Properties.+-cancelʳ-≤ d c a (PE.subst (_≤ₙ a + d) eq (+-mono-≤ (Data.Nat.Properties.≤-refl {a}) bd))
  e′ : f fz + (f (fs fz) + 0) ≡ g fz + (g (fs fz) + 0)
  e′ = e
  go : ∀ i → f i ≡ g i
  go fz = ≤-antisym (h fz) (le (f fz) (f (fs fz) + 0) (g fz) (g (fs fz) + 0) (+-mono-≤ (h (fs fz)) (Data.Nat.Properties.≤-refl {0})) e′)
  go (fs fz) = ≤-antisym (h (fs fz)) (le (f (fs fz)) (f fz) (g (fs fz)) (g fz) (h fz) (PE.trans (Data.Nat.Properties.+-comm (f (fs fz)) (f fz)) (PE.trans (PE.trans (PE.cong (λ t → f fz + t) (PE.sym (+-identityʳ _))) (PE.trans e′ (PE.cong (λ t → g fz + t) (+-identityʳ _)))) (Data.Nat.Properties.+-comm (g fz) (g (fs fz))))))

------------------------------------------------------------------------
-- Separable degrees  Dw wν wκ x = wν·min(1, x₁) + wκ·min(1, x₀)

ind : ℕ → ℤ
ind n = + (1 ⊓ n)

ind-mod : ∀ a b → ind (a ⊔ b) +ᶻ ind (a ⊓ b) ≡ ind a +ᶻ ind b
ind-mod a b with ≤-total a b
... | inj₁ ab = PE.trans (PE.cong₂ (λ u v → ind u +ᶻ ind v) (m≤n⇒m⊔n≡n ab) (m≤n⇒m⊓n≡m ab)) (comm (ind b) (ind a))
  where comm : ∀ (x y : ℤ) → x +ᶻ y ≡ y +ᶻ x
        comm = solve-∀
... | inj₂ ba = PE.trans (PE.cong₂ (λ u v → ind u +ᶻ ind v) (m≥n⇒m⊔n≡m ba) (m≥n⇒m⊓n≡n ba)) PE.refl

Dw : ℤ → ℤ → Exp → ℤ
Dw wν wκ x = wν * ind (x (fs fz)) +ᶻ wκ * ind (x fz)

Dw-cong : ∀ wν wκ {x y} → x E2.≈ y → Dw wν wκ x ≡ Dw wν wκ y
Dw-cong wν wκ e = PE.cong₂ (λ u v → wν * ind u +ᶻ wκ * ind v) (e (fs fz)) (e fz)

Dw-super : ∀ wν wκ x y → Dw wν wκ x +ᶻ Dw wν wκ y ≤ᶻ Dw wν wκ (E2._∧ᵉ_ x y) +ᶻ Dw wν wκ (E2._∨ᵉ_ x y)
Dw-super wν wκ x y = ≤-reflexive (PE.trans (PE.sym (r′ wν wκ (ind (x (fs fz))) (ind (y (fs fz))) (ind (x fz)) (ind (y fz))))
  (PE.trans (PE.cong₂ (λ u v → wν * u +ᶻ wκ * v) (PE.sym m₁) (PE.sym m₀)) (PE.sym (r wν wκ A B A₀ B₀))))
  where
  comm : ∀ (u v : ℤ) → u +ᶻ v ≡ v +ᶻ u
  comm = solve-∀
  A B A₀ B₀ : ℤ
  A = ind (x (fs fz) ⊓ y (fs fz))
  B = ind (x (fs fz) ⊔ y (fs fz))
  A₀ = ind (x fz ⊓ y fz)
  B₀ = ind (x fz ⊔ y fz)
  m₁ : A +ᶻ B ≡ ind (x (fs fz)) +ᶻ ind (y (fs fz))
  m₁ = PE.trans (comm A B) (ind-mod (x (fs fz)) (y (fs fz)))
  m₀ : A₀ +ᶻ B₀ ≡ ind (x fz) +ᶻ ind (y fz)
  m₀ = PE.trans (comm A₀ B₀) (ind-mod (x fz) (y fz))
  r : ∀ w v A B A₀ B₀ → (w * A +ᶻ v * A₀) +ᶻ (w * B +ᶻ v * B₀) ≡ w * (A +ᶻ B) +ᶻ v * (A₀ +ᶻ B₀)
  r = solve-∀
  r′ : ∀ w v p q p₀ q₀ → w * (p +ᶻ q) +ᶻ v * (p₀ +ᶻ q₀) ≡ (w * p +ᶻ v * p₀) +ᶻ (w * q +ᶻ v * q₀)
  r′ = solve-∀

------------------------------------------------------------------------
-- The defects are nested-lattice lengths.

Bot e₀ e₁ Top : Exp
Bot = vec 0 0
e₀ = vec 1 0
e₁ = vec 0 1
Top = vec 1 1

Bot≤e₀ : Bot E2.⊑ e₀
Bot≤e₀ fz = z≤n
Bot≤e₀ (fs fz) = z≤n
Bot≤e₁ : Bot E2.⊑ e₁
Bot≤e₁ fz = z≤n
Bot≤e₁ (fs fz) = z≤n
e₀≤Top : e₀ E2.⊑ Top
e₀≤Top fz = s≤s z≤n
e₀≤Top (fs fz) = z≤n
e₁≤Top : e₁ E2.⊑ Top
e₁≤Top fz = z≤n
e₁≤Top (fs fz) = s≤s z≤n
Top≤Top : Top E2.⊑ Top
Top≤Top fz = s≤s z≤n
Top≤Top (fs fz) = s≤s z≤n

-- ν = Δ_{e₀, Top} (L = (1,0) ≠ ⊥, L′ = (1,1)): the length of ((L′∩x)/(L∩x)) is min(1, x₁).
module ν = NL.Nested exponent-valuation e₀ Top e₀≤Top

cast-lemma : ∀ p q → + (p + (q + 0)) - + (p + (0 + 0)) ≡ + q
cast-lemma p q = PE.trans (PE.cong₂ _-_ (pos-+ p (q + 0)) (pos-+ p (0 + 0))) (PE.trans (PE.cong (λ t → (+ p +ᶻ + t) - (+ p +ᶻ + 0)) (+-identityʳ q)) (r (+ p) (+ q)))
  where r : ∀ (u v : ℤ) → (u +ᶻ v) - (u +ᶻ + 0) ≡ v
        r = solve-∀

ν≡ind : ∀ x → ν.Δ x ≡ ind (x (fs fz))
ν≡ind x = cast-lemma (1 ⊓ x fz) (1 ⊓ x (fs fz))

------------------------------------------------------------------------
-- Two HN series with different breakpoints.

module Ser3 = Ser.Core exponent-valuation strict (Dw (+ 3) (+ 1)) (Dw-cong (+ 3) (+ 1)) (Dw-super (+ 3) (+ 1))
module Cov3 = Cov.Core exponent-valuation strict (Dw (+ 3) (+ 1)) (Dw-cong (+ 3) (+ 1)) (Dw-super (+ 3) (+ 1))
module Ser1 = Ser.Core exponent-valuation strict (Dw (+ 1) (+ 3)) (Dw-cong (+ 1) (+ 3)) (Dw-super (+ 1) (+ 3))
module Cov1 = Cov.Core exponent-valuation strict (Dw (+ 1) (+ 3)) (Dw-cong (+ 1) (+ 3)) (Dw-super (+ 1) (+ 3))

-- D = 3ν + κ: slopes 3 (through (0,1)) then 1
series₃ : Ser3.HN Bot Top
series₃ = Ser3.stepF {a = Bot} {m = e₁} {b = Top} (Cov3.cover-semistable {Bot} {e₁} Bot≤e₁ refl) e₁≤Top (Data.Integer.Base.+<+ (s≤s z≤n))
            (Ser3.stepF {a = e₁} {m = Top} {b = Top} (Cov3.cover-semistable {e₁} {Top} e₁≤Top refl) Top≤Top (Data.Integer.Base.+<+ (s≤s (s≤s z≤n)))
              (Ser3.nilF {a = Top} {b = Top} (λ _ → refl)))

-- D′ = ν + 3κ: slopes 3 (through (1,0)) then 1
series₁ : Ser1.HN Bot Top
series₁ = Ser1.stepF {a = Bot} {m = e₀} {b = Top} (Cov1.cover-semistable {Bot} {e₀} Bot≤e₀ refl) e₀≤Top (Data.Integer.Base.+<+ (s≤s z≤n))
            (Ser1.stepF {a = e₀} {m = Top} {b = Top} (Cov1.cover-semistable {e₀} {Top} e₀≤Top refl) Top≤Top (Data.Integer.Base.+<+ (s≤s (s≤s z≤n)))
              (Ser1.nilF {a = Top} {b = Top} (λ _ → refl)))

breakpoints₃ : Ser3.breakpoints series₃ ≡ e₁ ∷ Top ∷ []
breakpoints₃ = refl

breakpoints₁ : Ser1.breakpoints series₁ ≡ e₀ ∷ Top ∷ []
breakpoints₁ = refl

-- the filtrations differ: their first breakpoints disagree at the first prime
flags-differ : ¬ (e₁ ≡ e₀)
flags-differ eq with PE.cong (λ f → f fz) eq
... | ()

{-# OPTIONS --safe --without-K #-}
-- A rational interval can simultaneously be split at every member of
-- a finite list. Repeated and exterior requests create no extra cells.
module Arithmetic.CrossingMesh where

open import Arithmetic.EdgeCrossing using (sub-nonNeg)
open import Arithmetic.RationalSquareOrder using (mul⁺; add⁺)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; suc; s≤s; z≤n) renaming (_+_ to _+ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as N
open import Data.Rational.Base using (ℚ; 0ℚ; ½; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; sym)

data Mesh : ℚ → ℚ → Set where
  cell : ∀ {a b} → a ≤ b → Mesh a b
  join : ∀ {a b c} → Mesh a b → Mesh b c → Mesh a c

count : ∀ {a b} → Mesh a b → ℕ
count (cell _) = 1
count (join t u) = count t +ₙ count u

-- No open cell contains q.
Covers : ∀ {a b} → ℚ → Mesh a b → Set
Covers {a} {b} q (cell _) = (q ≤ a) ⊎ (b ≤ q)
Covers q (join t u) = Covers q t × Covers q u

ordered : ∀ {a b} → Mesh a b → a ≤ b
ordered (cell le) = le
ordered (join t u) = Q.≤-trans (ordered t) (ordered u)

left : ∀ {a b q} (t : Mesh a b) → q ≤ a → Covers q t
left (cell _) le = inj₁ le
left (join t u) le = left t le , left u (Q.≤-trans le (ordered t))

right : ∀ {a b q} (t : Mesh a b) → b ≤ q → Covers q t
right (cell _) le = inj₂ le
right (join t u) le = right t (Q.≤-trans (ordered u) le) , right u le

insert : ∀ {a b} → ℚ → Mesh a b → Mesh a b
insert {a} {b} q (cell h) with q Q.≤? a
... | yes _ = cell h
... | no aq with b Q.≤? q
...   | yes _ = cell h
...   | no qb = join (cell (Q.<⇒≤ (Q.≰⇒> aq))) (cell (Q.<⇒≤ (Q.≰⇒> qb)))
insert q (join {b = c} t u) with Q.≤-total q c
... | inj₁ _ = join (insert q t) u
... | inj₂ _ = join t (insert q u)

insert-here : ∀ {a b} q (t : Mesh a b) → Covers q (insert q t)
insert-here {a} {b} q (cell h) with q Q.≤? a
... | yes le = inj₁ le
... | no aq with b Q.≤? q
...   | yes le = inj₂ le
...   | no _ = inj₂ Q.≤-refl , inj₁ Q.≤-refl
insert-here q (join {b = c} t u) with Q.≤-total q c
... | inj₁ le = insert-here q t , left u le
... | inj₂ le = right t le , insert-here q u

insert-old : ∀ {a b p} q (t : Mesh a b) → Covers p t → Covers p (insert q t)
insert-old {a} {b} {p} q (cell h) cp with q Q.≤? a
... | yes _ = cp
... | no aq with b Q.≤? q
...   | yes _ = cp
...   | no qb with cp
...     | inj₁ le = inj₁ le , inj₁ (Q.≤-trans le (Q.<⇒≤ (Q.≰⇒> aq)))
...     | inj₂ le = inj₂ (Q.≤-trans (Q.<⇒≤ (Q.≰⇒> qb)) le) , inj₂ le
insert-old {p = p} q (join {b = c} t u) (l , r) with Q.≤-total q c
... | inj₁ _ = insert-old {p = p} q t l , r
... | inj₂ _ = l , insert-old {p = p} q u r

insert-size : ∀ {a b} q (t : Mesh a b) → count (insert q t) ≤ₙ suc (count t)
insert-size {a} {b} q (cell h) with q Q.≤? a
... | yes _ = s≤s z≤n
... | no aq with b Q.≤? q
...   | yes _ = s≤s z≤n
...   | no _ = N.≤-refl
insert-size q (join {b = c} t u) with Q.≤-total q c
... | inj₁ _ = N.+-mono-≤ (insert-size q t) N.≤-refl
... | inj₂ _ = N.≤-trans (N.+-mono-≤ (N.≤-refl {count t}) (insert-size q u))
                          (N.≤-reflexive (N.+-suc (count t) (count u)))

partition : ∀ {a b} → a ≤ b → List ℚ → Mesh a b
partition h [] = cell h
partition h (q ∷ qs) = insert q (partition h qs)

size : ∀ {a b} (h : a ≤ b) qs → count (partition h qs) ≤ₙ suc (length qs)
size h [] = N.≤-refl
size h (q ∷ qs) = N.≤-trans (insert-size q (partition h qs)) (s≤s (size h qs))

covers : ∀ {a b q} (h : a ≤ b) {qs} → q ∈ qs → Covers q (partition h qs)
covers h {x ∷ xs} (here refl) = insert-here x (partition h xs)
covers {q = q} h {x ∷ xs} (there m) = insert-old {p = q} x (partition h xs) (covers h m)

mid : ℚ → ℚ → ℚ
mid a b = ½ * (a + b)

private
  same : ∀ x → ½ * (x + x) ≡ x
  same x = trans (Q.*-distribˡ-+ ½ x x)
    (trans (sym (Q.*-distribʳ-+ x ½ ½)) (Q.*-identityˡ x))

midpoint : ∀ {a b} → a ≤ b → (a ≤ mid a b) × (mid a b ≤ b)
midpoint {a} {b} ab =
  Q.≤-trans (Q.≤-reflexive (sym (same a))) (Q.*-monoˡ-≤-nonNeg ½ (Q.+-monoʳ-≤ a ab)) ,
  Q.≤-trans (Q.*-monoˡ-≤-nonNeg ½ (Q.+-monoˡ-≤ b ab)) (Q.≤-reflexive (same b))

area : ∀ {a b} → Mesh a b → (ℚ → ℚ) → ℚ
area {a} {b} (cell _) f = (b - a) * f (mid a b)
area (join t u) f = area t f + area u f

area-mono : ∀ {a b} (t : Mesh a b) {f g} → (∀ x → f x ≤ g x) → area t f ≤ area t g
area-mono {a} {b} (cell h) le = Q.*-monoˡ-≤-nonNeg (b - a)
  {{Data.Rational.Base.nonNegative (sub-nonNeg h)}} (le (mid a b))
area-mono (join t u) le = Q.+-mono-≤ (area-mono t le) (area-mono u le)

area⁺ : ∀ {a b} (t : Mesh a b) {f} → (∀ x → 0ℚ ≤ f x) → 0ℚ ≤ area t f
area⁺ {a} {b} (cell h) nn = mul⁺ (sub-nonNeg h) (nn (mid a b))
area⁺ (join t u) nn = add⁺ (area⁺ t nn) (area⁺ u nn)

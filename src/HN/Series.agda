{-# OPTIONS --safe --without-K #-}
-- Harder–Narasimhan series: certificates and a recursive producer.
--
-- Setting of `HN.Slope`: a lattice with strict rank ρ = val and supermodular integer degree D.
-- An interval [a, c] with a ◁ c (a ≤ c, ρ a < ρ c) is *semistable* if its slope
-- μ(a,c) = (D c − D a)/(ρ c − ρ a) is maximal on [a, c]: G ≤ 0 (`Semistable`).
-- An HN series from a to b is a chain a = a₀ < a₁ < … < a_k ≈ b whose intervals are semistable
-- with strictly decreasing slopes (`HNFrom`; the previous slope is the index p/q, and
-- 1/0 stands for “+∞” at the first step). Slopes are compared by cross multiplication.
--
-- The recursive producer (`hn`) uses only a `Producer`: for each a ◁ b, a greatest maximal-slope
-- subobject c of [a, b] (c ◁ … ≤ b, G ≤ 0, and every candidate attaining the maximal slope lies below c).
-- The recursion is on the rank gap ρ b − ρ a, so it terminates; no enumeration is assumed.
-- Why the slopes decrease: if a later step d over c had slope ≥ μ(a,c) then G a (d) ≥ 0, hence
-- d attains the maximal slope, hence d ≤ c, contradicting c ◁ d (`next-ok`).
-- Source: TauCeti Order/HarderNarasimhan/Basic.lean, `IsHNSeries`,
-- `DegreeMaxAttained.exists_isHNSeries` (revision ad6103861cb942a2d428fa5809705027a3c65a73);
-- constructive: the extremum is supplied by `Producer`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Series {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (+<+; ℤ; +_; _+_; _-_; _*_; 0ℤ; 1ℤ; -_) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-antisym; ≤-reflexive; <-irrefl; <-≤-trans; ≤-<-trans; <-cmp; ≮⇒≥; m-n≡m⊖n; ⊖-≥; <⇒≤; i≤j⇒0≤j-i; _<?_; *-zeroʳ; *-identityˡ)
open import Data.Integer.Tactic.RingSolver
open import Data.Nat.Properties using () renaming (<⇒≱ to <ₙ⇒≱)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super

  -- a ◁ x : strictly above.
  _◁_ : A → A → Set (ℓ₂)
  a ◁ x = (a ≤ x) × (val a <ₙ val x)

  -- Slope of (a, c) as an integer pair.
  dg : A → A → ℤ
  dg a c = D c - D a

  rk : A → A → ℕ
  rk a c = val c ∸ val a

  Semistable : A → A → Set (c ⊔ ℓ₂)
  Semistable a b = (a ◁ b) × Max a b (dg a b) (rk a b)

  -- Producer interface: a greatest maximal-slope subobject of [a, b].
  record GMS (a b : A) : Set (c ⊔ ℓ₂) where
    field
      top      : A
      above    : a ◁ top
      below    : top ≤ b
      maximal  : Max a b (dg a top) (rk a top)
      greatest : ∀ c′ → Attain a b (dg a top) (rk a top) c′ → c′ ≤ top

  Producer : Set (c ⊔ ℓ₂)
  Producer = ∀ a b → a ◁ b → GMS a b

  -- Slopes of later steps are below the previous slope p/q.
  Ok : ℤ → ℕ → A → A → Set (c ⊔ ℓ₂)
  Ok p q a b = ∀ x → a ◁ x → x ≤ b → (D x - D a) * (+ q) <ᶻ p * (ρ x - ρ a)

  data HNFrom (p : ℤ) (q : ℕ) : A → A → Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    nilF  : ∀ {a b} → a ≈ b → HNFrom p q a b
    stepF : ∀ {a m b} → Semistable a m → m ≤ b → (D m - D a) * (+ q) <ᶻ p * (ρ m - ρ a) →
            HNFrom (dg a m) (rk a m) m b → HNFrom p q a b

  -- The breakpoints of a series, in order.
  breakpoints : ∀ {p q a b} → HNFrom p q a b → List A
  breakpoints (nilF _) = []
  breakpoints (stepF {m = m} _ _ _ rest) = m ∷ breakpoints rest

  -- A Harder–Narasimhan series from a to b: previous slope “1/0 = +∞”.
  HN : A → A → Set (c ⊔ ℓ₁ ⊔ ℓ₂)
  HN = HNFrom 1ℤ 0

  cast : ∀ {a x} → a ≤ x → + (rk a x) ≡ ρ x - ρ a
  cast {a} {x} h = PE.sym (PE.trans (m-n≡m⊖n (val x) (val a)) (⊖-≥ (val-mono h)))

  private
    ident : ∀ Dx Dc Da rx rc ra →
      (rc - ra) * (Dx - Da) - (Dc - Da) * (rx - ra) ≡ (Dx - Dc) * (rc - ra) - (Dc - Da) * (rx - rc)
    ident = solve-∀

  -- Recentring at the top of a step: G a (dg a t) (rk a t) x = (D x − D t)·rk − dg·(ρ x − ρ t).
  G-shift : ∀ {a t} → a ≤ t → ∀ x →
            G a (dg a t) (rk a t) x ≡ (D x - D t) * (+ rk a t) - dg a t * (ρ x - ρ t)
  G-shift {a} {t} a≤t x = PE.trans (PE.cong (λ w → w * (D x - D a) - dg a t * (ρ x - ρ a)) (cast a≤t))
              (PE.trans (ident (D x) (D t) (D a) (ρ x) (ρ t) (ρ a))
                        (PE.cong (λ w → (D x - D t) * w - dg a t * (ρ x - ρ t)) (PE.sym (cast a≤t))))

  -- After a greatest maximal-slope step, the remaining part is strictly below its slope.
  next-ok : ∀ {a b} (g : GMS a b) → Ok (dg a (GMS.top g)) (rk a (GMS.top g)) (GMS.top g) b
  next-ok {a} {b} g x (t≤x , t<x) x≤b with lhs <? rhs
    where
    t = GMS.top g
    lhs = (D x - D t) * (+ rk a t)
    rhs = dg a t * (ρ x - ρ t)
  ... | yes lt = lt
  ... | no ¬lt = contradiction (val-mono (GMS.greatest g x att)) (<ₙ⇒≱ t<x)
    where
    t = GMS.top g
    a≤t = proj₁ (GMS.above g)
    a≤x = trans a≤t t≤x
    lhs = (D x - D t) * (+ rk a t)
    rhs = dg a t * (ρ x - ρ t)
    Gform : G a (dg a t) (rk a t) x ≡ lhs - rhs
    Gform = G-shift a≤t x
    ≤0 = GMS.maximal g x a≤x x≤b
    ≥0 : 0ℤ ≤ᶻ G a (dg a t) (rk a t) x
    ≥0 = ≤-trans (i≤j⇒0≤j-i (≮⇒≥ ¬lt)) (≤-reflexive (PE.sym Gform))
    att : Attain a b (dg a t) (rk a t) x
    att = a≤x , x≤b , ≤-antisym ≤0 ≥0

  ------------------------------------------------------------------
  -- The recursive producer.

  open import Data.Nat.Properties as ℕP using (∸-monoʳ-<; m<n⇒0<n∸m; m∸n≡0⇒m≤n; n≤0⇒n≡0; ≤-pred)
  open import Data.Nat.Base using (zero; suc; s≤s)
  open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

  hn-from : Producer → ∀ n a b → a ≤ b → rk a b ≤ₙ n → ∀ p q → Ok p q a b → HNFrom p q a b
  hn-from P zero a b a≤b gap p q ok =
    nilF (strict a≤b (ℕP.≤-antisym (val-mono a≤b) (m∸n≡0⇒m≤n (n≤0⇒n≡0 gap))))
  hn-from P (suc n) a b a≤b gap p q ok with ℕP.<-cmp (val a) (val b)
  ... | tri≈ _ eq _ = nilF (strict a≤b eq)
  ... | tri> _ _ gt = contradiction (val-mono a≤b) (ℕP.<⇒≱ gt)
  ... | tri< lt _ _ =
    stepF (GMS.above g , λ x a≤x x≤m → GMS.maximal g x a≤x (trans x≤m (GMS.below g)))
          (GMS.below g) (ok (GMS.top g) (GMS.above g) (GMS.below g))
          (hn-from P n (GMS.top g) b (GMS.below g) gap′ _ _ (next-ok g))
    where
    g = P a b (a≤b , lt)
    gap′ : rk (GMS.top g) b ≤ₙ n
    gap′ = ≤-pred (ℕP.≤-trans (∸-monoʳ-< (proj₂ (GMS.above g)) (val-mono (GMS.below g))) gap)

  -- The top-level 1/0 bound holds trivially: every positive rank step has slope < +∞.
  top-ok : ∀ a b → Ok 1ℤ 0 a b
  top-ok a b x (a≤x , a<x) x≤b =
    PE.subst₂ _<ᶻ_ (PE.sym (*-zeroʳ (D x - D a))) (PE.sym (*-identityˡ (ρ x - ρ a)))
      (PE.subst (0ℤ <ᶻ_) (cast a≤x) (+<+ (m<n⇒0<n∸m a<x)))

  -- Existence of an HN series from a producer.
  hn : Producer → ∀ a b → a ≤ b → HN a b
  hn P a b a≤b = hn-from P (rk a b) a b a≤b ℕP.≤-refl 1ℤ 0 (top-ok a b)

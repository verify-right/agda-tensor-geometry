{-# OPTIONS --safe --without-K #-}
-- The explicit product for the squared norms of the monic seminormal vectors, and its change under exchanges.
--
-- For a standard tableau t of shape a × k, a box p = (c, r) (column, row) is above and to the right of q = (e, s) if e < c and
-- r < s.  Then D(p, q) = (c − e) + (s − r) ≥ 2 is the difference of their contents, and
--     R(t) = ∏ (1 − 1/D(p, q)²)   over all such pairs with t(p) < t(q).
--
-- Results.
--   * `R⁻¹-R`: no factor vanishes, so R(t) is invertible.
--   * `R-raising`: let x and x + 1 lie in boxes p and q of t, with p above and to the right of q, and let t′ be t with these
--     entries exchanged.  Then R(t) = (1 − 1/D(p, q)²) · R(t′): the order of every other pair of boxes is unchanged.
--   * `raise`: every standard tableau is the column-filled one (entries 0, 1, 2, … down the columns) or admits such an exchange.
--   * `R-column-filled`: R = 1 for the column-filled tableau.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, §6; setting: Chen–Yuan, arXiv:2611.28474v2
-- (theorem numbers not checked here).
module Arithmetic.SeminormalProduct where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_)
open import Data.Fin.Properties using (_≟_; _<?_; <-cmp; toℕ-↑ˡ; toℕ-↑ʳ; toℕ<n)
open import Data.Integer.Base as ZB using (ℤ; +_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _*_; _+_; _-_; 1/_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Algebra.RationalAMGM using (ν; ν-+; qprod)
open import Arithmetic.IntegerRational using (ι; injective)
open import Tensor.WordBasis using (Perm)
open import Tensor.WordActionCompose using (idₚ)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.AdjacentSwap using (swap; swap-mono; swap-invol; swap-x; swap-y)
open import Arithmetic.SpechtVector using (rect; box; rowword; lookup-rowword; box-surjective)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc; _≈π_; box-col-injective)
import Arithmetic.StandardTableauPaths as Paths

------------------------------------------------------------------------
-- Reciprocals of integers and the factor 1 − 1/D²

reciprocal : (z : ℤ) → ¬ z ≡ + 0 → ℚ
reciprocal z nz = (1/ ι z) {{ℚ.≢-nonZero (λ e → nz (injective e))}}

*-reciprocal : ∀ z nz → ι z * reciprocal z nz ≡ 1ℚ
*-reciprocal z nz = Q.*-inverseʳ (ι z) {{ℚ.≢-nonZero (λ e → nz (injective e))}}

recip : ℕ → ℚ
recip zero = 0ℚ
recip (suc n) = reciprocal (+ suc n) (λ ())

ν-recip : ∀ n → ν (suc n) * recip (suc n) ≡ 1ℚ
ν-recip n = *-reciprocal (+ suc n) (λ ())

weight : ℕ → ℚ
weight D = 1ℚ - recip D * recip D

-- D² / ((D − 1)(D + 1)) for D ≥ 2.
weight⁻¹ : ℕ → ℚ
weight⁻¹ zero = 1ℚ
weight⁻¹ (suc n) = (ν (suc n) * ν (suc n)) * (recip n * recip (suc (suc n)))

weight-inverse : ∀ D → 2 ℕ.≤ D → weight⁻¹ D * weight D ≡ 1ℚ
weight-inverse (suc (suc m)) (s≤s (s≤s z≤n)) =
  trans (cancel N (recip (suc (suc m))) p′ q′)
    (trans (cong (λ z → p′ * q′ * (N * N - z * z)) (ν-recip (suc m)))
      (trans (cong (λ z → p′ * q′ * (z * z - 1ℚ * 1ℚ)) (ν-+ 1 (suc m)))
        (trans (factor p p′ q′) (trans (cong (λ z → (p * p′) * (z * q′)) (sym above)) (cong₂ _*_ (ν-recip m) (ν-recip (suc (suc m))))))))
  where
  N = ν (suc (suc m))
  p = ν (suc m)
  p′ = recip (suc m)
  q′ = recip (suc (suc (suc m)))
  above : ν (suc (suc (suc m))) ≡ 1ℚ + (1ℚ + p)
  above = trans (ν-+ 1 (suc (suc m))) (cong (_+_ 1ℚ) (ν-+ 1 (suc m)))
  cancel : ∀ N i p′ q′ → ((N * N) * (p′ * q′)) * (1ℚ - i * i) ≡ p′ * q′ * (N * N - (N * i) * (N * i))
  cancel = solve-∀
  factor : ∀ p p′ q′ → p′ * q′ * ((1ℚ + p) * (1ℚ + p) - 1ℚ * 1ℚ) ≡ (p * p′) * ((1ℚ + (1ℚ + p)) * q′)
  factor = solve-∀

------------------------------------------------------------------------
-- Finite products

qprod-cong : ∀ {n} {f g : Fin n → ℚ} → (∀ i → f i ≡ g i) → qprod f ≡ qprod g
qprod-cong {zero} e = refl
qprod-cong {suc n} e = cong₂ _*_ (e zero) (qprod-cong (λ i → e (suc i)))

qprod-ones : ∀ {n} {f : Fin n → ℚ} → (∀ i → f i ≡ 1ℚ) → qprod f ≡ 1ℚ
qprod-ones {zero} e = refl
qprod-ones {suc n} e = cong₂ _*_ (e zero) (qprod-ones (λ i → e (suc i)))

qprod-* : ∀ {n} (f g : Fin n → ℚ) → qprod f * qprod g ≡ qprod (λ i → f i * g i)
qprod-* {zero} f g = refl
qprod-* {suc n} f g = trans (medial (f zero) (qprod (λ i → f (suc i))) (g zero) (qprod (λ i → g (suc i))))
  (cong (f zero * g zero *_) (qprod-* (λ i → f (suc i)) (λ i → g (suc i))))
  where
  medial : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  medial = solve-∀

-- Two products that differ in one factor.
qprod-change : ∀ {n} (f g : Fin n → ℚ) (p : Fin n) (w : ℚ) → f p ≡ w * g p → (∀ i → ¬ i ≡ p → f i ≡ g i) → qprod f ≡ w * qprod g
qprod-change {suc n} f g zero w at off = trans (cong₂ _*_ at (qprod-cong (λ i → off (suc i) (λ ())))) (Q.*-assoc w (g zero) (qprod (λ i → g (suc i))))
qprod-change {suc n} f g (suc p) w at off = trans
  (cong₂ _*_ (off zero (λ ())) (qprod-change (λ i → f (suc i)) (λ i → g (suc i)) p w at (λ i ne → off (suc i) (λ e → ne (suc-inj e)))))
  (exchange (g zero) w (qprod (λ i → g (suc i))))
  where
  open import Data.Fin.Properties using () renaming (suc-injective to suc-inj)
  exchange : ∀ a w b → a * (w * b) ≡ w * (a * b)
  exchange = solve-∀

-- q if the proposition holds, 1 otherwise.
value : {A : Set} → Dec A → ℚ → ℚ
value (yes _) q = q
value (no _) q = 1ℚ

value-yes : {A : Set} (p : Dec A) (q : ℚ) → A → value p q ≡ q
value-yes (yes _) q h = refl
value-yes (no n) q h = ⊥-elim (n h)

value-no : {A : Set} (p : Dec A) (q : ℚ) → ¬ A → value p q ≡ 1ℚ
value-no (yes h) q n = ⊥-elim (n h)
value-no (no _) q n = refl

value-cong : {A B : Set} (p : Dec A) (p′ : Dec B) (q : ℚ) → (A → B) → (B → A) → value p q ≡ value p′ q
value-cong (yes h) p′ q f g = sym (value-yes p′ q (f h))
value-cong (no n) p′ q f g = sym (value-no p′ q (λ h → n (g h)))

value-inverse : {A : Set} (p : Dec A) (q′ q : ℚ) → (A → q′ * q ≡ 1ℚ) → value p q′ * value p q ≡ 1ℚ
value-inverse (yes h) q′ q f = f h
value-inverse (no _) q′ q f = refl

------------------------------------------------------------------------
-- The boxes are numbered down the columns

box-lt : ∀ {a k} {c e : Fin k} (r s : Fin a) → c < e → box {a} {k} c r < box e s
box-lt {a} {suc k} {zero} {suc e} r s _ = subst₂ ℕ._<_ (sym (toℕ-↑ˡ r (size (rect a k)))) (sym (toℕ-↑ʳ a (box e s)))
  (NP.<-≤-trans (toℕ<n r) (NP.m≤m+n a (toℕ (box e s))))
box-lt {a} {suc k} {suc c} {suc e} r s (s≤s lt) = subst₂ ℕ._<_ (sym (toℕ-↑ʳ a (box c r))) (sym (toℕ-↑ʳ a (box e s)))
  (NP.+-monoʳ-< a (box-lt r s lt))

box-row-lt : ∀ {a k} (c : Fin k) {r s : Fin a} → r < s → box {a} {k} c r < box c s
box-row-lt {a} {suc k} zero {r} {s} lt = subst₂ ℕ._<_ (sym (toℕ-↑ˡ r (size (rect a k)))) (sym (toℕ-↑ˡ s (size (rect a k)))) lt
box-row-lt {a} {suc k} (suc c) {r} {s} lt = subst₂ ℕ._<_ (sym (toℕ-↑ʳ a (box c r))) (sym (toℕ-↑ʳ a (box c s))) (NP.+-monoʳ-< a (box-row-lt c lt))

column-filled : ∀ a k → StdTab a k
column-filled a k = record { tab = idₚ ; col-inc = λ c r r′ lt → box-row-lt c lt ; row-inc = λ r c c′ lt → box-lt r r lt }

module _ {a k : ℕ} where
  private
    d = size (rect a k)

  col : Fin d → Fin k
  col b = proj₁ (box-surjective {a} k b)

  row : Fin d → Fin a
  row b = proj₁ (proj₂ (box-surjective {a} k b))

  box-col-row : ∀ b → box (col b) (row b) ≡ b
  box-col-row b = proj₂ (proj₂ (box-surjective {a} k b))

  col-box : ∀ c r → col (box {a} {k} c r) ≡ c
  col-box c r = box-col-injective {a} {k} (box-col-row (box c r))

  row-box : ∀ c r → row (box {a} {k} c r) ≡ r
  row-box c r = trans (sym (lookup-rowword {a} {k} (col b) (row b))) (trans (cong (lookup (rowword a k)) (box-col-row b)) (lookup-rowword {a} {k} c r))
    where b = box {a} {k} c r

  private
    entry : StdTab a k → Fin d → Fin d
    entry t = Perm.π (tab t)

  ----------------------------------------------------------------------
  -- The product R

  -- p is above and to the right of q, and its entry is smaller.
  Counted : StdTab a k → Fin d → Fin d → Set
  Counted t p q = (col q < col p) × (row p < row q) × (entry t p < entry t q)

  counted? : ∀ t p q → Dec (Counted t p q)
  counted? t p q = (col q <? col p) ×? ((row p <? row q) ×? (entry t p <? entry t q))

  distance : Fin d → Fin d → ℕ
  distance p q = (toℕ (col p) ∸ toℕ (col q)) ℕ.+ (toℕ (row q) ∸ toℕ (row p))

  R R⁻¹ : StdTab a k → ℚ
  R t = qprod (λ p → qprod (λ q → value (counted? t p q) (weight (distance p q))))
  R⁻¹ t = qprod (λ p → qprod (λ q → value (counted? t p q) (weight⁻¹ (distance p q))))

  two≤ : ∀ {c e r s} → e ℕ.< c → r ℕ.< s → 2 ℕ.≤ (c ∸ e) ℕ.+ (s ∸ r)
  two≤ lt lt′ = NP.+-mono-≤ (NP.m<n⇒0<n∸m lt) (NP.m<n⇒0<n∸m lt′)

  R⁻¹-R : ∀ t → R⁻¹ t * R t ≡ 1ℚ
  R⁻¹-R t = trans (qprod-* outer⁻¹ outer) (qprod-ones (λ p → trans (qprod-* (inner⁻¹ p) (inner p)) (qprod-ones (λ q →
      value-inverse (counted? t p q) (weight⁻¹ (distance p q)) (weight (distance p q)) (λ h → weight-inverse (distance p q) (two≤ (proj₁ h) (proj₁ (proj₂ h))))))))
    where
    inner inner⁻¹ : Fin d → Fin d → ℚ
    inner p q = value (counted? t p q) (weight (distance p q))
    inner⁻¹ p q = value (counted? t p q) (weight⁻¹ (distance p q))
    outer outer⁻¹ : Fin d → ℚ
    outer p = qprod (inner p)
    outer⁻¹ p = qprod (inner⁻¹ p)

  R-column-filled : ∀ t → t ≈π column-filled a k → R t ≡ 1ℚ
  R-column-filled t e = qprod-ones (λ p → qprod-ones (λ q → value-no (counted? t p q) (weight (distance p q)) (none p q)))
    where
    none : ∀ p q → ¬ Counted t p q
    none p q (right , _ , lt) = NP.<-asym (subst₂ _<_ (e p) (e q) lt)
      (subst₂ _<_ (box-col-row q) (box-col-row p) (box-lt (row q) (row p) right))

  ----------------------------------------------------------------------
  -- Raising exchanges

  record Raising (t t′ : StdTab a k) : Set where
    field
      x y     : Fin d
      next    : toℕ y ≡ suc (toℕ x)
      c e     : Fin k
      r s     : Fin a
      right   : e < c
      above   : r < s
      at-x    : entry t (box c r) ≡ x
      at-y    : entry t (box e s) ≡ y
      entries : ∀ b → entry t′ b ≡ swap x y (entry t b)

    gap : ℕ
    gap = (toℕ c ∸ toℕ e) ℕ.+ (toℕ s ∸ toℕ r)

  raise : ∀ t → t ≈π column-filled a k ⊎ Σ (StdTab a k) (Raising t)
  raise t = go (Paths.find a k t (column-filled a k))
    where
    go : t ≈π column-filled a k ⊎ Paths.Descent a k t (column-filled a k) → t ≈π column-filled a k ⊎ Σ (StdTab a k) (Raising t)
    go (inj₁ same) = inj₁ same
    go (inj₂ (x , y , next , desc)) = inj₂ (Paths.Step.t′ a k t u c e r s x y next at-x at-y desc′ , record
      { x = x ; y = y ; next = next ; c = c ; e = e ; r = r ; s = s ; right = right (<-cmp e c) ; above = above (<-cmp r s)
      ; at-x = at-x ; at-y = at-y ; entries = λ b → refl })
      where
      u = column-filled a k
      p q : Fin d
      p = Perm.π⁻¹ (tab t) x
      q = Perm.π⁻¹ (tab t) y
      c e : Fin k
      c = col p
      e = col q
      r s : Fin a
      r = row p
      s = row q
      at-x : entry t (box c r) ≡ x
      at-x = trans (cong (entry t) (box-col-row p)) (Perm.ππ⁻¹ (tab t) x)
      at-y : entry t (box e s) ≡ y
      at-y = trans (cong (entry t) (box-col-row q)) (Perm.ππ⁻¹ (tab t) y)
      desc′ : box e s < box c r
      desc′ = subst₂ _<_ (sym (box-col-row q)) (sym (box-col-row p)) desc
      not-later : ¬ entry t (box e s) < entry t (box c r)
      not-later lt = NP.<-asym (subst₂ _<_ at-y at-x lt) (subst (toℕ x ℕ.<_) (sym next) (NP.n<1+n (toℕ x)))
      same-column : e ≡ c → Tri (r < s) (r ≡ s) (s < r) → e < c
      same-column ec (tri< r<s _ _) = ⊥-elim (NP.<-asym desc′ (subst (λ c′ → box c r < box c′ s) (sym ec) (box-row-lt c r<s)))
      same-column ec (tri≈ _ rs _) = ⊥-elim (NP.<-irrefl (cong toℕ (cong₂ (box {a} {k}) ec (sym rs))) desc′)
      same-column ec (tri> _ _ s<r) = ⊥-elim (not-later (subst (λ c′ → entry t (box c′ s) < entry t (box c r)) (sym ec) (col-inc t c s r s<r)))
      right : Tri (e < c) (e ≡ c) (c < e) → e < c
      right (tri< lt _ _) = lt
      right (tri≈ _ ec _) = same-column ec (<-cmp r s)
      right (tri> _ _ c<e) = ⊥-elim (NP.<-asym desc′ (box-lt r s c<e))
      left-of : e < c
      left-of = right (<-cmp e c)
      above : Tri (r < s) (r ≡ s) (s < r) → r < s
      above (tri< lt _ _) = lt
      above (tri≈ _ rs _) = ⊥-elim (not-later (subst (λ r′ → entry t (box e r′) < entry t (box c r)) rs (row-inc t r e c left-of)))
      above (tri> _ _ s<r) = ⊥-elim (not-later (NP.<-trans (col-inc t e s r s<r) (row-inc t r e c left-of)))

  R-raising : ∀ {t t′} (E : Raising t t′) → R t ≡ weight (Raising.gap E) * R t′
  R-raising {t} {t′} E = qprod-change (λ b → qprod (factor t b)) (λ b → qprod (factor t′ b)) p w
      (qprod-change (factor t p) (factor t′ p) q w at-pair (λ b′ ne → elsewhere p b′ (λ h → ne (proj₂ h))))
      (λ b ne → qprod-cong (λ b′ → elsewhere b b′ (λ h → ne (proj₁ h))))
    where
    open Raising E
    w = weight gap
    p q : Fin d
    p = box c r
    q = box e s
    factor : StdTab a k → Fin d → Fin d → ℚ
    factor u b b′ = value (counted? u b b′) (weight (distance b b′))

    x<y : x < y
    x<y = subst (toℕ x ℕ.<_) (sym next) (NP.n<1+n (toℕ x))

    entry-injective : ∀ {b b′} → entry t b ≡ entry t b′ → b ≡ b′
    entry-injective = Paths.entry-injective a k t

    col-p = col-box c r
    col-q = col-box e s
    q-left : col q < col p
    q-left = subst₂ _<_ (sym col-q) (sym col-p) right

    same-gap : distance p q ≡ gap
    same-gap = cong₂ ℕ._+_ (cong₂ (λ i j → toℕ i ∸ toℕ j) col-p col-q) (cong₂ (λ i j → toℕ i ∸ toℕ j) (row-box e s) (row-box c r))

    at-pair : factor t p q ≡ w * factor t′ p q
    at-pair = trans (value-yes (counted? t p q) (weight (distance p q))
        (q-left , subst₂ _<_ (sym (row-box c r)) (sym (row-box e s)) above , subst₂ _<_ (sym at-x) (sym at-y) x<y))
      (trans (cong weight same-gap) (sym (trans (cong (w *_) (value-no (counted? t′ p q) (weight (distance p q)) not)) (Q.*-identityʳ w))))
      where
      not : ¬ Counted t′ p q
      not (_ , _ , lt) = NP.<-asym x<y (subst₂ _<_ (trans (entries p) (trans (cong (swap x y) at-x) (swap-x next)))
        (trans (entries q) (trans (cong (swap x y) at-y) (swap-y next))) lt)

    elsewhere : ∀ b b′ → ¬ (b ≡ p × b′ ≡ q) → factor t b b′ ≡ factor t′ b b′
    elsewhere b b′ ne = value-cong (counted? t b b′) (counted? t′ b b′) (weight (distance b b′)) forth back
      where
      forth : Counted t b b′ → Counted t′ b b′
      forth (l , h , lt) = l , h , subst₂ _<_ (sym (entries b)) (sym (entries b′))
        (swap-mono next lt (λ z → ne (entry-injective (trans (proj₁ z) (sym at-x)) , entry-injective (trans (proj₂ z) (sym at-y)))))
      undo : ∀ b₀ {z} → swap x y (entry t b₀) ≡ z → entry t b₀ ≡ swap x y z
      undo b₀ h = trans (sym (swap-invol next (entry t b₀))) (cong (swap x y) h)
      back : Counted t′ b b′ → Counted t b b′
      back (l , h , lt) = l , h , subst₂ _<_ (swap-invol next (entry t b)) (swap-invol next (entry t b′))
        (swap-mono next (subst₂ _<_ (entries b) (entries b′) lt) (λ z → NP.<-asym q-left
          (subst₂ (λ m n → col m < col n) (entry-injective (trans (undo b′ (proj₂ z)) (trans (swap-y next) (sym at-x))))
            (entry-injective (trans (undo b (proj₁ z)) (trans (swap-x next) (sym at-y)))) l)))

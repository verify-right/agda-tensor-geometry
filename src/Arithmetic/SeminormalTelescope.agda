{-# OPTIONS --safe --without-K #-}
-- The box-pair product of the seminormal norms as a product of factors Δ/(Δ − 1).
--
-- Let t be a standard tableau of shape a × k, q = (e, s) a box (column, row) and r < s a row above it.  Let L be the number
-- of entries of row r that are smaller than t(q).  At the time t(q) the first free box of row r is (L, r), and
--     Δ(r, q) = (L − r) − (e − s) = (L − e) + (s − r) ≥ 2
-- is its content minus the content of q (`Δ-content`).
--
-- Results.  R is the product of 1 − 1/D² over pairs of boxes of `Arithmetic.SeminormalProduct`.
--   * `row-telescopes`: the factors of R for a fixed q and the boxes of row r have the product
--       (s − r)/(s − r + 1) · Δ/(Δ − 1).
--   * `telescoped`:  (a!)ᵏ · R(t) = ∏_q ∏_{r < s} Δ(r, q)/(Δ(r, q) − 1).
--   * `Δ-raised`, `Δ-lowered`, `Δ-elsewhere`: let the entries x of p = (c, r) and x + 1 of q be exchanged, p above and to the
--     right of q, and let D be the difference of their contents.  Then Δ(r, q) changes from D + 1 to D, and no other
--     Δ changes.  The factor changes from (D + 1)/D to D/(D − 1); `ratio-suc` compares the two by
--     `Arithmetic.ContentSwapRatio.swap-ratio`.
--
-- Proof of `row-telescopes`.  The entries of a row increase, so the counted boxes are those in the columns e < c < L.  Their
-- distances D to q are the consecutive numbers from s − r + 1 to Δ − 1, and 1 − 1/D² = ((D − 1)/D) · ((D + 1)/D) telescopes.
-- For `telescoped` the factors (s − r)/(s − r + 1), r < s, have the product 1/(s + 1); over all boxes this gives 1/(a!)ᵏ.
--
-- Numerical test: `examples/python/seminormal_telescoping.py`.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, revised version https://arxiv.org/abs/math/0503040,
-- Prop. 6.1.  The ratio 1 − 1/D² of the squared norms follows from it and from orthogonality; the product is not stated there.
-- Setting: Chen–Yuan, arXiv:2611.28474v2
-- (theorem numbers not checked here).
module Arithmetic.SeminormalTelescope where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; pred; _∸_; _^_; _!; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ; inject₁; _<_; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_<?_; toℕ-injective; toℕ<n; toℕ-fromℕ; toℕ-inject₁)
import Data.Integer.Base as ZB
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ; _*_; _+_; _-_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Algebra.Properties.CommutativeMonoid.Sum Q.*-1-commutativeMonoid as ∏
open import Algebra.RationalAMGM using (ν; ν-+; ν-*; qprod)
open import Arithmetic.IntegerRational using (ι)
open import Tensor.WordBasis using (Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.AdjacentSwap using (swap; swap-x; swap-y; swap-mono; swap-invol)
open import Arithmetic.SpechtVector using (rect; box)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc)
open import Arithmetic.SeminormalProduct
open import Arithmetic.SeminormalNorm using (gap-difference)
open import Arithmetic.ContentSwapRatio using (swap-ratio) renaming (content to content-at)
import Arithmetic.StandardTableauPaths as Paths

------------------------------------------------------------------------
-- The factor Δ/(Δ − 1)

ratio : ℕ → ℚ
ratio Δ = ν Δ * recip (pred Δ)

ν-suc : ∀ n → ν (suc n) ≡ 1ℚ + ν n
ν-suc n = ν-+ 1 n

ratio-defining : ∀ D → ratio (suc (suc D)) * (ν (suc (suc D)) - 1ℚ) ≡ ν (suc (suc D))
ratio-defining D = trans (cong (λ z → ratio (suc (suc D)) * (z - 1ℚ)) (ν-suc (suc D)))
  (trans (gather (ν (suc (suc D))) (recip (suc D)) (ν (suc D))) (trans (cong (ν (suc (suc D)) *_) (ν-recip D)) (Q.*-identityʳ _)))
  where
  gather : ∀ N i p → (N * i) * ((1ℚ + p) - 1ℚ) ≡ N * (p * i)
  gather = solve-∀

-- (D + 1)/D = (1 − 1/D²) · D/(D − 1) for D ≥ 2.
ratio-suc : ∀ D → 2 ℕ.≤ D → ratio (suc D) ≡ weight D * ratio D
ratio-suc (suc (suc m)) (s≤s (s≤s z≤n)) = trans (cong (_* recip D) (trans (ν-suc D) (Q.+-comm 1ℚ (ν D))))
  (swap-ratio (ν D) (recip D) (recip (suc m)) (trans (Q.*-comm (recip D) (ν D)) (ν-recip (suc m)))
    (trans (cong (λ z → recip (suc m) * (z - 1ℚ)) (ν-suc (suc m))) (trans (cancel (recip (suc m)) (ν (suc m))) (ν-recip m))))
  where
  D = suc (suc m)
  cancel : ∀ i p → i * ((1ℚ + p) - 1ℚ) ≡ p * i
  cancel = solve-∀

------------------------------------------------------------------------
-- Telescoping products

-- h/(h + 1)
leg : ℕ → ℚ
leg h = ν h * recip (suc h)

private
  -- (1 − 1/N²) · N/(N + 1) = (N − 1)/N for N = h + 1.
  leg-step : ∀ h → weight (suc h) * leg (suc h) ≡ leg h
  leg-step h = trans (cong (λ z → (z * z - i * i) * (N * j)) (sym (ν-recip h)))
    (trans (cong (λ z → ((z * i) * (z * i) - i * i) * (z * j)) (ν-suc h))
      (trans (factor p i j) (trans (cong₂ (λ u v → ((u * i) * i) * (p * (v * j))) (sym (ν-suc h)) (sym (trans (ν-suc (suc h)) (cong (_+_ 1ℚ) (ν-suc h)))))
        (trans (cong₂ (λ u v → (u * i) * (p * v)) (ν-recip h) (ν-recip (suc h))) (finish p i)))))
    where
    p = ν h
    N = ν (suc h)
    i = recip (suc h)
    j = recip (suc (suc h))
    factor : ∀ p i j → (((1ℚ + p) * i) * ((1ℚ + p) * i) - i * i) * ((1ℚ + p) * j) ≡ (((1ℚ + p) * i) * i) * (p * ((1ℚ + (1ℚ + p)) * j))
    factor = solve-∀
    finish : ∀ p i → (1ℚ * i) * (p * 1ℚ) ≡ p * i
    finish = solve-∀

  leg-ratio : ∀ h → leg (suc h) * ratio (suc (suc h)) ≡ 1ℚ
  leg-ratio h = trans (regroup (ν (suc h)) (recip (suc (suc h))) (ν (suc (suc h))) (recip (suc h))) (cong₂ _*_ (ν-recip h) (ν-recip (suc h)))
    where
    regroup : ∀ p j N i → (p * j) * (N * i) ≡ (p * i) * (N * j)
    regroup = solve-∀

-- ∏_{D = h + 1}^{h + m} (1 − 1/D²) = h/(h + 1) · (h + m + 1)/(h + m), h ≥ 1.
consecutive : ∀ n m h (f : Fin n → ℚ) → m ℕ.≤ n → (∀ j → toℕ j ℕ.< m → f j ≡ weight (suc (toℕ j) ℕ.+ suc h)) →
  (∀ j → m ℕ.≤ toℕ j → f j ≡ 1ℚ) → qprod f ≡ leg (suc h) * ratio (suc (m ℕ.+ suc h))
consecutive n zero h f _ _ out = trans (qprod-ones (λ j → out j z≤n)) (sym (leg-ratio h))
consecutive (suc n) (suc m) h f (s≤s m≤n) inside out =
  trans (cong₂ _*_ (inside zero (s≤s z≤n))
      (consecutive n m (suc h) (λ j → f (suc j)) m≤n (λ j lt → trans (inside (suc j) (s≤s lt)) (cong (λ D → weight (suc D)) (sym (NP.+-suc (toℕ j) (suc h)))))
        (λ j le → out (suc j) (s≤s le))))
    (trans (sym (Q.*-assoc (weight (suc (suc h))) (leg (suc (suc h))) _))
      (cong₂ _*_ (leg-step (suc h)) (cong (λ D → ratio (suc D)) (NP.+-suc m (suc h)))))

-- The same product over the columns e < c < L, D = (c − e) + h.
interval : ∀ k e L h (f : Fin k → ℚ) → e ℕ.< L → L ℕ.≤ k → 1 ℕ.≤ h → (∀ c → toℕ c ℕ.≤ e → f c ≡ 1ℚ) →
  (∀ c → e ℕ.< toℕ c → toℕ c ℕ.< L → f c ≡ weight ((toℕ c ∸ e) ℕ.+ h)) → (∀ c → L ℕ.≤ toℕ c → f c ≡ 1ℚ) →
  qprod f ≡ leg h * ratio ((L ∸ e) ℕ.+ h)
interval (suc k) zero (suc m) (suc h) f _ (s≤s m≤k) _ low mid high = trans (cong₂ _*_ (low zero z≤n)
    (consecutive k m h (λ c → f (suc c)) m≤k (λ c lt → mid (suc c) (s≤s z≤n) (s≤s lt)) (λ c le → high (suc c) (s≤s le))))
  (Q.*-identityˡ _)
interval (suc k) (suc e) (suc L) h f (s≤s lt) (s≤s le) pos low mid high = trans (cong₂ _*_ (low zero z≤n)
    (interval k e L h (λ c → f (suc c)) lt le pos (λ c l → low (suc c) (s≤s l)) (λ c l l′ → mid (suc c) (s≤s l) (s≤s l′)) (λ c l → high (suc c) (s≤s l))))
  (Q.*-identityˡ _)

-- ∏_{r < s} (s − r)/(s − r + 1) = 1/(s + 1)
legs : ∀ {a} (s : Fin a) → qprod {a} (λ r → value (r <? s) (leg (toℕ s ∸ toℕ r))) ≡ recip (suc (toℕ s))
legs {suc a} zero = trans (qprod-ones {suc a} {λ r → value (r <? zero {a}) (leg (0 ∸ toℕ r))} (λ r → value-no (r <? zero {a}) (leg (0 ∸ toℕ r)) (λ ()))) (sym recip-one)
  where
  recip-one : recip 1 ≡ 1ℚ
  recip-one = trans (sym (Q.*-identityˡ (recip 1))) (ν-recip 0)
legs {suc a} (suc s) = trans (cong₂ _*_ (value-yes (zero {a} <? suc s) (leg (suc (toℕ s))) (s≤s z≤n))
    (trans (qprod-cong {a} (λ r → value-cong (suc r <? suc s) (r <? s) (leg (toℕ s ∸ toℕ r)) (λ { (s≤s l) → l }) s≤s)) (legs s)))
  (trans (move (ν (suc (toℕ s))) (recip (suc (suc (toℕ s)))) (recip (suc (toℕ s))))
    (trans (cong (_* recip (suc (suc (toℕ s)))) (ν-recip (toℕ s))) (Q.*-identityˡ _)))
  where
  move : ∀ p j i → (p * j) * i ≡ (p * i) * j
  move = solve-∀

------------------------------------------------------------------------
-- Products over the boxes and factorials

qprod-↑ : ∀ m {n} (f : Fin (m ℕ.+ n) → ℚ) → qprod f ≡ qprod (λ i → f (i ↑ˡ n)) * qprod (λ j → f (m ↑ʳ j))
qprod-↑ zero f = sym (Q.*-identityˡ (qprod f))
qprod-↑ (suc m) {n} f = trans (cong (f zero *_) (qprod-↑ m (λ i → f (suc i))))
  (sym (Q.*-assoc (f zero) (qprod (λ i → f (suc i ↑ˡ n))) (qprod (λ j → f (suc m ↑ʳ j)))))

qprod-box : ∀ a k (f : Fin (size (rect a k)) → ℚ) → qprod f ≡ qprod (λ c → qprod (λ r → f (box {a} {k} c r)))
qprod-box a zero f = refl
qprod-box a (suc k) f = trans (qprod-↑ a f) (cong (qprod (λ r → f (r ↑ˡ size (rect a k))) *_) (qprod-box a k (λ b → f (a ↑ʳ b))))

factorial-inverse : ∀ a → ν (a !) * qprod {a} (λ s → recip (suc (toℕ s))) ≡ 1ℚ
factorial-inverse zero = refl
factorial-inverse (suc a) = trans (cong₂ _*_ (ν-* (suc a) (a !)) last-factor)
  (trans (regroup (ν (suc a)) (ν (a !)) (qprod {a} (λ s → recip (suc (toℕ s)))) (recip (suc a))) (cong₂ _*_ (ν-recip a) (factorial-inverse a)))
  where
  f : Fin (suc a) → ℚ
  f s = recip (suc (toℕ s))
  split : qprod f ≡ qprod {a} (λ s → f (inject₁ s)) * f (fromℕ a)
  split = ∏.sum-init-last f
  last-factor : qprod f ≡ qprod {a} (λ s → recip (suc (toℕ s))) * recip (suc a)
  last-factor = trans split (cong₂ _*_ (qprod-cong {a} {λ s → f (inject₁ s)} {λ s → recip (suc (toℕ s))} (λ s → cong (λ n → recip (suc n)) (toℕ-inject₁ s)))
    (cong (λ n → recip (suc n)) (toℕ-fromℕ a)))
  regroup : ∀ n f p i → (n * f) * (p * i) ≡ (n * i) * (f * p)
  regroup = solve-∀

power-inverse : ∀ a k → ν ((a !) ^ k) * qprod {k} (λ _ → qprod {a} (λ s → recip (suc (toℕ s)))) ≡ 1ℚ
power-inverse a zero = refl
power-inverse a (suc k) = trans (cong (_* (P * qprod {k} (λ _ → P))) (ν-* (a !) ((a !) ^ k)))
  (trans (regroup (ν (a !)) (ν ((a !) ^ k)) P (qprod {k} (λ _ → P))) (cong₂ _*_ (factorial-inverse a) (power-inverse a k)))
  where
  P = qprod {a} (λ s → recip (suc (toℕ s)))
  regroup : ∀ n f p i → (n * f) * (p * i) ≡ (n * p) * (f * i)
  regroup = solve-∀

------------------------------------------------------------------------
-- The number of indices with a property

bit : {A : Set} → Dec A → ℕ
bit (yes _) = 1
bit (no _) = 0

count : ∀ {n} {P : Fin n → Set} → (∀ i → Dec (P i)) → ℕ
count {zero} P? = 0
count {suc n} P? = bit (P? zero) ℕ.+ count (λ i → P? (suc i))

count≤ : ∀ {n} {P : Fin n → Set} (P? : ∀ i → Dec (P i)) → count P? ℕ.≤ n
count≤ {zero} P? = z≤n
count≤ {suc n} P? = go (P? zero)
  where
  go : ∀ d → bit d ℕ.+ count (λ i → P? (suc i)) ℕ.≤ suc n
  go (yes _) = s≤s (count≤ (λ i → P? (suc i)))
  go (no _) = NP.m≤n⇒m≤1+n (count≤ (λ i → P? (suc i)))

-- A property that holds for exactly the first m indices holds for m of them.
count-initial : ∀ {n} {P : Fin n → Set} (P? : ∀ i → Dec (P i)) m → m ℕ.≤ n → (∀ i → P i → toℕ i ℕ.< m) → (∀ i → toℕ i ℕ.< m → P i) → count P? ≡ m
count-initial {zero} P? zero _ to from = refl
count-initial {suc n} P? zero _ to from = go (P? zero)
  where
  go : ∀ d → bit d ℕ.+ count (λ i → P? (suc i)) ≡ 0
  go (yes h) = ⊥-elim (NP.n≮0 (to zero h))
  go (no _) = count-initial (λ i → P? (suc i)) 0 z≤n (λ i h → ⊥-elim (NP.n≮0 (to (suc i) h))) (λ i ())
count-initial {suc n} P? (suc m) (s≤s m≤n) to from = go (P? zero)
  where
  go : ∀ d → bit d ℕ.+ count (λ i → P? (suc i)) ≡ suc m
  go (yes _) = cong suc (count-initial (λ i → P? (suc i)) m m≤n (λ i h → NP.≤-pred (to (suc i) h)) (λ i lt → from (suc i) (s≤s lt)))
  go (no no-first) = ⊥-elim (no-first (from zero (s≤s z≤n)))

count-cong : ∀ {n} {P P′ : Fin n → Set} (P? : ∀ i → Dec (P i)) (P′? : ∀ i → Dec (P′ i)) → (∀ i → P i → P′ i) → (∀ i → P′ i → P i) → count P? ≡ count P′?
count-cong {zero} P? P′? to from = refl
count-cong {suc n} P? P′? to from = cong₂ ℕ._+_ (go (P? zero) (P′? zero)) (count-cong (λ i → P? (suc i)) (λ i → P′? (suc i)) (λ i → to (suc i)) (λ i → from (suc i)))
  where
  go : ∀ d d′ → bit d ≡ bit d′
  go (yes _) (yes _) = refl
  go (yes h) (no n′) = ⊥-elim (n′ (to zero h))
  go (no n′) (yes h) = ⊥-elim (n′ (from zero h))
  go (no _) (no _) = refl

-- A property closed under smaller indices holds exactly below its count.
count-closed : ∀ {n} {P : Fin n → Set} (P? : ∀ i → Dec (P i)) → (∀ i j → i < j → P j → P i) → ∀ i → (P i → toℕ i ℕ.< count P?) × (toℕ i ℕ.< count P? → P i)
count-closed {suc n} {P} P? closed i = go (P? zero) i
  where
  rest = λ i → P? (suc i)
  closed′ : ∀ i j → i < j → P (suc j) → P (suc i)
  closed′ i j lt = closed (suc i) (suc j) (s≤s lt)
  go : ∀ d i → (P i → toℕ i ℕ.< bit d ℕ.+ count rest) × (toℕ i ℕ.< bit d ℕ.+ count rest → P i)
  go (yes h) zero = (λ _ → s≤s z≤n) , (λ _ → h)
  go (yes h) (suc i) = (λ p → s≤s (proj₁ (count-closed rest closed′ i) p)) , (λ lt → proj₂ (count-closed rest closed′ i) (NP.≤-pred lt))
  go (no n′) i = (λ p → ⊥-elim (none i p)) , (λ lt → ⊥-elim (NP.n≮0 (subst (toℕ i ℕ.<_) empty lt)))
    where
    none : ∀ i → ¬ P i
    none zero p = n′ p
    none (suc i) p = n′ (closed zero (suc i) (s≤s z≤n) p)
    empty : count rest ≡ 0
    empty = count-initial rest 0 z≤n (λ i p → ⊥-elim (none (suc i) p)) (λ i ())

------------------------------------------------------------------------
-- The telescoping identity

module _ {a k : ℕ} where
  private
    d = size (rect a k)

    entry : StdTab a k → Fin d → Fin d
    entry t = Perm.π (tab t)

  before? : ∀ t r q c → Dec (entry t (box {a} {k} c r) < entry t q)
  before? t r q c = entry t (box {a} {k} c r) <? entry t q

  -- The number of entries of row r that are smaller than the entry of q.
  arm : StdTab a k → Fin a → Fin d → ℕ
  arm t r q = count (before? t r q)

  Δ : StdTab a k → Fin a → Fin d → ℕ
  Δ t r q = (arm t r q ∸ toℕ (col {a} {k} q)) ℕ.+ (toℕ (row {a} {k} q) ∸ toℕ r)

  below-arm : ∀ t r q c → (entry t (box {a} {k} c r) < entry t q → toℕ c ℕ.< arm t r q) × (toℕ c ℕ.< arm t r q → entry t (box {a} {k} c r) < entry t q)
  below-arm t r q = count-closed (before? t r q) (λ c c′ lt h → NP.<-trans (row-inc t r c c′ lt) h)

  -- The box {a} {k} of row r in the column of q is counted.
  col<arm : ∀ t {r} q → r < row {a} {k} q → toℕ (col {a} {k} q) ℕ.< arm t r q
  col<arm t {r} q lt = proj₁ (below-arm t r q (col {a} {k} q)) (subst (λ b → entry t (box {a} {k} (col {a} {k} q) r) < entry t b) (box-col-row {a} {k} q) (col-inc t (col {a} {k} q) r (row {a} {k} q) lt))

  -- Δ is the content of the first free box {a} {k} of row r minus the content of q.
  Δ-content : ∀ t {r} q → r < row {a} {k} q → content-at (toℕ r) (arm t r q) ZB.- content-at (toℕ (row {a} {k} q)) (toℕ (col {a} {k} q)) ≡ + Δ t r q
  Δ-content t q lt = gap-difference (NP.<⇒≤ (col<arm t q lt)) (NP.<⇒≤ lt)

  2≤Δ : ∀ t {r} q → r < row {a} {k} q → 2 ℕ.≤ Δ t r q
  2≤Δ t q lt = two≤ {a} {k} (col<arm t q lt) lt

  private
    pair : StdTab a k → Fin d → Fin d → ℚ
    pair t p q = value (counted? t p q) (weight (distance {a} {k} p q))

  row-telescopes : ∀ t {r} q → r < row {a} {k} q →
    qprod (λ c → value (counted? t (box {a} {k} c r) q) (weight (distance {a} {k} (box {a} {k} c r) q))) ≡ leg (toℕ (row {a} {k} q) ∸ toℕ r) * ratio (Δ t r q)
  row-telescopes t {r} q r<s = interval k (toℕ (col {a} {k} q)) (arm t r q) (toℕ (row {a} {k} q) ∸ toℕ r) (λ c → pair t (box {a} {k} c r) q)
      (col<arm t q r<s) (count≤ (before? t r q)) (NP.m<n⇒0<n∸m r<s) low middle high
    where
    at-col : ∀ c → toℕ (col {a} {k} (box {a} {k} c r)) ≡ toℕ c
    at-col c = cong toℕ (col-box {a} {k} c r)
    low : ∀ c → toℕ c ℕ.≤ toℕ (col {a} {k} q) → pair t (box {a} {k} c r) q ≡ 1ℚ
    low c le = value-no (counted? t (box {a} {k} c r) q) _ (λ h → NP.<⇒≱ (subst (toℕ (col {a} {k} q) ℕ.<_) (at-col c) (proj₁ h)) le)
    middle : ∀ c → toℕ (col {a} {k} q) ℕ.< toℕ c → toℕ c ℕ.< arm t r q → pair t (box {a} {k} c r) q ≡ weight ((toℕ c ∸ toℕ (col {a} {k} q)) ℕ.+ (toℕ (row {a} {k} q) ∸ toℕ r))
    middle c l l′ = trans (value-yes (counted? t (box {a} {k} c r) q) _ (subst (toℕ (col {a} {k} q) ℕ.<_) (sym (at-col c)) l ,
        subst (_< row {a} {k} q) (sym (row-box {a} {k} c r)) r<s , proj₂ (below-arm t r q c) l′))
      (cong weight (cong₂ (λ c′ r′ → (c′ ∸ toℕ (col {a} {k} q)) ℕ.+ (toℕ (row {a} {k} q) ∸ toℕ r′)) (at-col c) (row-box {a} {k} c r)))
    high : ∀ c → arm t r q ℕ.≤ toℕ c → pair t (box {a} {k} c r) q ≡ 1ℚ
    high c le = value-no (counted? t (box {a} {k} c r) q) _ (λ h → NP.<⇒≱ (proj₁ (below-arm t r q c) (proj₂ (proj₂ h))) le)

  -- The factor of a row r and a box {a} {k} q; 1 if r is not above q.
  factor : StdTab a k → Fin a → Fin d → ℚ
  factor t r q = value (r <? row {a} {k} q) (ratio (Δ t r q))

  ratios : StdTab a k → ℚ
  ratios t = qprod (λ q → qprod (λ r → factor t r q))

  private
    leg-factor : Fin a → Fin d → ℚ
    leg-factor r q = value (r <? row {a} {k} q) (leg (toℕ (row {a} {k} q) ∸ toℕ r))

    row-product : ∀ t r q → qprod (λ c → pair t (box {a} {k} c r) q) ≡ leg-factor r q * factor t r q
    row-product t r q = go (r <? row {a} {k} q)
      where
      go : (D : Dec (r < row {a} {k} q)) → qprod (λ c → pair t (box {a} {k} c r) q) ≡ value D (leg (toℕ (row {a} {k} q) ∸ toℕ r)) * value D (ratio (Δ t r q))
      go (yes lt) = row-telescopes t q lt
      go (no n) = qprod-ones (λ c → value-no (counted? t (box {a} {k} c r) q) _ (λ h → n (subst (_< row {a} {k} q) (row-box {a} {k} c r) (proj₁ (proj₂ h)))))

    legs-product : ν ((a !) ^ k) * qprod (λ q → qprod (λ r → leg-factor r q)) ≡ 1ℚ
    legs-product = trans (cong (ν ((a !) ^ k) *_) (trans (qprod-cong (λ q → legs (row {a} {k} q)))
        (trans (qprod-box a k (λ q → recip (suc (toℕ (row {a} {k} q))))) (qprod-cong {k} (λ c → qprod-cong {a} (λ s → cong (λ s′ → recip (suc (toℕ s′))) (row-box {a} {k} c s)))))))
      (power-inverse a k)

  telescoped : ∀ t → ι (+ ((a !) ^ k)) * R t ≡ ratios t
  telescoped t = trans (cong (ν ((a !) ^ k) *_) by-rows)
    (trans (sym (Q.*-assoc (ν ((a !) ^ k)) (qprod (λ q → qprod (λ r → leg-factor r q))) (ratios t)))
      (trans (cong (_* ratios t) legs-product) (Q.*-identityˡ (ratios t))))
    where
    by-rows : R t ≡ qprod (λ q → qprod (λ r → leg-factor r q)) * ratios t
    by-rows = trans (∏.∑-comm (pair t)) (trans (qprod-cong (λ q →
        trans (qprod-box a k (λ p → pair t p q)) (trans (∏.∑-comm {k} {a} (λ c r → pair t (box {a} {k} c r) q))
          (trans (qprod-cong (λ r → row-product t r q)) (sym (qprod-* (λ r → leg-factor r q) (λ r → factor t r q)))))))
      (sym (qprod-* (λ q → qprod (λ r → leg-factor r q)) (λ q → qprod (λ r → factor t r q)))))

  ----------------------------------------------------------------------
  -- An exchange changes one factor

  module _ {t t′ : StdTab a k} (E : Raising t t′) where
    open Raising E

    private
      p q : Fin d
      p = box {a} {k} c r
      q = box {a} {k} e s

      x<y : x < y
      x<y = subst (toℕ x ℕ.<_) (sym next) (NP.n<1+n (toℕ x))

      now-p : entry t′ p ≡ y
      now-p = trans (entries p) (trans (cong (swap x y) at-x) (swap-x next))

      now-q : entry t′ q ≡ x
      now-q = trans (entries q) (trans (cong (swap x y) at-y) (swap-y next))

      -- Nothing lies between x and y.
      between : ∀ {z : Fin d} → z < y → ¬ z ≡ x → z < x
      between lt ne = NP.≤∧≢⇒< (NP.≤-pred (subst (_ ℕ.<_) next lt)) (λ h → ne (toℕ-injective h))

      Δ-at : ∀ u m → arm u r q ≡ m → Δ u r q ≡ (m ∸ toℕ e) ℕ.+ (toℕ s ∸ toℕ r)
      Δ-at u m h = cong₂ ℕ._+_ (cong₂ (λ i j → i ∸ toℕ j) h (col-box {a} {k} e s)) (cong (λ j → toℕ j ∸ toℕ r) (row-box {a} {k} e s))

      arm-raised : arm t r q ≡ suc (toℕ c)
      arm-raised = count-initial (before? t r q) (suc (toℕ c)) (toℕ<n c) to from
        where
        to : ∀ c′ → entry t (box {a} {k} c′ r) < entry t q → toℕ c′ ℕ.< suc (toℕ c)
        to c′ h = s≤s (NP.≮⇒≥ (λ lt → NP.<⇒≱ (subst (_< entry t (box {a} {k} c′ r)) at-x (row-inc t r c c′ lt))
          (NP.≤-pred (subst (toℕ (entry t (box {a} {k} c′ r)) ℕ.<_) (trans (cong toℕ at-y) next) h))))
        from : ∀ c′ → toℕ c′ ℕ.< suc (toℕ c) → entry t (box {a} {k} c′ r) < entry t q
        from c′ lt = subst (entry t (box {a} {k} c′ r) <_) (sym at-y) (NP.≤-<-trans at-most x<y)
          where
          at-most : toℕ (entry t (box {a} {k} c′ r)) ℕ.≤ toℕ x
          at-most = go (toℕ c′ NP.≟ toℕ c)
            where
            go : Dec (toℕ c′ ≡ toℕ c) → toℕ (entry t (box {a} {k} c′ r)) ℕ.≤ toℕ x
            go (yes h) = NP.≤-reflexive (cong toℕ (trans (cong (λ z → entry t (box {a} {k} z r)) (toℕ-injective h)) at-x))
            go (no ne) = NP.<⇒≤ (subst (entry t (box {a} {k} c′ r) <_) at-x (row-inc t r c′ c (NP.≤∧≢⇒< (NP.≤-pred lt) ne)))

      arm-lowered : arm t′ r q ≡ toℕ c
      arm-lowered = count-initial (before? t′ r q) (toℕ c) (NP.<⇒≤ (toℕ<n c)) to from
        where
        to : ∀ c′ → entry t′ (box {a} {k} c′ r) < entry t′ q → toℕ c′ ℕ.< toℕ c
        to c′ h = NP.≰⇒> (λ le → NP.<-asym (subst (entry t′ (box {a} {k} c′ r) <_) now-q h) (NP.<-≤-trans x<y (at-least le)))
          where
          at-least : toℕ c ℕ.≤ toℕ c′ → toℕ y ℕ.≤ toℕ (entry t′ (box {a} {k} c′ r))
          at-least le = go (toℕ c NP.≟ toℕ c′)
            where
            go : Dec (toℕ c ≡ toℕ c′) → toℕ y ℕ.≤ toℕ (entry t′ (box {a} {k} c′ r))
            go (yes h) = NP.≤-reflexive (cong toℕ (trans (sym now-p) (cong (λ z → entry t′ (box {a} {k} z r)) (toℕ-injective h))))
            go (no ne) = NP.<⇒≤ (subst (_< entry t′ (box {a} {k} c′ r)) now-p (row-inc t′ r c c′ (NP.≤∧≢⇒< le ne)))
        from : ∀ c′ → toℕ c′ ℕ.< toℕ c → entry t′ (box {a} {k} c′ r) < entry t′ q
        from c′ lt = subst (entry t′ (box {a} {k} c′ r) <_) (sym now-q) (between (subst (entry t′ (box {a} {k} c′ r) <_) now-p (row-inc t′ r c′ c lt))
          (λ h → NP.<-irrefl (cong toℕ (rows-agree h)) above))
          where
          -- x is the entry of q, which lies in row s.
          rows-agree : entry t′ (box {a} {k} c′ r) ≡ x → r ≡ s
          rows-agree h = trans (sym (row-box {a} {k} c′ r)) (trans (cong (row {a} {k}) (Paths.entry-injective a k t′ (trans h (sym now-q)))) (row-box {a} {k} e s))

    -- Before the exchange x lies in row r and x + 1 in q.
    Δ-raised : Δ t r q ≡ suc gap
    Δ-raised = trans (Δ-at t (suc (toℕ c)) arm-raised) (cong (ℕ._+ (toℕ s ∸ toℕ r)) (NP.+-∸-assoc 1 (NP.<⇒≤ right)))

    Δ-lowered : Δ t′ r q ≡ gap
    Δ-lowered = Δ-at t′ (toℕ c) arm-lowered

    -- Every other Δ is unchanged.
    Δ-elsewhere : ∀ r′ q′ → r′ < row {a} {k} q′ → ¬ (r′ ≡ r × q′ ≡ q) → Δ t r′ q′ ≡ Δ t′ r′ q′
    Δ-elsewhere r′ q′ r′<s′ ne = cong (λ m → (m ∸ toℕ (col {a} {k} q′)) ℕ.+ (toℕ (row {a} {k} q′) ∸ toℕ r′)) (count-cong (before? t r′ q′) (before? t′ r′ q′) forth back)
      where
      inj : ∀ {b b′} → entry t b ≡ entry t b′ → b ≡ b′
      inj = Paths.entry-injective a k t
      in-row : ∀ {c′ c″ r″} → box {a} {k} c′ r′ ≡ box {a} {k} c″ r″ → r′ ≡ r″
      in-row {c′} {c″} {r″} h = trans (sym (row-box {a} {k} c′ r′)) (trans (cong (row {a} {k}) h) (row-box {a} {k} c″ r″))
      forth : ∀ c′ → entry t (box {a} {k} c′ r′) < entry t q′ → entry t′ (box {a} {k} c′ r′) < entry t′ q′
      forth c′ lt = subst₂ _<_ (sym (entries (box {a} {k} c′ r′))) (sym (entries q′))
        (swap-mono next lt (λ z → ne (in-row (inj (trans (proj₁ z) (sym at-x))) , inj (trans (proj₂ z) (sym at-y)))))
      undo : ∀ b₀ {z} → swap x y (entry t b₀) ≡ z → entry t b₀ ≡ swap x y z
      undo b₀ h = trans (sym (swap-invol next (entry t b₀))) (cong (swap x y) h)
      back : ∀ c′ → entry t′ (box {a} {k} c′ r′) < entry t′ q′ → entry t (box {a} {k} c′ r′) < entry t q′
      back c′ lt = subst₂ _<_ (swap-invol next (entry t (box {a} {k} c′ r′))) (swap-invol next (entry t q′))
        (swap-mono next (subst₂ _<_ (entries (box {a} {k} c′ r′)) (entries q′) lt) excluded)
        where
        excluded : ¬ (swap x y (entry t (box {a} {k} c′ r′)) ≡ x × swap x y (entry t q′) ≡ y)
        excluded (h , h′) = NP.<-asym above (subst₂ _<_
          (in-row (inj (trans (undo (box {a} {k} c′ r′) h) (trans (swap-x next) (sym at-y)))))
          (trans (cong (row {a} {k}) (inj (trans (undo q′ h′) (trans (swap-y next) (sym at-x))))) (row-box {a} {k} c r)) r′<s′)

{-# OPTIONS --safe --without-K #-}
-- Midpoint bisection for a relative continuation bound.
--
-- From B F a s and an upper endpoint F a u, escape when u < s: the bound
-- itself answers.  Otherwise the width is w = u − s ≥ 0.  For η > 0 take n
-- with w ≤ n · η (n = 0 when w = 0; the Archimedean property of ℚ when
-- w > 0).  Each of the n steps is CostAnswerSplit.fixed-split at the
-- midpoint, keeping the upper or the lower half and an F upper endpoint.
-- No witness of the original relation C is required at a cut.
--
-- The width after n steps is w / 2ⁿ.  Since n ≤ 2ⁿ,
--   w / 2ⁿ ≤ (n / 2ⁿ) · η ≤ η.
-- The comparison 2ⁿ ≥ n + 1 in the handoff is the same estimate one step
-- coarser; n ≤ 2ⁿ already gives the inequality.  The result is a relative
-- bound s' and an endpoint u' with s' ≤ u' ≤ s' + η.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Rational.Base using (ℚ)

module Algebra.CostAnswerBisect {c ℓ p}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (D : CommutativeMonoid.Carrier M)
  (L : ℚ)
  where

open import Algebra.CostAnswerBound M R D L using (A; F; B)
open import Algebra.CostAnswerSplit M R D L using (fixed-split)
open import Algebra.CostContinuation A using (J)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-+)
open import Arithmetic.RationalArchimedean using (ℚ-arch)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; z≤n; s≤s)
open import Data.Nat.Base using () renaming (_+_ to _ℕ+_)
open import Data.Nat.Properties
  using (m≤m+n)
  renaming (≤-refl to nat-≤-refl; ≤-trans to nat≤-trans; ≤-reflexive to nat≤-reflexive
           ; +-identityʳ to nat-idʳ; +-monoˡ-≤ to nat-monoˡ)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base
  using (_+_; _*_; -_; 0ℚ; 1ℚ; ½; Positive; NonNegative; nonNegative; positive; _≤_; _<_)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; +-mono-≤; +-monoˡ-<; +-identityʳ
        ; +-inverseʳ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-identityˡ
        ; nonNegative⁻¹; <⇒≤; positive⁻¹; pos*pos⇒pos; _<?_; ≮⇒≥)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
  renaming (sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary.Decidable.Core using (yes; no)

open CommutativeMonoid M using (Carrier)

halfPow : ℕ → ℚ
halfPow zero = 1ℚ
halfPow (suc n) = ½ * halfPow n

-- Relative bound and F upper endpoint at most η apart.
record Tight (a : Carrier) (η : ℚ) : Set p where
  constructor tight
  field
    s u : ℚ
    b : B a s
    hu : F a u
    s≤u : s ≤ u
    within : u ≤ s + η

open Tight

mid : ℚ → ℚ → ℚ
mid s u = ½ * s + ½ * u

-- 2ⁿ, by doubling.  This is the iteration used in the width estimate.
pow2 : ℕ → ℕ
pow2 zero = 1
pow2 (suc n) = pow2 n ℕ+ pow2 n

pow2≥1 : ∀ n → 1 ℕ.≤ pow2 n
pow2≥1 zero = nat-≤-refl
pow2≥1 (suc n) = nat≤-trans (pow2≥1 n) (m≤m+n (pow2 n) (pow2 n))

pow2-suc : ∀ n → pow2 (suc n) ≡ pow2 n ℕ+ pow2 n
pow2-suc n = refl

n≤pow2 : ∀ n → n ℕ.≤ pow2 n
n≤pow2 zero = z≤n
n≤pow2 (suc n) =
  nat≤-trans (s≤s (n≤pow2 n))
    (nat≤-trans (nat≤-reflexive (one+ (pow2 n)))
      (nat≤-trans (nat-monoˡ (pow2 n) (pow2≥1 n))
               (nat≤-reflexive (≡-sym (pow2-suc n)))))
  where
    one+ : ∀ m → suc m ≡ 1 ℕ+ m
    one+ m = refl

0≤nq : ∀ k → 0ℚ ≤ ℕ→ℚ k
0≤nq zero = ≤-refl
0≤nq (suc k) =
  ≤-trans (≤-reflexive (≡-sym (+-identityˡ 0ℚ)))
          (+-mono-≤ (nonNegative⁻¹ 1ℚ) (0≤nq k))
  where open import Data.Rational.Properties using (+-identityˡ)

monoQ : ∀ {a b} → a ℕ.≤ b → ℕ→ℚ a ≤ ℕ→ℚ b
monoQ {b = b} z≤n = nonNegative⁻¹ (ℕ→ℚ b) {{nonNegative (0≤nq b)}}
monoQ (s≤s le) = +-mono-≤ (≤-refl {1ℚ}) (monoQ le)

half⁺ : ∀ n → Positive (halfPow n)
half⁺ zero = _
half⁺ (suc n) = pos*pos⇒pos ½ (halfPow n) {{half⁺ n}}

half≥0 : ∀ n → 0ℚ ≤ halfPow n
half≥0 n = <⇒≤ (positive⁻¹ (halfPow n) {{half⁺ n}})

half-pow2 : ∀ n → halfPow n * ℕ→ℚ (pow2 n) ≡ 1ℚ
half-pow2 zero = *-identityˡ 1ℚ
half-pow2 (suc n) =
  ≡-trans (cong (halfPow (suc n) *_) (≡-trans (cong ℕ→ℚ (pow2-suc n)) (ℕ→ℚ-+ (pow2 n) (pow2 n))))
          (≡-trans (eq (halfPow n) (ℕ→ℚ (pow2 n))) (half-pow2 n))
  where
    eq : ∀ h q → (½ * h) * (q + q) ≡ h * q
    eq = solve-∀

-- (1/2)ⁿ · n ≤ 1.
half-n : ∀ n → halfPow n * ℕ→ℚ n ≤ 1ℚ
half-n n =
  ≤-trans (*-monoˡ-≤-nonNeg (halfPow n) {{nonNegative (half≥0 n)}} (monoQ (n≤pow2 n)))
          (≤-reflexive (half-pow2 n))

id0 : ∀ s → s ≡ ½ * s + ½ * s
id0 = solve-∀

0≤½ : 0ℚ ≤ ½
0≤½ = nonNegative⁻¹ ½

s≤mid : ∀ {s u} → s ≤ u → s ≤ mid s u
s≤mid {s} {u} s≤u =
  ≤-trans (≤-reflexive (id0 s))
          (+-mono-≤ (≤-refl {½ * s}) (*-monoˡ-≤-nonNeg ½ {{nonNegative 0≤½}} s≤u))

mid≤u : ∀ {s u} → s ≤ u → mid s u ≤ u
mid≤u {s} {u} s≤u =
  ≤-trans (+-mono-≤ (*-monoˡ-≤-nonNeg ½ {{nonNegative 0≤½}} s≤u) (≤-refl {½ * u}))
          (≤-reflexive (≡-sym (id0 u)))

low≡ : ∀ s u → (½ * s + ½ * u) + - s ≡ ½ * (u + - s)
low≡ = solve-∀

up≡ : ∀ s u → u + - (½ * s + ½ * u) ≡ ½ * (u + - s)
up≡ = solve-∀

assoc½ : ∀ h w → (½ * h) * w ≡ h * (½ * w)
assoc½ = solve-∀

0<gap : ∀ {s u} → s < u → 0ℚ < u + - s
0<gap {s} {u} s<u = subst (_< u + - s) (+-inverseʳ s) (+-monoˡ-< (- s) s<u)

record Cut (a : Carrier) (n : ℕ) (s u : ℚ) : Set p where
  constructor mk
  field
    s' u' : ℚ
    b' : B a s'
    hu' : F a u'
    lo : s ≤ s'
    hi : u' ≤ u
    ord : s' ≤ u'
    wd : u' + - s' ≤ halfPow n * (u + - s)

open Cut

steps : ∀ {a} n s u → B a s → F a u → s ≤ u → J (Cut a n s u)
steps zero s u b hu s≤u k =
  k (mk s u b hu ≤-refl ≤-refl s≤u
       (≤-reflexive (eq (u + - s))))
  where
    eq : ∀ w → w ≡ 1ℚ * w
    eq = solve-∀
steps {a} (suc n) s u b hu s≤u k =
  fixed-split {a} {mid s u} (λ where
    (inj₁ hm) →
      steps n s (mid s u) b hm (s≤mid s≤u) (λ c →
        k (mk (s' c) (u' c) (b' c) (hu' c) (lo c)
             (≤-trans (hi c) (mid≤u s≤u)) (ord c)
             (≤-trans (wd c) (≤-reflexive
                (≡-trans (cong (halfPow n *_) (low≡ s u))
                         (≡-sym (assoc½ (halfPow n) (u + - s))))))))
    (inj₂ low) →
      steps n (mid s u) u (low) hu (mid≤u s≤u) (λ c →
        k (mk (s' c) (u' c) (b' c) (hu' c)
             (≤-trans (s≤mid s≤u) (lo c)) (hi c) (ord c)
             (≤-trans (wd c) (≤-reflexive
                (≡-trans (cong (halfPow n *_) (up≡ s u))
                         (≡-sym (assoc½ (halfPow n) (u + - s)))))))))

pack : ∀ {a s u η n} → Cut a n s u → halfPow n * (u + - s) ≤ η → Tight a η
pack {η = η} c le = tight (s' c) (u' c) (b' c) (hu' c) (ord c) u≤
  where
    re : ∀ x y → x ≡ (x + - y) + y
    re = solve-∀
    comm : ∀ x y → x + y ≡ y + x
    comm = solve-∀
    u≤ : u' c ≤ s' c + η
    u≤ = ≤-trans (≤-reflexive (re (u' c) (s' c)))
           (≤-trans (+-mono-≤ (≤-trans (wd c) le) (≤-refl {s' c}))
                    (≤-reflexive (comm η (s' c))))

shrink≤ : ∀ {w η} n → 0ℚ ≤ η → w ≤ ℕ→ℚ n * η → halfPow n * w ≤ η
shrink≤ {w} {η} n 0≤η w≤ =
  ≤-trans (*-monoˡ-≤-nonNeg (halfPow n) {{nonNegative (half≥0 n)}} w≤)
    (≤-trans (≤-reflexive (re (halfPow n) (ℕ→ℚ n) η))
      (≤-trans (*-monoʳ-≤-nonNeg η {{nonNegative 0≤η}} (half-n n))
               (≤-reflexive (*-identityˡ η))))
  where
    re : ∀ h q e → h * (q * e) ≡ (h * q) * e
    re = solve-∀

zero-width : ∀ {s u η} → u ≤ s → .{{_ : Positive η}} → u ≤ s + η
zero-width {s} {η = η} u≤s =
  ≤-trans (≤-trans u≤s (≤-reflexive (≡-sym (+-identityʳ s))))
          (+-mono-≤ (≤-refl {s}) (nonNegative⁻¹ η {{pos⇒nonNeg η}}))
  where open import Data.Rational.Properties using (pos⇒nonNeg)

-- Bisect until the gap is at most η.
bisect : ∀ {a s u η} .{{_ : Positive η}} → B a s → F a u → J (Tight a η)
bisect {a} {s} {u} {η} b hu k with u <? s
... | yes u<s = b u u<s hu
... | no ¬u<s with s <? u
...   | no ¬s<u = k (tight s u b hu s≤u′ (zero-width u≤s))
    where
      s≤u′ : s ≤ u
      s≤u′ = ≮⇒≥ ¬u<s
      u≤s : u ≤ s
      u≤s = ≮⇒≥ ¬s<u
...   | yes s<u =
    steps n s u b hu (≮⇒≥ ¬u<s) (λ c → k (pack c (shrink≤ n 0≤η arch≤)))
    where
      w : ℚ
      w = u + - s
      0<w : 0ℚ < w
      0<w = 0<gap s<u
      arch = ℚ-arch η w (positive⁻¹ η)
      n : ℕ
      n = suc (proj₁ arch)
      arch≤ : w ≤ ℕ→ℚ n * η
      arch≤ = proj₂ arch
      0≤η : 0ℚ ≤ η
      0≤η = <⇒≤ (positive⁻¹ η)

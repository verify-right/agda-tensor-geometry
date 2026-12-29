{-# OPTIONS --safe --without-K #-}
-- Witnesses, relative cancellation, and one saturation step.
--
-- A witness for x at price r, relative to the fixed class D, is a count n,
-- a rational s with CostAnswerBound.B D s, and a continuation cost of
-- x ∙ Dⁿ at r + n · s.  Adding k further copies priced at an available
-- u ≤ s' + wd, with s ≤ s', raises the offset by k · wd.  The count
-- identity is CostPSaturation.npow-add.  The inequality is the one in
-- CostPSaturation.sync; the stored bound is B rather than an order lower
-- bound.
--
-- F' x r = ∀ δ > 0. J (W x (r + δ)) has the same join as H,
-- join h δ k = h (λ p → p δ k).  A base bound B D σ persists to F': a
-- witness of D below σ normalises by the root law of the continuation
-- cost, and the normalised price still lies strictly below σ or below the
-- witness bound.  The same σ cancels in F'.  One extra copy is stored at
-- s ⊔ σ, which is again a B bound, and the price comparison is the
-- inequality of CostPSaturation.pinned-new.  It does not require
-- σ ≤ u for every cost u.
--
-- J is Algebra.CostContinuation at CostContinuationLower.A (Moggi,
-- Notions of computation and monads, Information and Computation 93
-- (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Rational.Base using (ℚ)

module Algebra.CostAnswerSync {c ℓ p}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (D : CommutativeMonoid.Carrier M)
  (L : ℚ)
  where

open import Algebra.CostAnswerBound M R D L using (A; F; B; join; from-A)
open import Algebra.CostContinuation A using (J; escape)
open import Algebra.CostContinuationRel M R A using (continuation)
open import Algebra.CostPSaturation M R using (npow; npow-add; x≤x⊔y; x≤y⊔x)
open import Algebra.CostSaturation using (natQ; rep)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base
  using (_+_; _*_; -_; _⊔_; 0ℚ; 1ℚ; ½; Positive; NonNegative; nonNegative; positive; _≤_; _<_; 1/_)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-mono-<-≤; +-monoʳ-<; +-identityʳ
        ; +-inverseʳ; *-monoˡ-≤-nonNeg; *-monoʳ-<-pos; *-assoc; *-identityˡ; *-inverseʳ
        ; ≤-total; p≤q⇒p⊔q≡q; p≥q⇒p⊔q≡p; nonNegative⁻¹; pos⇒nonNeg
        ; pos⇒nonZero; pos+nonNeg⇒pos; positive⁻¹; <⇒≤; _<?_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
  renaming (sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary.Decidable.Core using (yes; no)

open CommutativeMonoid M using (Carrier; _∙_; _≈_; ε; sym; trans; ∙-cong; assoc; identityʳ)
  renaming (refl to ≈-refl)
open CostRelation continuation using () renaming (cong to F-cong; up to F-up; add to F-add; root to F-root)

nq : ℕ → ℚ
nq = natQ M

-- B is closed under binary maxima.
B-⊔ : ∀ {a x y} → B a x → B a y → B a (x ⊔ y)
B-⊔ {a} {x} {y} bx by r r< h with ≤-total x y
... | inj₁ x≤y = by r (subst (r <_) (p≤q⇒p⊔q≡q x≤y) r<) h
... | inj₂ y≤x = bx r (subst (r <_) (p≥q⇒p⊔q≡p y≤x) r<) h

record W (x : Carrier) (r : ℚ) : Set p where
  constructor wit
  field
    n : ℕ
    s : ℚ
    b : B D s
    h : F (x ∙ npow n D) (r + nq n * s)

open W

private
  nq-nn : ∀ n → 0ℚ ≤ nq n
  nq-nn zero = ≤-refl
  nq-nn (suc n) =
    ≤-trans (≤-reflexive (≡-sym (+-identityˡ 0ℚ)))
            (+-mono-≤ (nonNegative⁻¹ 1ℚ) (nq-nn n))
    where open import Data.Rational.Properties using (+-identityˡ)

  suc-mul : ∀ q u → (1ℚ + q) * u ≡ u + q * u
  suc-mul = solve-∀

  zero-mul : ∀ u → 0ℚ ≡ 0ℚ * u
  zero-mul = solve-∀

F-npow : ∀ {x u} k → F x u → F (npow k x) (nq k * u)
F-npow {x} {u} zero hx = F-up {ε} {0ℚ} {0ℚ * u} (CostRelation.unit continuation) (≤-reflexive (zero-mul u))
F-npow {x} {u} (suc k) hx =
  F-up {x ∙ npow k x} {u + nq k * u} {nq (suc k) * u}
    (F-add {x} {npow k x} {u} {nq k * u} hx (F-npow k hx))
    (≤-reflexive (≡-sym (suc-mul (nq k) u)))

private
  sync-ineq : ∀ r n k s s' u wd → s ≤ s' → u ≤ s' + wd →
    (r + nq n * s) + nq k * u ≤ (r + nq k * wd) + nq (n ℕ.+ k) * s'
  sync-ineq r n k s s' u wd s≤ u≤ =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {r}) (*-monoˡ-≤-nonNeg (nq n) {{nonNegative (nq-nn n)}} s≤))
                      (*-monoˡ-≤-nonNeg (nq k) {{nonNegative (nq-nn k)}} u≤))
            (≤-reflexive (≡-trans (eq r (nq n) (nq k) s' wd)
              (cong (λ z → (r + nq k * wd) + z * s') (≡-sym (add n k)))))
    where
      eq : ∀ r qn qk s' wd → (r + qn * s') + qk * (s' + wd) ≡ (r + qk * wd) + (qn + qk) * s'
      eq = solve-∀
      add : ∀ m k → nq (m ℕ.+ k) ≡ nq m + nq k
      add zero k = ≡-sym (+-identityˡ (nq k))
        where open import Data.Rational.Properties using (+-identityˡ)
      add (suc m) k = ≡-trans (cong (1ℚ +_) (add m k)) (≡-sym (+-assoc 1ℚ (nq m) (nq k)))
        where open import Data.Rational.Properties using (+-assoc)

-- Add k copies of D, each at an available price u ≤ s' + wd.
sync : ∀ {x r} (w : W x r) k {s' u wd} → B D s' → s w ≤ s' →
       F D u → u ≤ s' + wd → W x (r + nq k * wd)
sync {x} {r} w k {s'} {u} {wd} b' s≤ hu u≤ =
  wit (n w ℕ.+ k) s' b'
    (F-up {x ∙ npow (n w ℕ.+ k) D}
          {(r + nq (n w) * s w) + nq k * u}
          {(r + nq k * wd) + nq (n w ℕ.+ k) * s'}
      (F-cong {(x ∙ npow (n w) D) ∙ npow k D} {x ∙ npow (n w ℕ.+ k) D}
         {(r + nq (n w) * s w) + nq k * u}
         (trans (assoc x _ _) (∙-cong ≈-refl (sym (npow-add (n w) k D))))
         (F-add {x ∙ npow (n w) D} {npow k D} {r + nq (n w) * s w} {nq k * u}
            (h w) (F-npow {D} {u} k hu)))
      (sync-ineq r (n w) k (s w) s' u wd s≤ u≤))

-- Slack-indexed witnesses.  join is the formula of CostAnswerBound.join.
F' : Carrier → ℚ → Set _
F' x r = ∀ δ .{{_ : Positive δ}} → J (W x (r + δ))

join' : ∀ {x r} → J (F' x r) → F' x r
join' h δ k = h (λ p → p δ k)

from-A' : ∀ {x r} → A → F' x r
from-A' {x} {r} a = join' {x} {r} (escape {X = F' x r} a)

-- A base cost is a witness with zero copies of D, at the given bound.
F⇒F' : ∀ {x r s0} → B D s0 → F x r → F' x r
F⇒F' {x} {r} {s0} b0 hx δ k =
  k (wit 0 s0 b0
       (F-cong {x} {x ∙ ε} {(r + δ) + 0ℚ * s0} (sym (identityʳ x))
          (F-up {x} {r} {(r + δ) + 0ℚ * s0} hx
             (≤-trans (slack r δ) (≤-reflexive (≡-sym (zero-term (r + δ) s0)))))))
    where
      slack : ∀ r e .{{_ : Positive e}} → r ≤ r + e
      slack r e = ≤-trans (≤-reflexive (≡-sym (+-identityʳ r)))
                          (+-mono-≤ (≤-refl {r}) (nonNegative⁻¹ e {{pos⇒nonNeg e}}))
      zero-term : ∀ q s → q + 0ℚ * s ≡ q
      zero-term = solve-∀

private
  nq≥0 : ∀ n → 0ℚ ≤ nq n
  nq≥0 zero = ≤-refl
  nq≥0 (suc n) =
    ≤-trans (≤-reflexive (≡-sym (+-identityˡ 0ℚ)))
            (+-mono-≤ (nonNegative⁻¹ 1ℚ) (nq≥0 n))
    where open import Data.Rational.Properties using (+-identityˡ)

  rep-npow : ∀ m x → rep M m x ≈ npow (suc m) x
  rep-npow zero x = sym (identityʳ x)
  rep-npow (suc m) x = ∙-cong ≈-refl (rep-npow m x)

  suc-mul′ : ∀ q u → (1ℚ + q) * u ≡ u + q * u
  suc-mul′ = solve-∀

  half-gap : ∀ u s → u < s → 0ℚ < ½ * (s + - u)
  half-gap u s u<s =
    positive⁻¹ (½ * (s + - u))
      {{pos*pos⇒pos ½ (s + - u) {{positive 0<d}}}}
    where
      open import Data.Rational.Properties using (pos*pos⇒pos; ≤-<-trans)
      0<d : 0ℚ < s + - u
      0<d = ≤-<-trans (≤-reflexive (≡-sym (+-inverseʳ u)))
                      (+-mono-<-≤ u<s (≤-refl { - u }))

  raised : ∀ u s → u < s → u + ½ * (s + - u) < s
  raised u s u<s =
    ≤-<-trans (≤-reflexive (≡-sym (+-identityʳ x)))
      (<-≤-trans (+-monoʳ-< x (half-gap u s u<s)) (≤-reflexive (dbl u s)))
    where
      open import Data.Rational.Properties using (≤-<-trans; <-≤-trans)
      x = u + ½ * (s + - u)
      dbl : ∀ u s → (u + ½ * (s + - u)) + ½ * (s + - u) ≡ s
      dbl = solve-∀

  shrink< : ∀ {c x y} .{{_ : Positive c}} → x < c * y →
            (1/_ c {{pos⇒nonZero c}}) * x < y
  shrink< {c} {x} {y} x< =
    subst ((1/_ c {{pos⇒nonZero c}} * x) <_)
          (≡-trans (≡-sym (*-assoc (1/_ c {{pos⇒nonZero c}}) c y))
            (≡-trans (cong (_* y) (*-inverseˡ c {{pos⇒nonZero c}})) (*-identityˡ y)))
          (*-monoʳ-<-pos (1/_ c {{pos⇒nonZero c}}) {{1/pos⇒pos c}} x<)
    where open import Data.Rational.Properties using (*-inverseˡ; 1/pos⇒pos)

-- A base bound of D remains a bound for F': every witness normalises by the root law.
B-persist : ∀ {σ} → B D σ → ∀ u → u < σ → F' D u → A
B-persist {σ} bσ u u<σ hu =
  hu δ {{positive (half-gap u σ u<σ)}} go
  where
    δ : ℚ
    δ = ½ * (σ + - u)
    uδ< : u + δ < σ
    uδ< = raised u σ u<σ
    go : W D (u + δ) → A
    go w = choose
      where
        open import Data.Rational.Properties using (≮⇒≥; <-trans; <-≤-trans)
        price : ℚ
        price = (u + δ) + nq (n w) * s w
        K : ℚ
        K = nq (suc (n w))
        instance pK : Positive K
        pK = pos+nonNeg⇒pos 1ℚ (nq (n w)) {{nonNegative (nq≥0 (n w))}}
        ρ : ℚ
        ρ = (1/_ K {{pos⇒nonZero K}}) * price
        Kρ : K * ρ ≡ price
        Kρ = ≡-trans (≡-sym (*-assoc K (1/_ K {{pos⇒nonZero K}}) price))
               (≡-trans (cong (_* price) (*-inverseʳ K {{pos⇒nonZero K}})) (*-identityˡ price))
        at : F D ρ
        at = F-root {D} {ρ} (n w)
               (F-up {rep M (n w) D} {price} {natQ M (suc (n w)) * ρ}
                  (F-cong {npow (suc (n w)) D} {rep M (n w) D} {price}
                     (sym (rep-npow (n w) D)) (h w))
                  (≤-reflexive (≡-sym Kρ)))
        use : ∀ t → B D t → price < K * t → A
        use t bt p< = bt ρ (shrink< {K} {price} {t} p<) at
        price<s : σ < s w → price < K * s w
        price<s σ<s =
          subst (price <_) (≡-sym (suc-mul′ (nq (n w)) (s w)))
            (+-mono-<-≤ (<-trans uδ< σ<s) (≤-refl {nq (n w) * s w}))
        price<σ : s w ≤ σ → price < K * σ
        price<σ s≤ =
          subst (price <_) (≡-sym (suc-mul′ (nq (n w)) σ))
            (<-≤-trans (+-mono-<-≤ uδ< (≤-refl {nq (n w) * s w}))
                       (+-mono-≤ (≤-refl {σ})
                         (*-monoˡ-≤-nonNeg (nq (n w)) {{nonNegative (nq≥0 (n w))}} s≤)))
        choose : A
        choose with σ <? s w
        ... | yes σ<s = use (s w) (b w) (price<s σ<s)
        ... | no ¬σ<s = use σ bσ (price<σ (≮⇒≥ ¬σ<s))

-- σ cancels in F' when it is a base bound.  The new witness stores s ⊔ σ.
cancel : ∀ {σ x r} → B D σ → F' (x ∙ D) r → F' x (r + - σ)
cancel {σ} {x} {r} bσ hx δ k = hx δ (λ w → k (step w))
  where
    step : W (x ∙ D) (r + δ) → W x ((r + - σ) + δ)
    step w =
      wit (suc (n w)) S (B-⊔ (b w) bσ)
        (F-cong {(x ∙ D) ∙ npow (n w) D} {x ∙ (D ∙ npow (n w) D)}
           {((r + - σ) + δ) + (1ℚ + K) * S}
           (assoc x D (npow (n w) D))
          (F-up {(x ∙ D) ∙ npow (n w) D}
             {(r + δ) + K * s w}
             {((r + - σ) + δ) + (1ℚ + K) * S}
             (h w) bound))
      where
        S : ℚ
        S = s w ⊔ σ
        K : ℚ
        K = nq (n w)
        e1 : ∀ t σ δ m → ((t + σ) + δ) + m ≡ ((t + δ) + m) + σ
        e1 = solve-∀
        e2 : ∀ t δ K S → ((t + δ) + K * S) + S ≡ (t + δ) + (1ℚ + K) * S
        e2 = solve-∀
        pay : ∀ r σ → r ≡ (r + - σ) + σ
        pay = solve-∀
        bound : (r + δ) + K * s w ≤ ((r + - σ) + δ) + (1ℚ + K) * S
        bound =
          ≤-trans (+-mono-≤ (≤-reflexive (cong (_+ δ) (pay r σ)))
                            (*-monoˡ-≤-nonNeg K {{nonNegative (nq≥0 (n w))}} (x≤x⊔y (s w) σ)))
            (≤-trans (≤-reflexive (e1 (r + - σ) σ δ (K * S)))
              (≤-trans (+-mono-≤ (≤-refl {((r + - σ) + δ) + K * S}) (x≤y⊔x σ (s w)))
                       (≤-reflexive (e2 (r + - σ) δ K S))))


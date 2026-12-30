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

open import Algebra.CostAnswerBisect M R D L using (bisect; Tight)
open import Algebra.CostAnswerBound M R D L using (A; F; B; join; from-A)
open import Algebra.CostContinuation A using (J; escape; return)
open import Algebra.CostContinuationRel M R A using (continuation)
open import Algebra.CostContinuationValid M R A using (J-all; Valid; valid-cont)
open import Algebra.CostPSaturation M R using (npow; npow-add; x≤x⊔y; x≤y⊔x)
open import Algebra.CostSaturation using (natQ; rep)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Fin.Base as Fin using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base
  using (_+_; _*_; -_; _⊔_; 0ℚ; 1ℚ; ½; Positive; NonNegative; nonNegative; positive; _≤_; _<_; 1/_)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-mono-<-≤; +-monoʳ-<; +-identityʳ
        ; +-inverseʳ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-monoʳ-<-pos; *-assoc
        ; *-identityˡ; *-identityʳ; *-inverseˡ; *-inverseʳ
        ; ≤-total; p≤q⇒p⊔q≡q; p≥q⇒p⊔q≡p; nonNegative⁻¹; pos⇒nonNeg
        ; pos⇒nonZero; pos+nonNeg⇒pos; pos*pos⇒pos; 1/pos⇒pos; positive⁻¹; <⇒≤; _<?_)
import Data.Nat.Properties as NP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
  renaming (sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary.Decidable.Core using (yes; no)

open CommutativeMonoid M using (Carrier; _∙_; _≈_; ε; sym; trans; ∙-cong; assoc; identityʳ; identityˡ; reflexive; commutativeSemigroup)
  renaming (refl to ≈-refl)
open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial)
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

private
  nq-add : ∀ m k → nq (m ℕ.+ k) ≡ nq m + nq k
  nq-add zero k = ≡-sym (+-identityˡ (nq k))
    where open import Data.Rational.Properties using (+-identityˡ)
  nq-add (suc m) k = ≡-trans (cong (1ℚ +_) (nq-add m k)) (≡-sym (+-assoc 1ℚ (nq m) (nq k)))
    where open import Data.Rational.Properties using (+-assoc)

  nq-mono : ∀ {n m} → n ℕ.≤ m → nq n ≤ nq m
  nq-mono {n} le with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , eq =
    subst (nq n ≤_) (≡-trans (≡-sym (nq-add n o)) (cong nq eq))
      (≤-trans (≤-reflexive (≡-sym (+-identityʳ (nq n))))
               (+-mono-≤ (≤-refl {nq n}) (nonNegative⁻¹ (nq o) {{nonNegative (nq≥0 o)}})))

  recount : ∀ {x r s n N} → n ≡ N → F (x ∙ npow n D) (r + nq n * s) →
            F (x ∙ npow N D) (r + nq N * s)
  recount {x} {r} {s} eq h = subst (λ z → F (x ∙ npow z D) (r + nq z * s)) eq h

-- Addition of witnesses uses the maximum of the two bounds and adds the counts.
wit-add : ∀ {x y r q} → W x r → W y q → W (x ∙ y) (r + q)
wit-add {x} {y} {r} {q} W V =
  wit (n W ℕ.+ n V) S (B-⊔ (b W) (b V))
    (F-up {(x ∙ y) ∙ npow (n W ℕ.+ n V) D}
          {(r + nq (n W) * s W) + (q + nq (n V) * s V)}
          {(r + q) + nq (n W ℕ.+ n V) * S}
      (F-cong {(x ∙ npow (n W) D) ∙ (y ∙ npow (n V) D)}
              {(x ∙ y) ∙ npow (n W ℕ.+ n V) D}
              {(r + nq (n W) * s W) + (q + nq (n V) * s V)}
         (trans (medial x (npow (n W) D) y (npow (n V) D))
                (∙-cong ≈-refl (sym (npow-add (n W) (n V) D))))
         (F-add {x ∙ npow (n W) D} {y ∙ npow (n V) D}
                {r + nq (n W) * s W} {q + nq (n V) * s V} (h W) (h V)))
      ineq)
  where
    S = s W ⊔ s V
    ineq : (r + nq (n W) * s W) + (q + nq (n V) * s V) ≤ (r + q) + nq (n W ℕ.+ n V) * S
    ineq =
      ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {r}) (*-monoˡ-≤-nonNeg (nq (n W)) {{nonNegative (nq≥0 (n W))}} (x≤x⊔y (s W) (s V))))
                        (+-mono-≤ (≤-refl {q}) (*-monoˡ-≤-nonNeg (nq (n V)) {{nonNegative (nq≥0 (n V))}} (x≤y⊔x (s V) (s W)))))
        (≤-reflexive (≡-trans (eq r q (nq (n W)) (nq (n V)) S)
           (cong (λ z → (r + q) + z * S) (≡-sym (nq-add (n W) (n V))))))
      where eq : ∀ r q a b S → (r + a * S) + (q + b * S) ≡ (r + q) + (a + b) * S
            eq = solve-∀

-- F' adds by splitting the slack in half.  The two witnesses meet at r + q + δ.
F'-add : ∀ {x y r q} → F' x r → F' y q → F' (x ∙ y) (r + q)
F'-add {x} {y} {r} {q} hx hy δ k =
  hx (½ * δ) {{pos*pos⇒pos ½ δ}} (λ w →
    hy (½ * δ) {{pos*pos⇒pos ½ δ}} (λ v →
      k (wit-up (wit-add w v) (≤-reflexive (split r q δ)))))
  where
    split : ∀ r q δ → (r + ½ * δ) + (q + ½ * δ) ≡ (r + q) + δ
    split = solve-∀
    wit-up : ∀ {x r r'} → W x r → r ≤ r' → W x r'
    wit-up {x} {r} {r'} w le =
      wit (n w) (s w) (b w)
        (F-up {x ∙ npow (n w) D} {r + nq (n w) * s w} {r' + nq (n w) * s w} (h w)
           (+-mono-≤ le (≤-refl {nq (n w) * s w})))

private
  maxℕ : ∀ {m} (f : Fin m → ℕ) → Σ ℕ (λ N → ∀ i → f i ℕ.≤ N)
  maxℕ {zero} f = 0 , λ ()
  maxℕ {suc m} f with maxℕ (λ i → f (Fin.suc i))
  ... | N' , le =
    f Fin.zero ℕ.⊔ N' , λ { Fin.zero → NP.m≤m⊔n (f Fin.zero) N'
                        ; (Fin.suc i) → NP.≤-trans (le i)
                            (subst (N' ℕ.≤_) (NP.⊔-comm N' (f Fin.zero)) (NP.m≤m⊔n N' (f Fin.zero))) }

  maxB : ∀ {m} (f : Fin m → ℚ) → (∀ i → B D (f i)) → ∀ {s0} → B D s0 →
         Σ ℚ (λ S → B D S × (s0 ≤ S) × (∀ i → f i ≤ S))
  maxB {zero} f _ {s0} b0 = s0 , b0 , ≤-refl , λ ()
  maxB {suc m} f bf {s0} b0 with maxB (λ i → f (Fin.suc i)) (λ i → bf (Fin.suc i)) b0
  ... | S' , bS' , s0≤ , le =
    f Fin.zero ⊔ S' , B-⊔ (bf Fin.zero) bS' ,
    ≤-trans s0≤ (x≤y⊔x S' (f Fin.zero)) ,
    λ { Fin.zero → x≤x⊔y (f Fin.zero) S'
      ; (Fin.suc i) → ≤-trans (le i) (x≤y⊔x S' (f Fin.zero)) }

  -- Width δ / (2(N+1)).  N copies cost at most δ/2.
  width : ℚ → ℕ → ℚ
  width δ N = (½ * δ) * (1/_ (nq (suc N)) {{pos⇒nonZero (nq (suc N))}})
    where
      instance
        posK : Positive (nq (suc N))
        posK = pos+nonNeg⇒pos 1ℚ (nq N) {{nonNegative (nq≥0 N)}}

  width-pos : ∀ δ N .{{_ : Positive δ}} → Positive (width δ N)
  width-pos δ N {{pδ}} =
    pos*pos⇒pos (½ * δ) {{pos*pos⇒pos ½ δ {{pδ}}}} inv {{1/pos⇒pos K {{posK}}}}
    where
      K = nq (suc N)
      posK : Positive K
      posK = pos+nonNeg⇒pos 1ℚ (nq N) {{nonNegative (nq≥0 N)}}
      inv = 1/_ K {{pos⇒nonZero K {{posK}}}}

  pad≤ : ∀ δ N .{{_ : Positive δ}} → nq N * width δ N ≤ ½ * δ
  pad≤ δ N =
    ≤-trans (≤-reflexive (re (nq N) (½ * δ) inv))
      (≤-trans (*-monoˡ-≤-nonNeg (½ * δ) {{nonNegative (nonNegative⁻¹ (½ * δ) {{pos⇒nonNeg (½ * δ) {{pos*pos⇒pos ½ δ}}}})}} coef)
               (≤-reflexive (*-identityʳ (½ * δ))))
    where
      K = nq (suc N)
      instance
        posK : Positive K
        posK = pos+nonNeg⇒pos 1ℚ (nq N) {{nonNegative (nq≥0 N)}}
      inv = 1/_ K {{pos⇒nonZero K}}
      re : ∀ q e i → q * (e * i) ≡ e * (q * i)
      re = solve-∀
      coef : nq N * inv ≤ 1ℚ
      coef =
        ≤-trans (*-monoʳ-≤-nonNeg inv {{pos⇒nonNeg inv {{1/pos⇒pos K}}}} n≤K)
          (≤-reflexive (*-inverseʳ K {{pos⇒nonZero K}}))
        where
          n≤K : nq N ≤ K
          n≤K = nq-mono {N} {suc N} (NP.m≤n⇒m≤1+n (NP.≤-refl {x = N}))

  slack≤ : ∀ δ N .{{_ : Positive δ}} → ½ * δ + nq N * width δ N ≤ δ
  slack≤ δ N =
    ≤-trans (+-mono-≤ (≤-refl {½ * δ}) (pad≤ δ N))
            (≤-reflexive (dbl δ))
    where
      dbl : ∀ δ → ½ * δ + ½ * δ ≡ δ
      dbl = solve-∀

  prem-ineq : ∀ ss t δ qk qN η S → qk * η ≤ qN * η →
    (((ss + t) + δ) + qk * η) + qN * S ≤ ss + (((t + δ) + qN * η) + qN * S)
  prem-ineq ss t δ qk qN η S le =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {((ss + t) + δ)}) le) (≤-refl {qN * S}))
            (≤-reflexive (eq ss t δ qN η S))
    where eq : ∀ ss t δ qN η S →
               (((ss + t) + δ) + qN * η) + qN * S ≡ ss + (((t + δ) + qN * η) + qN * S)
          eq = solve-∀

  fin-slack : ∀ r t h p b δ → h + p ≤ δ →
              r + (((t + h) + p) + b) ≤ ((r + t) + δ) + b
  fin-slack r t h p b δ le =
    ≤-trans (≤-reflexive (eq r t h p b))
            (+-mono-≤ (+-mono-≤ (≤-refl {r + t}) le) (≤-refl {b}))
    where eq : ∀ r t h p b → r + (((t + h) + p) + b) ≡ ((r + t) + (h + p)) + b
          eq = solve-∀

-- A rule valid for C is valid for F', for every translating class and offset.
-- N is at least every premise count.  Premises are taken at slack δ/2.
-- The catalyst bracket has width δ/(2(N+1)), so padding costs at most δ/2.
-- An empty rule keeps the starting bound and count 0.
rule-sync : ∀ {m x r} {ys : Fin m → Carrier} {ss : Fin m → ℚ} →
            Valid x r ys ss → ∀ {s0 u0} → B D s0 → F D u0 →
            ∀ w t → (∀ i → F' (ys i ∙ w) (ss i + t)) → F' (x ∙ w) (r + t)
rule-sync {m = zero} {x} {r} {ys} {ss} v {s0} b0 hu0 w t _ δ k =
  k (wit 0 s0 b0
       (F-cong {x ∙ w} {(x ∙ w) ∙ ε} {((r + t) + δ) + 0ℚ * s0}
          (sym (identityʳ (x ∙ w)))
          (F-up {x ∙ w} {r + (t + δ)} {((r + t) + δ) + 0ℚ * s0}
             (valid-cont {k = zero} {x = x} {r = r} {ys = ys} {ss = ss} v w (t + δ) (λ ()))
             (≤-trans (≤-reflexive (shift r t δ))
                      (≤-reflexive (≡-sym (zero-term ((r + t) + δ) s0)))))))
  where
    shift : ∀ r t δ → r + (t + δ) ≡ (r + t) + δ
    shift = solve-∀
    zero-term : ∀ q s → q + 0ℚ * s ≡ q
    zero-term = solve-∀
rule-sync {m = suc m} {x} {r} {ys} {ss} v {s0} {u0} b0 hu0 w t prem δ k =
  J-all (λ i → prem i (½ * δ) {{pos*pos⇒pos ½ δ}}) (λ Ws →
    let N , n≤ = maxℕ (λ i → n (Ws i))
        S , bS , _ , s≤S = maxB (λ i → s (Ws i)) (λ i → b (Ws i)) b0
        η = width δ N
    in bisect {a = D} {s = S} {u = u0} {η = η} {{width-pos δ N}} bS hu0
       (λ tg → close Ws N n≤ S bS s≤S η {{width-pos δ N}} (pad≤ δ N) tg))
  where
    close : (Ws : ∀ i → W (ys i ∙ w) ((ss i + t) + ½ * δ)) →
            ∀ N → (∀ i → n (Ws i) ℕ.≤ N) → ∀ S → B D S → (∀ i → s (Ws i) ≤ S) →
            ∀ η → .{{_ : Positive η}} → nq N * η ≤ ½ * δ → Tight D η → A
    close Ws N n≤ S bS s≤S η {{pη}} pad tg = k (wit N S★ b★
      (F-up {(x ∙ w) ∙ npow N D}
            {r + ((t + ½ * δ + nq N * η) + nq N * S★)}
            {((r + t) + δ) + nq N * S★}
         (F-cong {x ∙ (w ∙ npow N D)} {(x ∙ w) ∙ npow N D}
            {r + ((t + ½ * δ + nq N * η) + nq N * S★)}
            (sym (assoc x w (npow N D)))
            (valid-cont {k = suc m} {x = x} {r = r} {ys = ys} {ss = ss} v
               (w ∙ npow N D) (((t + ½ * δ) + nq N * η) + nq N * S★) go))
         (fin-slack r t (½ * δ) (nq N * η) (nq N * S★) δ
            (≤-trans (+-mono-≤ (≤-refl {½ * δ}) pad) (≤-reflexive (twoδ δ))))))
      where
        twoδ : ∀ δ → ½ * δ + ½ * δ ≡ δ
        twoδ = solve-∀
        s' = Tight.s tg
        S★ = s' ⊔ S
        b★ = B-⊔ (Tight.b tg) bS
        u≤ : Tight.u tg ≤ S★ + η
        u≤ = ≤-trans (Tight.within tg) (+-mono-≤ (x≤x⊔y s' S) (≤-refl {η}))
        go : ∀ i → F (ys i ∙ (w ∙ npow N D)) (ss i + (((t + ½ * δ) + nq N * η) + nq N * S★))
        go i with NP.m≤n⇒∃[o]m+o≡n (n≤ i)
        ... | o , eq =
          F-up {ys i ∙ (w ∙ npow N D)}
               {(((ss i + t) + ½ * δ) + nq o * η) + nq N * S★}
               {ss i + (((t + ½ * δ) + nq N * η) + nq N * S★)}
            (F-cong {(ys i ∙ w) ∙ npow N D} {ys i ∙ (w ∙ npow N D)}
               {(((ss i + t) + ½ * δ) + nq o * η) + nq N * S★}
               (assoc (ys i) w (npow N D))
               (recount {ys i ∙ w} {((ss i + t) + ½ * δ) + nq o * η} {S★} eq
                 (h (sync (Ws i) o b★
                       (≤-trans (s≤S i) (x≤y⊔x S s'))
                       (Tight.hu tg) u≤))))
            (prem-ineq (ss i) t (½ * δ) (nq o) (nq N) η S★
               (*-monoʳ-≤-nonNeg η {{pos⇒nonNeg η {{pη}}}}
                  (nq-mono (subst (o ℕ.≤_) eq (NP.m≤n+m o (n (Ws i)))))))

private
  rp : ℕ → Carrier → Carrier
  rp = rep M

  rep-∙ : ∀ k x y → rp k (x ∙ y) ≈ rp k x ∙ rp k y
  rep-∙ zero x y = ≈-refl
  rep-∙ (suc k) x y = trans (∙-cong ≈-refl (rep-∙ k x y)) (medial x y (rp k x) (rp k y))

  rep-pow : ∀ k m x → rp k (npow m x) ≈ npow (suc k ℕ.* m) x
  rep-pow zero m x = reflexive (cong (λ z → npow z x) (≡-sym (NP.+-identityʳ m)))
  rep-pow (suc k) m x = trans (∙-cong ≈-refl (rep-pow k m x)) (sym (npow-add m (suc k ℕ.* m) x))

  nq-mul : ∀ j m → nq (j ℕ.* m) ≡ nq j * nq m
  nq-mul zero m = ≡-sym (*-zeroˡ (nq m))
    where open import Data.Rational.Properties using (*-zeroˡ)
  nq-mul (suc j) m =
    ≡-trans (nq-add m (j ℕ.* m))
      (≡-trans (cong (nq m +_) (nq-mul j m)) (eq (nq j) (nq m)))
    where eq : ∀ a b → b + a * b ≡ (1ℚ + a) * b
          eq = solve-∀

  root-ineq : ∀ (K r δ qn s' A : ℚ) → A ≤ K * (½ * δ) →
    ((K * r + K * (½ * δ)) + A) + (K * qn) * s' ≤ K * ((r + δ) + qn * s')
  root-ineq K r δ qn s' A le =
    ≤-trans (+-mono-≤ (+-mono-≤ (≤-refl {K * r + K * (½ * δ)}) le) (≤-refl {(K * qn) * s'}))
            (≤-reflexive (eq K r δ qn s'))
    where eq : ∀ (K r δ qn s' : ℚ) →
               ((K * r + K * (½ * δ)) + K * (½ * δ)) + (K * qn) * s' ≡ K * ((r + δ) + qn * s')
          eq = solve-∀

-- A witness of x^(k+1) at (k+1)(r + δ/2), with catalyst count n, yields a witness
-- of x at r + δ.  The padding count is k·n, so N = (k+1)·n, and the bracket
-- width is δ/(2(N+1)).  After the root the slack is at most δ.
wit-root : ∀ {x r s0 u0} k → B D s0 → F D u0 → ∀ δ .{{_ : Positive δ}} →
           W (rp k x) (nq (suc k) * r + nq (suc k) * (½ * δ)) → J (W x (r + δ))
wit-root {x} {r} {s0} {u0} k b0 hu0 δ w0 κ =
  let n0 = n w0
      N = suc k ℕ.* n0
      η = width δ N
      K = nq (suc k)
  in bisect {a = D} {s = s w0 ⊔ s0} {u = u0} {η = η} {{width-pos δ N}}
       (B-⊔ (b w0) b0) hu0 (λ tg →
         let s' = Tight.s tg
             S★ = s' ⊔ (s w0 ⊔ s0)
             b★ = B-⊔ (Tight.b tg) (B-⊔ (b w0) b0)
             u≤ = ≤-trans (Tight.within tg) (+-mono-≤ (x≤x⊔y s' (s w0 ⊔ s0)) (≤-refl {η}))
             pad = k ℕ.* n0
             W2 : W (rp k x) ((K * r + K * (½ * δ)) + nq pad * η)
             W2 = sync w0 pad b★ (≤-trans (x≤x⊔y (s w0) s0) (x≤y⊔x (s w0 ⊔ s0) s')) (Tight.hu tg) u≤
             cost = ((K * r + K * (½ * δ)) + nq pad * η) + nq (n0 ℕ.+ pad) * S★
             one≤K : 1ℚ ≤ K
             one≤K =
               ≤-trans (≤-reflexive (≡-sym (+-identityʳ 1ℚ)))
                 (+-mono-≤ (≤-refl {1ℚ}) (nonNegative⁻¹ (nq k) {{nonNegative (nq≥0 k)}}))
             A≤ : nq pad * η ≤ K * (½ * δ)
             A≤ =
               ≤-trans
                 (≤-trans (*-monoʳ-≤-nonNeg η {{pos⇒nonNeg η {{width-pos δ N}}}}
                            (nq-mono (NP.m≤n+m pad n0)))
                          (pad≤ δ N))
                 (≤-trans (≤-reflexive (≡-sym (*-identityˡ (½ * δ))))
                   (*-monoʳ-≤-nonNeg (½ * δ)
                      {{nonNegative (nonNegative⁻¹ (½ * δ) {{pos⇒nonNeg (½ * δ) {{pos*pos⇒pos ½ δ}}}})}}
                      one≤K))
         in κ (wit n0 S★ b★
              (F-root {x ∙ npow n0 D} {(r + δ) + nq n0 * S★} k
                (F-up {rp k (x ∙ npow n0 D)} {cost} {K * ((r + δ) + nq n0 * S★)}
                  (F-cong {rp k x ∙ npow (suc k ℕ.* n0) D} {rp k (x ∙ npow n0 D)} {cost}
                    (trans (∙-cong ≈-refl (sym (rep-pow k n0 D))) (sym (rep-∙ k x (npow n0 D))))
                    (h W2))
                  (≤-trans (≤-reflexive (cong (λ z → ((K * r + K * (½ * δ)) + nq pad * η) + z * S★)
                                       (nq-mul (suc k) n0)))
                           (root-ineq K r δ (nq n0) S★ (nq pad * η) A≤))))))

-- The same root, read at F': the powered class is sampled at slack (k+1)·δ/2.
F'-root : ∀ {x r s0 u0} k → B D s0 → F D u0 →
          F' (rp k x) (nq (suc k) * r) → F' x r
F'-root {x} {r} {s0} {u0} k b0 hu0 hx δ κ =
  hx (nq (suc k) * (½ * δ))
     {{pos*pos⇒pos (nq (suc k)) {{posK}} (½ * δ) {{pos*pos⇒pos ½ δ}}}}
     (λ w → wit-root {x} {r} {s0 = s0} {u0 = u0} k b0 hu0 δ w κ)
  where
    posK : Positive (nq (suc k))
    posK = pos+nonNeg⇒pos 1ℚ (nq k) {{nonNegative (nq≥0 k)}}

-- One listed rule, together with its validity for every translating class.
record Step (m : ℕ) : Set (c ⊔ˡ ℓ ⊔ˡ p) where
  field
    x : Carrier
    r : ℚ
    ys : Fin m → Carrier
    ss : Fin m → ℚ
    ok : Valid x r ys ss

-- Pin D first.  The starting bound is retained, and each rule is synchronised
-- for every translating class.  Earlier data are returned unchanged.
pin-fold : ∀ {s0 u0} (b0 : B D s0) (hu0 : F D u0) (ρs : List (Σ ℕ Step)) →
           J (B D s0 × All (λ { (m , ρ) → ∀ w t → (∀ i → F' (Step.ys ρ i ∙ w) (Step.ss ρ i + t))
                                         → F' (Step.x ρ ∙ w) (Step.r ρ + t) }) ρs)
pin-fold {s0} {u0} b0 hu0 ρs κ = go ρs (λ vs → κ (b0 , vs))
  where
    go : ∀ ρs → J (All (λ { (m , ρ) → ∀ w t → (∀ i → F' (Step.ys ρ i ∙ w) (Step.ss ρ i + t))
                                      → F' (Step.x ρ ∙ w) (Step.r ρ + t) }) ρs)
    go [] κ' = κ' []
    go ((m , ρ) ∷ ρs) κ' =
      return (rule-sync {m = m} {x = Step.x ρ} {r = Step.r ρ} {ys = Step.ys ρ} {ss = Step.ss ρ}
                (Step.ok ρ) {s0} {u0} b0 hu0)
             (λ v → go ρs (λ vs → κ' (v ∷ vs)))


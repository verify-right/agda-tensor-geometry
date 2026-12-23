{-# OPTIONS --safe --without-K #-}
-- The ratio test of a pivot step.
--
-- Given weights λᵢ ≥ 0 and coefficients cᵢ, move along the direction c by
-- the largest step t that keeps every λᵢ − t cᵢ nonnegative. `ratio`:
-- either every cᵢ ≤ 0 (no step bound), or some t ≥ 0 gives
-- λᵢ − t cᵢ ≥ 0 for all i and = 0 for some i. The step is the least
-- ratio λᵢ/cᵢ over the cᵢ > 0, found by induction on the list.
-- Used for the support reduction in Carathéodory's theorem.
module Arithmetic.RatioTest where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; positive; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (yes; no)

-- Weight and coefficient.
Wc : Set
Wc = ℚ × ℚ

-- The weight after a step t.
step : ℚ → Wc → ℚ
step t (w , c) = w - t * c

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  0≤sub : ∀ {a b} → b ≤ a → 0ℚ ≤ a - b
  0≤sub {a} {b} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ b))) (Q.+-monoˡ-≤ (- b) h)

  -- c ≤ 0 and t ≥ 0 keep a nonnegative weight nonnegative
  keep-nonpos : ∀ {w c t} → 0ℚ ≤ w → c ≤ 0ℚ → 0ℚ ≤ t → 0ℚ ≤ step t (w , c)
  keep-nonpos {w} {c} {t} 0≤w c≤0 0≤t =
    Q.≤-trans (nn+ 0≤w (nn* 0≤t (Q.≤-trans (Q.≤-reflexive (sym neg0)) (Q.neg-antimono-≤ c≤0))))
      (Q.≤-reflexive (go w c t))
    where
    neg0 : - 0ℚ ≡ 0ℚ
    neg0 = refl
    go : ∀ w c t → w + t * (- c) ≡ w - t * c
    go = solve-∀

  -- lowering the step keeps nonnegativity
  lower : ∀ {w c t t′} → 0ℚ ≤ w → 0ℚ ≤ step t′ (w , c) → 0ℚ ≤ t → t ≤ t′ → 0ℚ ≤ step t (w , c)
  lower {w} {c} {t} {t′} 0≤w ok 0≤t t≤t′ with Q.≤-total c 0ℚ
  ... | inj₁ c≤0 = keep-nonpos 0≤w c≤0 0≤t
  ... | inj₂ 0≤c = Q.≤-trans (nn+ ok (nn* (0≤sub t≤t′) 0≤c)) (Q.≤-reflexive (go w c t t′))
    where
    go : ∀ w c t t′ → (w - t′ * c) + (t′ - t) * c ≡ w - t * c
    go = solve-∀

  -- the cut step w/c for c > 0
  cut : ∀ w c → 0ℚ ≤ w → 0ℚ < c → Σ ℚ λ t → 0ℚ ≤ t × t * c ≡ w
  cut w c 0≤w 0<c = t , nn* 0≤w 0≤r , id′
    where
    nz = Q.pos⇒nonZero c {{positive 0<c}}
    r = (1/ c) {{nz}}
    0≤r : 0ℚ ≤ r
    0≤r = Q.nonNegative⁻¹ r {{Q.pos⇒nonNeg r {{Q.1/pos⇒pos c {{positive 0<c}}}}}}
    t = w * r
    id′ : t * c ≡ w
    id′ = trans (Q.*-assoc w r c) (trans (cong (w *_) (Q.*-inverseˡ c {{nz}})) (Q.*-identityʳ w))

  zero-at-cut : ∀ {w c t} → t * c ≡ w → step t (w , c) ≡ 0ℚ
  zero-at-cut {w} {c} {t} e = trans (cong (λ s → w - s) e) (Q.+-inverseʳ w)

ratio : ∀ L → All (λ p → 0ℚ ≤ proj₁ p) L →
  All (λ p → proj₂ p ≤ 0ℚ) L ⊎
  Σ ℚ λ t → 0ℚ ≤ t × All (λ p → 0ℚ ≤ step t p) L × Any (λ p → step t p ≡ 0ℚ) L
ratio [] [] = inj₁ []
ratio ((w , c) ∷ L) (0≤w ∷ 0≤ws) with ratio L 0≤ws
ratio ((w , c) ∷ L) (0≤w ∷ 0≤ws) | inj₁ neg with c Q.≤? 0ℚ
... | yes c≤0 = inj₁ (c≤0 ∷ neg)
... | no ¬c≤0 with cut w c 0≤w (Q.≰⇒> ¬c≤0)
...   | t , 0≤t , e = inj₂ (t , 0≤t , Q.≤-reflexive (sym (zero-at-cut {w} {c} {t} e)) ∷ all-nonpos L neg 0≤ws , here (zero-at-cut {w} {c} {t} e))
  where
  all-nonpos : ∀ L → All (λ p → proj₂ p ≤ 0ℚ) L → All (λ p → 0ℚ ≤ proj₁ p) L → All (λ p → 0ℚ ≤ step t p) L
  all-nonpos [] [] [] = []
  all-nonpos ((w′ , c′) ∷ L) (c′≤0 ∷ ns) (0≤w′ ∷ ws) = keep-nonpos 0≤w′ c′≤0 0≤t ∷ all-nonpos L ns ws
ratio ((w , c) ∷ L) (0≤w ∷ 0≤ws) | inj₂ (t′ , 0≤t′ , ok , zero) with 0ℚ Q.≤? step t′ (w , c)
... | yes 0≤s = inj₂ (t′ , 0≤t′ , 0≤s ∷ ok , there zero)
... | no ¬0≤s = inj₂ (t , 0≤t , Q.≤-reflexive (sym (zero-at-cut {w} {c} {t} e)) ∷ all-lower L ok 0≤ws , here (zero-at-cut {w} {c} {t} e))
  where
  -- the weight goes negative at t′, so c > 0
  0<c : 0ℚ < c
  0<c with c Q.≤? 0ℚ
  ... | yes c≤0 = ⊥-elim (¬0≤s (keep-nonpos 0≤w c≤0 0≤t′))
  ... | no ¬c≤0 = Q.≰⇒> ¬c≤0
  cut-res = cut w c 0≤w 0<c
  t = proj₁ cut-res
  0≤t = proj₁ (proj₂ cut-res)
  e : t * c ≡ w
  e = proj₂ (proj₂ cut-res)
  w≤t′c : w ≤ t′ * c
  w≤t′c = Q.≤-trans (Q.≤-reflexive (sym (back w (t′ * c))))
            (Q.≤-trans (Q.+-monoˡ-≤ (t′ * c) (Q.<⇒≤ (Q.≰⇒> ¬0≤s))) (Q.≤-reflexive (Q.+-identityˡ (t′ * c))))
    where
    back : ∀ w x → (w - x) + x ≡ w
    back = solve-∀
  t≤t′ : t ≤ t′
  t≤t′ = Q.*-cancelʳ-≤-pos c {{positive 0<c}} (Q.≤-trans (Q.≤-reflexive e) w≤t′c)
  all-lower : ∀ L → All (λ p → 0ℚ ≤ step t′ p) L → All (λ p → 0ℚ ≤ proj₁ p) L → All (λ p → 0ℚ ≤ step t p) L
  all-lower [] [] [] = []
  all-lower (p ∷ L) (ok ∷ oks) (0≤w′ ∷ ws) = lower 0≤w′ ok 0≤t t≤t′ ∷ all-lower L oks ws

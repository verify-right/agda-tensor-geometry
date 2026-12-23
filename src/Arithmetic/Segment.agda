{-# OPTIONS --safe --without-K #-}
-- Segments in the rational plane: membership, collinearity, the converse
-- betweenness test, and the closest point of a segment to a given point.
--
--   Seg a b p   :  p = a + t (b − a) for some 0 ≤ t ≤ 1.
--
--   * `seg-orient`       Seg a b p ⇒ orient a b p = 0.
--   * `seg-dot`          Seg a b p ⇒ 0 ≤ (p−a)·(b−a) ≤ ‖b−a‖².
--   * `between`          if a ≠ b (‖b−a‖² > 0), orient a b p = 0 and
--                        0 ≤ (p−a)·(b−a) ≤ ‖b−a‖², then Seg a b p, with
--                        t = (p−a)·(b−a) / ‖b−a‖².
--   * `seg?`             Seg a b p is decidable.
--   * `closest`          a point y of Seg a b with (x−y)·(q−y) ≤ 0 for every
--                        q in Seg a b; then ‖x−q‖² ≥ ‖x−y‖² (`closest-min`).
-- No square roots occur: the parameter is a rational quotient.
module Arithmetic.Segment where

open import Arithmetic.CauchySchwarz using (square-zero)
open import Arithmetic.ConvexSplit using (Point; add; diff; scale)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.EuclidNewton using (square-nonneg)
open import Arithmetic.Orientation
open import Arithmetic.ProjectionChain using (cross)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; positive; nonNegative; nonPositive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)

Seg : Point → Point → Point → Set
Seg a b p = Σ ℚ λ t → 0ℚ ≤ t × t ≤ 1ℚ × p ≡ add a (scale t (diff b a))

private
  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  0≤1 : 0ℚ ≤ 1ℚ
  0≤1 = Q.nonNegative⁻¹ 1ℚ

seg-left : ∀ a b → Seg a b a
seg-left (a₁ , a₂) (b₁ , b₂) = 0ℚ , Q.≤-refl , 0≤1 , cong₂ _,_ (sym (go a₁ b₁)) (sym (go a₂ b₂))
  where
  go : ∀ a b → a + 0ℚ * (b - a) ≡ a
  go = solve-∀
  
seg-right : ∀ a b → Seg a b b
seg-right (a₁ , a₂) (b₁ , b₂) = 1ℚ , 0≤1 , Q.≤-refl , cong₂ _,_ (sym (go a₁ b₁)) (sym (go a₂ b₂))
  where
  go : ∀ a b → a + 1ℚ * (b - a) ≡ b
  go = solve-∀

------------------------------------------------------------------------
-- Collinearity and projection bounds

seg-orient : ∀ {a b p} → Seg a b p → orient a b p ≡ 0ℚ
seg-orient {a₁ , a₂} {b₁ , b₂} (t , _ , _ , refl) = go a₁ a₂ b₁ b₂ t
  where
  go : ∀ a₁ a₂ b₁ b₂ t →
    (b₁ - a₁) * ((a₂ + t * (b₂ - a₂)) - a₂) - (b₂ - a₂) * ((a₁ + t * (b₁ - a₁)) - a₁) ≡ 0ℚ
  go = solve-∀

-- (p − a)·(b − a) = t ‖b − a‖² along a segment.
seg-dot-param : ∀ a b t → dot (diff (add a (scale t (diff b a))) a) (diff b a) ≡ t * norm² (diff b a)
seg-dot-param (a₁ , a₂) (b₁ , b₂) t = go a₁ a₂ b₁ b₂ t
  where
  go : ∀ a₁ a₂ b₁ b₂ t →
    ((a₁ + t * (b₁ - a₁)) - a₁) * (b₁ - a₁) + ((a₂ + t * (b₂ - a₂)) - a₂) * (b₂ - a₂)
    ≡ t * ((b₁ - a₁) * (b₁ - a₁) + (b₂ - a₂) * (b₂ - a₂))
  go = solve-∀

norm²-nonneg : ∀ v → 0ℚ ≤ norm² v
norm²-nonneg (x , y) = nn+ (square-nonneg x) (square-nonneg y)

seg-dot : ∀ {a b p} → Seg a b p →
  0ℚ ≤ dot (diff p a) (diff b a) × dot (diff p a) (diff b a) ≤ norm² (diff b a)
seg-dot {a} {b} (t , 0≤t , t≤1 , refl) =
  Q.≤-trans (nn* 0≤t n≥0) (Q.≤-reflexive (sym eq)) ,
  Q.≤-trans (Q.≤-reflexive eq)
    (Q.≤-trans (Q.≤-reflexive (Q.*-comm t (norm² (diff b a))))
      (Q.≤-trans (Q.*-monoˡ-≤-nonNeg (norm² (diff b a)) {{nonNegative n≥0}} t≤1)
                 (Q.≤-reflexive (Q.*-identityʳ _))))
  where
  n≥0 = norm²-nonneg (diff b a)
  eq = seg-dot-param a b t

-- A vector is zero, or has positive squared norm.
zero-or-pos : ∀ v → v ≡ (0ℚ , 0ℚ) ⊎ 0ℚ < norm² v
zero-or-pos (x , y) with Q.<-cmp 0ℚ (norm² (x , y))
... | tri< lt _ _ = inj₂ lt
... | tri≈ _ eq _ = inj₁ (cong₂ _,_ (square-zero x (le (square-nonneg x) (square-nonneg y) eq))
                                     (square-zero y (le (square-nonneg y) (square-nonneg x) (trans eq (Q.+-comm (x * x) (y * y))))))
  where
  -- x² + y² = 0 with both nonnegative gives x² = 0
  le : ∀ {s t} → 0ℚ ≤ s → 0ℚ ≤ t → 0ℚ ≡ s + t → s ≡ 0ℚ
  le {s} {t} hs ht e = Q.≤-antisym
    (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ s))) (Q.+-monoʳ-≤ s ht)) (Q.≤-reflexive (sym e))) hs
... | tri> _ _ gt = ⊥-elim (Q.≤⇒≯ (norm²-nonneg (x , y)) gt)

------------------------------------------------------------------------
-- Betweenness: the converse of seg-orient and seg-dot

private
  -- Cramer-type identity: with u = b − a, w = p − a, N = ‖u‖², d = u·w and
  -- C = cross u w:  a + (d r) u = p + (rN − 1) w + r u₂' C.
  line-ident : ∀ a₁ b₁ p₁ a₂ b₂ p₂ r →
    a₁ + (((p₁ - a₁) * (b₁ - a₁) + (p₂ - a₂) * (b₂ - a₂)) * r) * (b₁ - a₁)
    ≡ p₁ + (r * ((b₁ - a₁) * (b₁ - a₁) + (b₂ - a₂) * (b₂ - a₂)) - 1ℚ) * (p₁ - a₁)
         + r * (b₂ - a₂) * ((b₁ - a₁) * (p₂ - a₂) - (b₂ - a₂) * (p₁ - a₁))
  line-ident = solve-∀

  line-ident′ : ∀ a₁ b₁ p₁ a₂ b₂ p₂ r →
    a₂ + (((p₁ - a₁) * (b₁ - a₁) + (p₂ - a₂) * (b₂ - a₂)) * r) * (b₂ - a₂)
    ≡ p₂ + (r * ((b₁ - a₁) * (b₁ - a₁) + (b₂ - a₂) * (b₂ - a₂)) - 1ℚ) * (p₂ - a₂)
         - r * (b₁ - a₁) * ((b₁ - a₁) * (p₂ - a₂) - (b₂ - a₂) * (p₁ - a₁))
  line-ident′ = solve-∀

  collapse : ∀ p a X Y u r → X ≡ 1ℚ → Y ≡ 0ℚ → p + (X - 1ℚ) * (p - a) + r * u * Y ≡ p
  collapse p a .1ℚ .0ℚ u r refl refl = go p a u r
    where
    go : ∀ p a u r → p + (1ℚ - 1ℚ) * (p - a) + r * u * 0ℚ ≡ p
    go = solve-∀

  collapse′ : ∀ p a X Y u r → X ≡ 1ℚ → Y ≡ 0ℚ → p + (X - 1ℚ) * (p - a) - r * u * Y ≡ p
  collapse′ p a .1ℚ .0ℚ u r refl refl = go p a u r
    where
    go : ∀ p a u r → p + (1ℚ - 1ℚ) * (p - a) - r * u * 0ℚ ≡ p
    go = solve-∀

between : ∀ a b p → 0ℚ < norm² (diff b a) → orient a b p ≡ 0ℚ →
  0ℚ ≤ dot (diff p a) (diff b a) → dot (diff p a) (diff b a) ≤ norm² (diff b a) → Seg a b p
between (a₁ , a₂) (b₁ , b₂) (p₁ , p₂) 0<n col 0≤d d≤n =
  t , nn* 0≤d 0≤r , t≤1 , cong₂ _,_ (sym (trans (line-ident a₁ b₁ p₁ a₂ b₂ p₂ r) (collapse p₁ a₁ _ _ (b₂ - a₂) r rn col)))
                                   (sym (trans (line-ident′ a₁ b₁ p₁ a₂ b₂ p₂ r) (collapse′ p₂ a₂ _ _ (b₁ - a₁) r rn col)))
  where
  n = norm² (b₁ - a₁ , b₂ - a₂ ) 
  nz = Q.pos⇒nonZero n {{positive 0<n}}
  r = (1/ n) {{nz}}
  rn : r * n ≡ 1ℚ
  rn = Q.*-inverseˡ n {{nz}}
  0≤r : 0ℚ ≤ r
  0≤r = Q.nonNegative⁻¹ r {{Q.pos⇒nonNeg r {{Q.1/pos⇒pos n {{positive 0<n}}}}}}
  d = dot (p₁ - a₁ , p₂ - a₂) (b₁ - a₁ , b₂ - a₂)
  t = d * r
  t≤1 : t ≤ 1ℚ
  t≤1 = Q.≤-trans (Q.≤-reflexive (Q.*-comm d r))
          (Q.≤-trans (Q.*-monoˡ-≤-nonNeg r {{nonNegative 0≤r}} d≤n)
            (Q.≤-reflexive rn))

------------------------------------------------------------------------
-- Decidability

_≟ₚ_ : (p q : Point) → Dec (p ≡ q)
(p₁ , p₂) ≟ₚ (q₁ , q₂) with p₁ Q.≟ q₁ | p₂ Q.≟ q₂
... | yes e₁ | yes e₂ = yes (cong₂ _,_ e₁ e₂)
... | no ¬e₁ | _      = no (λ { refl → ¬e₁ refl })
... | _      | no ¬e₂ = no (λ { refl → ¬e₂ refl })

seg? : ∀ a b p → Dec (Seg a b p)
seg? a@(a₁ , a₂) b@(b₁ , b₂) p@(p₁ , p₂) with zero-or-pos (diff b a)
... | inj₁ b-a≡0 with p ≟ₚ a
...   | yes refl = yes (seg-left p b)
...   | no p≢a = no (λ { (t , _ , _ , eq) → p≢a (trans eq (cong (λ v → add a (scale t v)) b-a≡0 ∙ add-zero a t)) })
  where
  _∙_ = trans
  add-zero : ∀ a t → add a (scale t (0ℚ , 0ℚ)) ≡ a
  add-zero (a₁ , a₂) t = cong₂ _,_ (go a₁ t) (go a₂ t)
    where
    go : ∀ a t → a + t * 0ℚ ≡ a
    go = solve-∀
seg? a@(a₁ , a₂) b@(b₁ , b₂) p@(p₁ , p₂) | inj₂ 0<n with orient a b p Q.≟ 0ℚ | 0ℚ Q.≤? d | d Q.≤? n
  where
  d = dot (diff p a) (diff b a)
  n = norm² (diff b a)
... | yes col | yes 0≤d | yes d≤n = yes (between a b p 0<n col 0≤d d≤n)
... | no ¬col | _ | _ = no (λ s → ¬col (seg-orient {a} {b} {p} s))
... | _ | no ¬0≤d | _ = no (λ s → ¬0≤d (proj₁ (seg-dot {a} {b} {p} s)))
... | _ | _ | no ¬d≤n = no (λ s → ¬d≤n (proj₂ (seg-dot {a} {b} {p} s)))

------------------------------------------------------------------------
-- Closest point of a segment

-- y is the point of [a,b] nearest to x: every q of the segment lies in the
-- half-plane (x − y)·(q − y) ≤ 0.
Closest : Point → Point → Point → Point → Set
Closest a b x y = Seg a b y × (∀ q → Seg a b q → dot (diff x y) (diff q y) ≤ 0ℚ)

private
  np* : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  np* {a} {b} ha hb = Q.nonPositive⁻¹ (a * b) {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative ha}} b {{nonPositive hb}}}}

  -- (x − y)·(q − y) = (t − τ)(d − τ n) for y = a + τu, q = a + t u.
  foot-ident : ∀ a₁ a₂ b₁ b₂ x₁ x₂ τ t →
    (x₁ - (a₁ + τ * (b₁ - a₁))) * ((a₁ + t * (b₁ - a₁)) - (a₁ + τ * (b₁ - a₁)))
    + (x₂ - (a₂ + τ * (b₂ - a₂))) * ((a₂ + t * (b₂ - a₂)) - (a₂ + τ * (b₂ - a₂)))
    ≡ (t - τ) * (((x₁ - a₁) * (b₁ - a₁) + (x₂ - a₂) * (b₂ - a₂))
                  - τ * ((b₁ - a₁) * (b₁ - a₁) + (b₂ - a₂) * (b₂ - a₂)))
  foot-ident = solve-∀

-- The three ways the parameter of the nearest point can arise.
data Foot (d n : ℚ) : ℚ → Set where
  atLeft  : d ≤ 0ℚ → Foot d n 0ℚ
  atRight : n ≤ d → Foot d n 1ℚ
  inside  : ∀ τ → d ≡ τ * n → Foot d n τ

private
  left-sign : ∀ t d n → 0ℚ ≤ t → d ≤ 0ℚ → (t - 0ℚ) * (d - 0ℚ * n) ≤ 0ℚ
  left-sign t d n 0≤t d≤0 = Q.≤-trans (Q.≤-reflexive (go t d n)) (np* 0≤t d≤0)
    where
    go : ∀ t d n → (t - 0ℚ) * (d - 0ℚ * n) ≡ t * d
    go = solve-∀

  right-sign : ∀ t d n → t ≤ 1ℚ → n ≤ d → (t - 1ℚ) * (d - 1ℚ * n) ≤ 0ℚ
  right-sign t d n t≤1 n≤d = Q.≤-trans (Q.≤-reflexive (go t d n)) (np* 0≤dn t1≤0)
    where
    go : ∀ t d n → (t - 1ℚ) * (d - 1ℚ * n) ≡ (d + - n) * (t + - 1ℚ)
    go = solve-∀
    0≤dn : 0ℚ ≤ d + - n
    0≤dn = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ n))) (Q.+-monoˡ-≤ (- n) n≤d)
    t1≤0 : t + - 1ℚ ≤ 0ℚ
    t1≤0 = Q.≤-trans (Q.+-monoˡ-≤ (- 1ℚ) t≤1) (Q.≤-reflexive (Q.+-inverseʳ 1ℚ))

  inside-sign : ∀ t τ d n → d ≡ τ * n → (t - τ) * (d - τ * n) ≤ 0ℚ
  inside-sign t τ .(τ * n) n refl = Q.≤-reflexive (go t τ n)
    where
    go : ∀ t τ n → (t - τ) * (τ * n - τ * n) ≡ 0ℚ
    go = solve-∀

foot-closest : ∀ a b x τ → 0ℚ ≤ τ → τ ≤ 1ℚ →
  Foot (dot (diff x a) (diff b a)) (norm² (diff b a)) τ →
  Closest a b x (add a (scale τ (diff b a)))
foot-closest a b x τ 0≤τ τ≤1 f = (τ , 0≤τ , τ≤1 , refl) , go a b x τ f
  where
  go : ∀ a b x τ → Foot (dot (diff x a) (diff b a)) (norm² (diff b a)) τ →
    ∀ q → Seg a b q → dot (diff x (add a (scale τ (diff b a)))) (diff q (add a (scale τ (diff b a)))) ≤ 0ℚ
  go (a₁ , a₂) (b₁ , b₂) (x₁ , x₂) τ f .(add (a₁ , a₂) (scale t (diff (b₁ , b₂) (a₁ , a₂)))) (t , 0≤t , t≤1 , refl) =
    Q.≤-trans (Q.≤-reflexive (foot-ident a₁ a₂ b₁ b₂ x₁ x₂ τ t)) (sign f)
    where
    d = (x₁ - a₁) * (b₁ - a₁) + (x₂ - a₂) * (b₂ - a₂)
    n = (b₁ - a₁) * (b₁ - a₁) + (b₂ - a₂) * (b₂ - a₂)
    sign : Foot d n τ → (t - τ) * (d - τ * n) ≤ 0ℚ
    sign (atLeft d≤0) = left-sign t d n 0≤t d≤0
    sign (atRight n≤d) = right-sign t d n t≤1 n≤d
    sign (inside .τ eq) = inside-sign t τ d n eq

-- Every segment has a nearest point to any x.
closest : ∀ a b x → Σ Point (Closest a b x)
closest a@(a₁ , a₂) b@(b₁ , b₂) x@(x₁ , x₂) with zero-or-pos (diff b a)
... | inj₁ u≡0 = _ , foot-closest a b x 0ℚ Q.≤-refl 0≤1 (atLeft (Q.≤-reflexive d≡0))
  where
  d≡0 : dot (diff x a) (diff b a) ≡ 0ℚ
  d≡0 = trans (cong (dot (diff x a)) u≡0) (go (x₁ - a₁) (x₂ - a₂))
    where
    go : ∀ s t → s * 0ℚ + t * 0ℚ ≡ 0ℚ
    go = solve-∀
... | inj₂ 0<n with d Q.≤? 0ℚ
  where
  d = dot (diff x a) (diff b a)
... | yes d≤0 = _ , foot-closest a b x 0ℚ Q.≤-refl 0≤1 (atLeft d≤0)
... | no ¬d≤0 with norm² (diff b a) Q.≤? dot (diff x a) (diff b a)
...   | yes n≤d = _ , foot-closest a b x 1ℚ 0≤1 Q.≤-refl (atRight n≤d)
...   | no ¬n≤d = _ , foot-closest a b x τ 0≤τ τ≤1 (inside τ d≡τn)
  where
  d = dot (diff x a) (diff b a)
  n = norm² (diff b a)
  d>0 : 0ℚ < d
  d>0 = Q.≰⇒> ¬d≤0
  d<n : d < n
  d<n = Q.≰⇒> ¬n≤d
  nz = Q.pos⇒nonZero n {{positive 0<n}}
  r = (1/ n) {{nz}}
  rn : r * n ≡ 1ℚ
  rn = Q.*-inverseˡ n {{nz}}
  0≤r : 0ℚ ≤ r
  0≤r = Q.nonNegative⁻¹ r {{Q.pos⇒nonNeg r {{Q.1/pos⇒pos n {{positive 0<n}}}}}}
  τ = d * r
  0≤τ : 0ℚ ≤ τ
  0≤τ = nn* (Q.<⇒≤ d>0) 0≤r
  τ≤1 : τ ≤ 1ℚ
  τ≤1 = Q.≤-trans (Q.≤-reflexive (Q.*-comm d r))
          (Q.≤-trans (Q.*-monoˡ-≤-nonNeg r {{nonNegative 0≤r}} (Q.<⇒≤ d<n)) (Q.≤-reflexive rn))
  d≡τn : d ≡ τ * n
  d≡τn = trans (sym (Q.*-identityʳ d)) (trans (cong (d *_) (sym rn))
           (sym (Q.*-assoc d r n)))

-- The nearest point is at least as close as any point of the segment.
closest-min : ∀ {a b x y} → Closest a b x y → ∀ q → Seg a b q → norm² (diff x y) ≤ norm² (diff x q)
closest-min {x = x₁ , x₂} {y = y₁ , y₂} (_ , h) q@(q₁ , q₂) s =
  Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ A)))
    (Q.≤-trans (Q.+-monoʳ-≤ A pos) (Q.≤-reflexive (sym (expand x₁ x₂ y₁ y₂ q₁ q₂))))
  where
  A = (x₁ - y₁) * (x₁ - y₁) + (x₂ - y₂) * (x₂ - y₂)
  B = (q₁ - y₁) * (q₁ - y₁) + (q₂ - y₂) * (q₂ - y₂)
  D = (x₁ - y₁) * (q₁ - y₁) + (x₂ - y₂) * (q₂ - y₂)
  D≤0 : D ≤ 0ℚ
  D≤0 = h q s
  -- ‖x−q‖² = ‖x−y‖² + (‖q−y‖² − 2 (x−y)·(q−y))
  expand : ∀ x₁ x₂ y₁ y₂ q₁ q₂ →
    (x₁ - q₁) * (x₁ - q₁) + (x₂ - q₂) * (x₂ - q₂)
    ≡ ((x₁ - y₁) * (x₁ - y₁) + (x₂ - y₂) * (x₂ - y₂))
      + (((q₁ - y₁) * (q₁ - y₁) + (q₂ - y₂) * (q₂ - y₂))
         - (((x₁ - y₁) * (q₁ - y₁) + (x₂ - y₂) * (q₂ - y₂)) + ((x₁ - y₁) * (q₁ - y₁) + (x₂ - y₂) * (q₂ - y₂))))
  expand = solve-∀
  0≤B : 0ℚ ≤ B
  0≤B = norm²-nonneg (q₁ - y₁ , q₂ - y₂)
  neg0 : - 0ℚ ≡ 0ℚ
  neg0 = refl
  0≤-D : 0ℚ ≤ - D
  0≤-D = Q.≤-trans (Q.≤-reflexive (sym neg0)) (Q.neg-antimono-≤ D≤0)
  pos : 0ℚ ≤ B - (D + D)
  pos = Q.≤-trans (nn+ 0≤B (nn+ 0≤-D 0≤-D)) (Q.≤-reflexive (go B D))
    where
    go : ∀ B D → B + (- D + - D) ≡ B - (D + D)
    go = solve-∀

-- A vanishing difference of points gives equal points.
diff≡0⇒≡ : ∀ p q → diff p q ≡ (0ℚ , 0ℚ) → p ≡ q
diff≡0⇒≡ (p₁ , p₂) (q₁ , q₂) h = cong₂ _,_ (go p₁ q₁ (cong proj₁ h)) (go p₂ q₂ (cong proj₂ h))
  where
  go : ∀ x y → x - y ≡ 0ℚ → x ≡ y
  go x y e = trans (sym (back x y)) (trans (cong (λ t → y + t) e) (Q.+-identityʳ y))
    where
    back : ∀ x y → y + (x - y) ≡ x
    back = solve-∀

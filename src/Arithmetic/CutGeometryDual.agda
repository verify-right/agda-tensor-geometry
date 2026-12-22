{-# OPTIONS --safe --without-K #-}
-- Strip bounds and extremal witnesses for the pieces of a finite hull, by
-- Lagrange duality instead of polygon adjacency.
--
-- Let V be a finite list of points of ℚ², H = Hull V, π the projection and
-- f the cut form. The upper piece is H ∩ {f ≥ 0}. Its generators are
--   * the retained points v ∈ V with f v ≥ 0, and
--   * the crossings Cut.cut f (u, v) of the segments [u, v] with
--     f u > 0 > f v.
-- `lower-bound-upper` shows: if lo bounds π on these generators then
-- lo ≤ π on the whole upper piece. The proof is weak duality,
--     π x ≥ π x − λ·f x ≥ min_V (π − λ f)        for f x ≥ 0, λ ≥ 0,
-- with the multiplier λ supplied by Arithmetic.CutLagrange.multiplier.
-- No inclusion "piece ⊆ hull of generators" is proved, and no adjacency
-- of polygon edges is used. The four bounds (lower and upper bound of π on
-- each piece) reduce to one by the substitutions (f, π) ↦ (−f, π), (f, −π).
--
-- Source of the hull-and-cut geometry: Eto, The Integers We Thought We
-- Knew, Theorem A.6(c) and Corollary A.4(c):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Lagrange duality: Boyd and Vandenberghe, Convex Optimization, §5.1–5.2.
module Arithmetic.CutGeometryDual where

open import Arithmetic.ConvexSplit using (Point; Split; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; affine; module Projection)
open import Arithmetic.CutGeometry
open import Arithmetic.CutLagrange using (multiplier)
open import Data.List.Base using (List; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

-- The form π + σ·f.
tilt : AffineForm → AffineForm → ℚ → AffineForm
tilt (affine px py p0) (affine fx fy f0) σ =
  affine (px + σ * fx) (py + σ * fy) (p0 + σ * f0)

eval-tilt : ∀ π f σ x → AffineForm.eval (tilt π f σ) x ≡
  AffineForm.eval π x + σ * AffineForm.eval f x
eval-tilt (affine px py p0) (affine fx fy f0) σ (x , y) = alg px py p0 fx fy f0 σ x y
  where
  alg : ∀ px py p0 fx fy f0 σ x y →
    (px + σ * fx) * x + (py + σ * fy) * y + (p0 + σ * f0) ≡
    (px * x + py * y + p0) + σ * (fx * x + fy * y + f0)
  alg = solve-∀

-- A bound on the generators of a hull is a bound on the hull.
hull-lo : ∀ g {V lo} → (∀ {v} → V v → lo ≤ AffineForm.eval g v) →
  ∀ {x} → Hull V x → lo ≤ AffineForm.eval g x
hull-lo g gv (gen v) = gv v
hull-lo g gv (mix s hp hq) = Projection.lo-bound s g _ _ (hull-lo g gv hp) (hull-lo g gv hq)

hull-hi : ∀ g {V hi} → (∀ {v} → V v → AffineForm.eval g v ≤ hi) →
  ∀ {x} → Hull V x → AffineForm.eval g x ≤ hi
hull-hi g gv (gen v) = gv v
hull-hi g gv (mix s hp hq) = Projection.hi-bound s g _ _ (hull-hi g gv hp) (hull-hi g gv hq)

------------------------------------------------------------------------
-- Multiplier on a list of points, for arbitrary value functions g, h

module _ (g h : Point → ℚ) (V′ : List Point) (lo : ℚ)
  (R : ∀ {v} → v ∈ V′ → 0ℚ ≤ g v → lo ≤ h v)
  (X : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < g u → g v < 0ℚ →
       lo * (g u - g v) ≤ g u * h v - g v * h u)
  where

  multiplier-on : ∃ λ λ′ → 0ℚ ≤ λ′ × (∀ {v} → v ∈ V′ → lo ≤ h v - λ′ * g v)
  multiplier-on with multiplier lo (map (λ v → g v , h v) V′)
      (λ {a} {p} m → by-R (∈-map⁻ (λ v → g v , h v) m))
      (λ {a} {p} {a′} {p′} m n → by-X (∈-map⁻ (λ v → g v , h v) m) (∈-map⁻ (λ v → g v , h v) n))
    where
    by-R : ∀ {a p} → (∃ λ v → v ∈ V′ × (a , p) ≡ (g v , h v)) → 0ℚ ≤ a → lo ≤ p
    by-R (v , m , refl) = R m
    by-X : ∀ {a p a′ p′} → (∃ λ v → v ∈ V′ × (a , p) ≡ (g v , h v)) →
      (∃ λ v → v ∈ V′ × (a′ , p′) ≡ (g v , h v)) → 0ℚ < a → a′ < 0ℚ →
      lo * (a - a′) ≤ a * p′ - a′ * p
    by-X (u , m , refl) (v , n , refl) = X m n
  ... | λ′ , 0≤ , sat = λ′ , 0≤ , λ m → sat (∈-map⁺ (λ v → g v , h v) m)

------------------------------------------------------------------------
-- Weak duality on the pieces of Hull V

module _ (π f : AffineForm) {V : Point → Set} where
  private
    eπ = AffineForm.eval π
    ef = AffineForm.eval f

  nn-mul : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn-mul {a} {b} 0≤a 0≤b = Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ a)))
    (Q.*-monoˡ-≤-nonNeg a {{Data.Rational.Base.nonNegative 0≤a}} 0≤b)

  -- tilted bounds on generators descend to the hull
  tilt-lo : ∀ σ {lo} → (∀ {v} → V v → lo ≤ eπ v + σ * ef v) →
    ∀ {x} → Hull V x → lo ≤ eπ x + σ * ef x
  tilt-lo σ gv hx = Q.≤-trans (hull-lo (tilt π f σ) (λ {v} Vv →
      Q.≤-trans (gv Vv) (Q.≤-reflexive (sym (eval-tilt π f σ v)))) hx)
    (Q.≤-reflexive (eval-tilt π f σ _))

  tilt-hi : ∀ σ {hi} → (∀ {v} → V v → eπ v + σ * ef v ≤ hi) →
    ∀ {x} → Hull V x → eπ x + σ * ef x ≤ hi
  tilt-hi σ gv hx = Q.≤-trans (Q.≤-reflexive (sym (eval-tilt π f σ _)))
    (hull-hi (tilt π f σ) (λ {v} Vv →
      Q.≤-trans (Q.≤-reflexive (eval-tilt π f σ v)) (gv Vv)) hx)

  neg-mul : ∀ a b → (- a) * b ≡ - (a * b)
  neg-mul = solve-∀

  nonpos-mul : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  nonpos-mul {a} {b} 0≤a b≤0 = Q.≤-trans
    (Q.*-monoˡ-≤-nonNeg a {{Data.Rational.Base.nonNegative 0≤a}} b≤0)
    (Q.≤-reflexive (Q.*-zeroʳ a))

  -- weak duality: λ ≥ 0
  upper-lo : ∀ {λ′ lo} → 0ℚ ≤ λ′ → (∀ {v} → V v → lo ≤ eπ v + (- λ′) * ef v) →
    ∀ {x} → Upper f (Hull V) x → lo ≤ eπ x
  upper-lo {λ′} 0≤λ gv {x} (hx , 0≤f) = Q.≤-trans (tilt-lo (- λ′) gv hx)
    (Q.≤-trans (Q.+-monoʳ-≤ (eπ x) (Q.≤-trans (Q.≤-reflexive (neg-mul λ′ (ef x)))
        (Q.neg-antimono-≤ (nn-mul 0≤λ 0≤f))))
      (Q.≤-reflexive (Q.+-identityʳ (eπ x))))

  upper-hi : ∀ {λ′ hi} → 0ℚ ≤ λ′ → (∀ {v} → V v → eπ v + λ′ * ef v ≤ hi) →
    ∀ {x} → Upper f (Hull V) x → eπ x ≤ hi
  upper-hi {λ′} 0≤λ gv {x} (hx , 0≤f) = Q.≤-trans
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (eπ x))))
       (Q.+-monoʳ-≤ (eπ x) (nn-mul 0≤λ 0≤f)))
    (tilt-hi λ′ gv hx)

  lower-lo : ∀ {λ′ lo} → 0ℚ ≤ λ′ → (∀ {v} → V v → lo ≤ eπ v + λ′ * ef v) →
    ∀ {x} → Lower f (Hull V) x → lo ≤ eπ x
  lower-lo {λ′} 0≤λ gv {x} (hx , f≤0) = Q.≤-trans (tilt-lo λ′ gv hx)
    (Q.≤-trans (Q.+-monoʳ-≤ (eπ x) (nonpos-mul 0≤λ f≤0))
      (Q.≤-reflexive (Q.+-identityʳ (eπ x))))

  lower-hi : ∀ {λ′ hi} → 0ℚ ≤ λ′ → (∀ {v} → V v → eπ v + (- λ′) * ef v ≤ hi) →
    ∀ {x} → Lower f (Hull V) x → eπ x ≤ hi
  lower-hi {λ′} 0≤λ gv {x} (hx , f≤0) = Q.≤-trans
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (eπ x))))
      (Q.+-monoʳ-≤ (eπ x) (Q.≤-trans (Q.neg-antimono-≤ (nonpos-mul 0≤λ f≤0))
        (Q.≤-reflexive (sym (neg-mul λ′ (ef x)))))))
    (tilt-hi (- λ′) gv hx)

------------------------------------------------------------------------
-- Bounds on the pieces of Hull (_∈ V′) from the generators

-- The crossing condition for u, v with f u > 0 > f v: the value of π at
-- the crossing of [u, v] with f = 0 is (f u · π v − f v · π u) / (f u − f v).
module _ (π f : AffineForm) (V′ : List Point) where
  private
    eπ = AffineForm.eval π
    ef = AffineForm.eval f
    V = _∈ V′

    sub-tilt : ∀ p λ′ a → p - λ′ * a ≡ p + (- λ′) * a
    sub-tilt = solve-∀
    sub-tilt′ : ∀ p λ′ a → p - λ′ * (- a) ≡ p + λ′ * a
    sub-tilt′ = solve-∀
    neg-neg : ∀ x → x ≡ - (- x)
    neg-neg = solve-∀
    neg-flip : ∀ {y} → - y < 0ℚ → 0ℚ < y
    neg-flip {y} h = subst (0ℚ <_) (sym (neg-neg y)) (Q.neg-antimono-< h)
    neg-flip′ : ∀ {y} → 0ℚ < - y → y < 0ℚ
    neg-flip′ {y} h = subst (_< 0ℚ) (sym (neg-neg y)) (Q.neg-antimono-< h)
    swapL : ∀ lo a b → lo * ((- a) - (- b)) ≡ lo * (b - a)
    swapL = solve-∀
    swapR : ∀ a b p q → b * p - a * q ≡ (- a) * q - (- b) * p
    swapR = solve-∀

  -- Lower bound of π on the upper piece.
  upper-lower-bound : ∀ lo →
    (∀ {v} → v ∈ V′ → 0ℚ ≤ ef v → lo ≤ eπ v) →
    (∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
       lo * (ef u - ef v) ≤ ef u * eπ v - ef v * eπ u) →
    ∀ {x} → Upper f (Hull V) x → lo ≤ eπ x
  upper-lower-bound lo R X with multiplier-on ef eπ V′ lo R X
  ... | λ′ , 0≤λ , ok = upper-lo π f 0≤λ
    (λ {v} m → Q.≤-trans (ok m) (Q.≤-reflexive (sub-tilt (eπ v) λ′ (ef v))))

  -- Lower bound of π on the lower piece.
  lower-lower-bound : ∀ lo →
    (∀ {v} → v ∈ V′ → ef v ≤ 0ℚ → lo ≤ eπ v) →
    (∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
       lo * (ef u - ef v) ≤ ef u * eπ v - ef v * eπ u) →
    ∀ {x} → Lower f (Hull V) x → lo ≤ eπ x
  lower-lower-bound lo R X = lower-lo π f (proj₁ (proj₂ mo))
    (λ {v} m → Q.≤-trans (proj₂ (proj₂ mo) m) (Q.≤-reflexive (sub-tilt′ (eπ v) (proj₁ mo) (ef v))))
    where
    ng : ℚ → ℚ
    ng v = - v
    R′ : ∀ {v} → v ∈ V′ → 0ℚ ≤ - ef v → lo ≤ eπ v
    R′ {v} m 0≤-f = R m (Q.≤-trans (Q.≤-reflexive (neg-neg (ef v))) (Q.neg-antimono-≤ 0≤-f))
    X′ : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < - ef u → - ef v < 0ℚ →
      lo * ((- ef u) - (- ef v)) ≤ (- ef u) * eπ v - (- ef v) * eπ u
    X′ {u} {v} mu mv p q = Q.≤-trans (Q.≤-reflexive (swapL lo (ef u) (ef v)))
        (Q.≤-trans (X mv mu (neg-flip q) (neg-flip′ p))
          (Q.≤-reflexive (swapR (ef u) (ef v) (eπ u) (eπ v))))
    mo : ∃ λ λ′ → 0ℚ ≤ λ′ × (∀ {v} → v ∈ V′ → lo ≤ eπ v - λ′ * (- ef v))
    mo = multiplier-on (λ v → - ef v) eπ V′ lo R′ X′

  -- Upper bound of π on the upper piece.
  upper-upper-bound : ∀ hi →
    (∀ {v} → v ∈ V′ → 0ℚ ≤ ef v → eπ v ≤ hi) →
    (∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
       ef u * eπ v - ef v * eπ u ≤ hi * (ef u - ef v)) →
    ∀ {x} → Upper f (Hull V) x → eπ x ≤ hi
  upper-upper-bound hi R X = upper-hi π f (proj₁ (proj₂ mo)) bound
    where
    R′ : ∀ {v} → v ∈ V′ → 0ℚ ≤ ef v → - hi ≤ - eπ v
    R′ m 0≤f = Q.neg-antimono-≤ (R m 0≤f)
    X′ : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
      (- hi) * (ef u - ef v) ≤ ef u * (- eπ v) - ef v * (- eπ u)
    X′ {u} {v} mu mv p q = Q.≤-trans (Q.≤-reflexive (lhs hi (ef u) (ef v)))
      (Q.≤-trans (Q.neg-antimono-≤ (X mu mv p q))
        (Q.≤-reflexive (negX (ef u) (ef v) (eπ u) (eπ v))))
      where
      lhs : ∀ hi a b → (- hi) * (a - b) ≡ - (hi * (a - b))
      lhs = solve-∀
      negX : ∀ a b p q → - (a * q - b * p) ≡ a * (- q) - b * (- p)
      negX = solve-∀
    mo : ∃ λ λ′ → 0ℚ ≤ λ′ × (∀ {v} → v ∈ V′ → - hi ≤ - eπ v - λ′ * ef v)
    mo = multiplier-on ef (λ v → - eπ v) V′ (- hi) R′ X′
    fix : ∀ hi p a λ′ → p + λ′ * a ≡ - ((- p) - λ′ * a)
    fix = solve-∀
    bound : ∀ {v} → v ∈ V′ → eπ v + proj₁ mo * ef v ≤ hi
    bound {v} m = Q.≤-trans (Q.≤-reflexive (fix hi (eπ v) (ef v) (proj₁ mo)))
      (Q.≤-trans (Q.neg-antimono-≤ (proj₂ (proj₂ mo) m)) (Q.≤-reflexive (sym (neg-neg hi))))

  -- Upper bound of π on the lower piece.
  lower-upper-bound : ∀ hi →
    (∀ {v} → v ∈ V′ → ef v ≤ 0ℚ → eπ v ≤ hi) →
    (∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
       ef u * eπ v - ef v * eπ u ≤ hi * (ef u - ef v)) →
    ∀ {x} → Lower f (Hull V) x → eπ x ≤ hi
  lower-upper-bound hi R X = lower-hi π f (proj₁ (proj₂ mo)) bound
    where
    R′ : ∀ {v} → v ∈ V′ → 0ℚ ≤ - ef v → - hi ≤ - eπ v
    R′ {v} m 0≤-f = Q.neg-antimono-≤ (R m
      (Q.≤-trans (Q.≤-reflexive (neg-neg (ef v))) (Q.neg-antimono-≤ 0≤-f)))
    X′ : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < - ef u → - ef v < 0ℚ →
      (- hi) * ((- ef u) - (- ef v)) ≤ (- ef u) * (- eπ v) - (- ef v) * (- eπ u)
    X′ {u} {v} mu mv p q = Q.≤-trans (Q.≤-reflexive (lhs hi (ef u) (ef v)))
      (Q.≤-trans (Q.neg-antimono-≤ (X mv mu (neg-flip q) (neg-flip′ p)))
        (Q.≤-reflexive (rhs (ef u) (ef v) (eπ u) (eπ v))))
      where
      lhs : ∀ hi a b → (- hi) * ((- a) - (- b)) ≡ - (hi * (b - a))
      lhs = solve-∀
      rhs : ∀ a b p q → - (b * p - a * q) ≡ (- a) * (- q) - (- b) * (- p)
      rhs = solve-∀
    mo : ∃ λ λ′ → 0ℚ ≤ λ′ × (∀ {v} → v ∈ V′ → - hi ≤ - eπ v - λ′ * (- ef v))
    mo = multiplier-on (λ v → - ef v) (λ v → - eπ v) V′ (- hi) R′ X′
    fix : ∀ p a λ′ → p + (- λ′) * a ≡ - ((- p) - λ′ * (- a))
    fix = solve-∀
    bound : ∀ {v} → v ∈ V′ → eπ v + (- proj₁ mo) * ef v ≤ hi
    bound {v} m = Q.≤-trans (Q.≤-reflexive (fix (eπ v) (ef v) (proj₁ mo)))
      (Q.≤-trans (Q.neg-antimono-≤ (proj₂ (proj₂ mo) m)) (Q.≤-reflexive (sym (neg-neg hi))))

------------------------------------------------------------------------
-- The crossing value, witnesses and the Extremes record

open import Arithmetic.CutIntersection using (module Cut)
open import Arithmetic.CutGeometryHull using (Extremes; endpoints)
open import Arithmetic.CutGeometryWidth using (Endpoints)
open import Arithmetic.IntegerRational using (ι)
open import Data.Integer.Base using (ℤ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ)

-- (f u − f v) · π(crossing) = f u · π v − f v · π u.
cut-value : ∀ π f {u v} (fu>0 : 0ℚ < AffineForm.eval f u) (fv<0 : AffineForm.eval f v < 0ℚ) →
  (AffineForm.eval f u - AffineForm.eval f v) * AffineForm.eval π (Cut.cut f fu>0 fv<0) ≡
  AffineForm.eval f u * AffineForm.eval π v - AffineForm.eval f v * AffineForm.eval π u
cut-value π f {u} {v} fu>0 fv<0 =
  trans (cong (_* eπc) (sum-eq))
    (trans (cong (D *_) (Projection.commute C.s π u v))
      (trans (regroup D (Split.u C.s) (Split.v C.s) (eπ u) (eπ v))
        (trans (cong₂ (λ x y → x * eπ u + y * eπ v) (Split.left-mass C.s) (Split.right-mass C.s))
          (final (ef v) (ef u) (eπ u) (eπ v)))))
  where
  module C = Cut f fu>0 fv<0
  eπ = AffineForm.eval π
  ef = AffineForm.eval f
  eπc = eπ (Cut.cut f fu>0 fv<0)
  D = C.a + C.b
  sum-eq : ef u - ef v ≡ D
  sum-eq = alg (ef u) (ef v)
    where alg : ∀ x y → x - y ≡ (- y) + x
          alg = solve-∀
  regroup : ∀ d a b x y → d * (a * x + b * y) ≡ (d * a) * x + (d * b) * y
  regroup = solve-∀
  final : ∀ y x p q → (- y) * p + x * q ≡ x * q - y * p
  final = solve-∀

-- A generator of the piece {S (f x)}: a retained point of V′, or the
-- crossing of a pair u, v ∈ V′ with f u > 0 > f v. Both have π-value t.
module _ (π f : AffineForm) (V′ : List Point) where
  private
    eπ = AffineForm.eval π
    ef = AffineForm.eval f

  data Witness (S : ℚ → Set) (t : ℚ) : Set where
    retained : ∀ {v} → v ∈ V′ → S (ef v) → eπ v ≡ t → Witness S t
    crossed : ∀ {u v} → u ∈ V′ → v ∈ V′ → (fu>0 : 0ℚ < ef u) (fv<0 : ef v < 0ℚ) →
      eπ (Cut.cut f fu>0 fv<0) ≡ t → Witness S t

  -- The generator is a point of the piece with value t.
  witness-point : ∀ {S t} → S 0ℚ → (∀ {x} → x ≡ 0ℚ → S x) → Witness S t →
    ∃ λ x → Hull (_∈ V′) x × S (ef x) × eπ x ≡ t
  witness-point S0 S≡ (retained m s e) = _ , gen m , s , e
  witness-point S0 S≡ (crossed {u} {v} mu mv fu>0 fv<0 e) =
    Cut.cut f fu>0 fv<0 , mix (Cut.s f fu>0 fv<0) (gen mu) (gen mv) ,
    S≡ (Cut.on-line f fu>0 fv<0) , e

  record Certificate (a b c d : ℤ) : Set where
    field
      upper-lo-gen : ∀ {v} → v ∈ V′ → 0ℚ ≤ ef v → ι a ≤ eπ v
      upper-hi-gen : ∀ {v} → v ∈ V′ → 0ℚ ≤ ef v → eπ v ≤ ι b
      lower-lo-gen : ∀ {v} → v ∈ V′ → ef v ≤ 0ℚ → ι c ≤ eπ v
      lower-hi-gen : ∀ {v} → v ∈ V′ → ef v ≤ 0ℚ → eπ v ≤ ι d
      cross-lo-upper : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
        ι a * (ef u - ef v) ≤ ef u * eπ v - ef v * eπ u
      cross-hi-upper : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
        ef u * eπ v - ef v * eπ u ≤ ι b * (ef u - ef v)
      cross-lo-lower : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
        ι c * (ef u - ef v) ≤ ef u * eπ v - ef v * eπ u
      cross-hi-lower : ∀ {u v} → u ∈ V′ → v ∈ V′ → 0ℚ < ef u → ef v < 0ℚ →
        ef u * eπ v - ef v * eπ u ≤ ι d * (ef u - ef v)
      attains-lo-upper : Witness (0ℚ ≤_) (ι a)
      attains-hi-upper : Witness (0ℚ ≤_) (ι b)
      attains-lo-lower : Witness (_≤ 0ℚ) (ι c)
      attains-hi-lower : Witness (_≤ 0ℚ) (ι d)

  open Certificate

  extremes : ∀ {a b c d} → Certificate a b c d →
    Extremes π f (hull-convex {_∈ V′}) a b c d
  extremes C = record
    { upper-bound = λ Ux → upper-lower-bound π f V′ _ (upper-lo-gen C) (cross-lo-upper C) Ux ,
                           upper-upper-bound π f V′ _ (upper-hi-gen C) (cross-hi-upper C) Ux
    ; lower-bound = λ Lx → lower-lower-bound π f V′ _ (lower-lo-gen C) (cross-lo-lower C) Lx ,
                           lower-upper-bound π f V′ _ (lower-hi-gen C) (cross-hi-lower C) Lx
    ; upper-min = up (attains-lo-upper C)
    ; upper-max = up (attains-hi-upper C)
    ; lower-min = lo′ (attains-lo-lower C)
    ; lower-max = lo′ (attains-hi-lower C)
    }
    where
    up : ∀ {t} → Witness (0ℚ ≤_) t → ∃ λ x → Upper f (Hull (_∈ V′)) x × eπ x ≡ t
    up w with witness-point Q.≤-refl (λ e → Q.≤-reflexive (sym e)) w
    ... | x , hx , s , e = x , (hx , s) , e
    lo′ : ∀ {t} → Witness (_≤ 0ℚ) t → ∃ λ x → Lower f (Hull (_∈ V′)) x × eπ x ≡ t
    lo′ w with witness-point Q.≤-refl (λ e → Q.≤-reflexive e) w
    ... | x , hx , s , e = x , (hx , s) , e

  -- Endpoints of the width identity, with no polygon adjacency.
  endpoints-of : ∀ {a b c d} → Certificate a b c d →
    Endpoints π f (hull-convex {_∈ V′}) a b c d
  endpoints-of C = endpoints π f (hull-convex {_∈ V′}) _ _ _ _ (extremes C)

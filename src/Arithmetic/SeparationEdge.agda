{-# OPTIONS --safe --without-K #-}
-- Barycentric coordinates in the rational plane and the part of the
-- planar separation proof that stays inside one triangle.
--
-- For a nondegenerate triangle a b c (orient a b c ≠ 0), every point x is
-- α a + β b + γ c with α + β + γ = 1: the coordinates are the ratios
-- orient b c x : orient c a x : orient a b x : orient a b c (`bary`).
-- `edge`: let x be outside the hull of A, a b c ∈ A, y ∈ [b,c] and
-- z ∈ [y,a]. Then some point r of an edge [p,q] with p,q ∈ A satisfies
-- ‖x − r‖² ≤ ‖x − z‖². Proof: z has coordinates (t, (1−t)(1−λ), (1−t)λ) ≥ 0;
-- by Arithmetic.TriangleExit the segment from z to x meets a facet of the
-- triangle, since x is not in the hull; the meeting point r = z + s (x − z)
-- has x − r = (1−s)(x − z). The collinear case uses
-- Arithmetic.CollinearBetween: the triangle is a segment [p,q] containing z.
module Arithmetic.SeparationEdge where

open import Arithmetic.CollinearBetween using (collinear-between)
open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.Orientation
open import Arithmetic.PlanarHull
open import Arithmetic.Segment
open import Arithmetic.TriangleExit using (ρ; exit; Coord)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; positive; nonNegative; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Barycentric coordinates

record Bary (a b c x : Point) : Set where
  constructor bary-coords
  field
    α β γ : ℚ
    sum : α + (β + γ) ≡ 1ℚ
    rep : x ≡ add (scale α a) (add (scale β b) (scale γ c))

private
  sum-id : ∀ a₁ a₂ b₁ b₂ c₁ c₂ x₁ x₂ → ((c₁ - b₁) * (x₂ - b₂) - (c₂ - b₂) * (x₁ - b₁)) + (((a₁ - c₁) * (x₂ - c₂) - (a₂ - c₂) * (x₁ - c₁)) + ((b₁ - a₁) * (x₂ - a₂) - (b₂ - a₂) * (x₁ - a₁))) ≡ ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁))
  sum-id = solve-∀

  cramer₁ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ x₁ x₂ → ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * x₁ ≡ ((c₁ - b₁) * (x₂ - b₂) - (c₂ - b₂) * (x₁ - b₁)) * a₁ + (((a₁ - c₁) * (x₂ - c₂) - (a₂ - c₂) * (x₁ - c₁)) * b₁ + ((b₁ - a₁) * (x₂ - a₂) - (b₂ - a₂) * (x₁ - a₁)) * c₁)
  cramer₁ = solve-∀

  cramer₂ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ x₁ x₂ → ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) * x₂ ≡ ((c₁ - b₁) * (x₂ - b₂) - (c₂ - b₂) * (x₁ - b₁)) * a₂ + (((a₁ - c₁) * (x₂ - c₂) - (a₂ - c₂) * (x₁ - c₁)) * b₂ + ((b₁ - a₁) * (x₂ - a₂) - (b₂ - a₂) * (x₁ - a₁)) * c₂)
  cramer₂ = solve-∀

  rescale : ∀ r D X A B C oA oB oC → r * D ≡ 1ℚ → D * X ≡ oA * A + (oB * B + oC * C) →
    X ≡ (r * oA) * A + ((r * oB) * B + (r * oC) * C)
  rescale r D X A B C oA oB oC rD h =
    trans (sym (Q.*-identityˡ X))
      (trans (cong (_* X) (sym rD))
        (trans (Q.*-assoc r D X)
          (trans (cong (r *_) h) (go r oA oB oC A B C))))
    where
    go : ∀ r oA oB oC A B C → r * (oA * A + (oB * B + oC * C)) ≡ (r * oA) * A + ((r * oB) * B + (r * oC) * C)
    go = solve-∀

bary : ∀ a b c x → orient a b c ≢ 0ℚ → Bary a b c x
bary a@(a₁ , a₂) b@(b₁ , b₂) c@(c₁ , c₂) x@(x₁ , x₂) nz = bary-coords (r * oA) (r * oB) (r * oC) sum′ rep′
  where
  D = orient a b c
  oA = orient b c x
  oB = orient c a x
  oC = orient a b x
  nz′ = ≢-nonZero nz
  r = (1/ D) {{nz′}}
  rD : r * D ≡ 1ℚ
  rD = Q.*-inverseˡ D {{nz′}}
  sum′ : r * oA + (r * oB + r * oC) ≡ 1ℚ
  sum′ = trans (go r oA oB oC) (trans (cong (r *_) (sum-id a₁ a₂ b₁ b₂ c₁ c₂ x₁ x₂)) rD)
    where
    go : ∀ r p q s → r * p + (r * q + r * s) ≡ r * (p + (q + s))
    go = solve-∀
  rep′ : x ≡ add (scale (r * oA) a) (add (scale (r * oB) b) (scale (r * oC) c))
  rep′ = cong₂ _,_ (rescale r D x₁ a₁ b₁ c₁ oA oB oC rD (cramer₁ a₁ a₂ b₁ b₂ c₁ c₂ x₁ x₂))
                   (rescale r D x₂ a₂ b₂ c₂ oA oB oC rD (cramer₂ a₁ a₂ b₁ b₂ c₁ c₂ x₁ x₂))

------------------------------------------------------------------------
-- Coordinates of a point z ∈ [y,a] with y ∈ [b,c]

seg-bary : ∀ {a b c y z} → Seg b c y → Seg y a z →
  ∃ λ ua → ∃ λ ub → ∃ λ uc → 0ℚ ≤ ua × 0ℚ ≤ ub × 0ℚ ≤ uc × ua + (ub + uc) ≡ 1ℚ ×
    z ≡ add (scale ua a) (add (scale ub b) (scale uc c))
seg-bary {a = a₁ , a₂} {b = b₁ , b₂} {c = c₁ , c₂} (λ′ , 0≤λ , λ≤1 , refl) (t , 0≤t , t≤1 , refl) =
  t , ((1ℚ - t) * (1ℚ - λ′)) , ((1ℚ - t) * λ′) , 0≤t , nn* 0≤1-t 0≤1-λ , nn* 0≤1-t 0≤λ ,
  sum t λ′ , cong₂ _,_ (cz a₁ b₁ c₁ t λ′) (cz a₂ b₂ c₂ t λ′)
  where
  0≤1-t : 0ℚ ≤ 1ℚ - t
  0≤1-t = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ t))) (Q.+-monoˡ-≤ (- t) t≤1)
  0≤1-λ : 0ℚ ≤ 1ℚ - λ′
  0≤1-λ = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ λ′))) (Q.+-monoˡ-≤ (- λ′) λ≤1)
  nn* : ∀ {p q} → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p * q
  nn* {p} {q} hp hq = Q.nonNegative⁻¹ (p * q) {{Q.nonNeg*nonNeg⇒nonNeg p {{nonNegative hp}} q {{nonNegative hq}}}}
  sum : ∀ t λ′ → t + ((1ℚ - t) * (1ℚ - λ′) + (1ℚ - t) * λ′) ≡ 1ℚ
  sum = solve-∀
  cz : ∀ a b c t λ′ → (b + λ′ * (c - b)) + t * (a - (b + λ′ * (c - b)))
       ≡ t * a + ((1ℚ - t) * (1ℚ - λ′) * b + (1ℚ - t) * λ′ * c)
  cz = solve-∀

------------------------------------------------------------------------
-- Leaving the triangle through the facet opposite a

private
  nn*′ : ∀ {p q} → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p * q
  nn*′ {p} {q} hp hq = Q.nonNegative⁻¹ (p * q) {{Q.nonNeg*nonNeg⇒nonNeg p {{nonNegative hp}} q {{nonNegative hq}}}}

  -- shrinking a vector does not increase its squared norm
  shrink : ∀ k v → 0ℚ ≤ k → k ≤ 1ℚ → norm² (scale k v) ≤ norm² v
  shrink k (v₁ , v₂) 0≤k k≤1 =
    Q.≤-trans (Q.≤-reflexive (go k v₁ v₂))
      (Q.≤-trans (Q.*-monoʳ-≤-nonNeg N {{nonNegative (norm²-nonneg (v₁ , v₂))}} kk≤1)
                 (Q.≤-reflexive (Q.*-identityˡ N)))
    where
    N = v₁ * v₁ + v₂ * v₂
    go : ∀ k v₁ v₂ → (k * v₁) * (k * v₁) + (k * v₂) * (k * v₂) ≡ (k * k) * (v₁ * v₁ + v₂ * v₂)
    go = solve-∀
    kk≤1 : k * k ≤ 1ℚ
    kk≤1 = Q.≤-trans (Q.≤-trans (Q.*-monoˡ-≤-nonNeg k {{nonNegative 0≤k}} k≤1) (Q.≤-reflexive (Q.*-identityʳ k))) k≤1

  -- ρ-form of the edge identity, with ρa = 0 and total weight 1.
  edge-coord : ∀ a b c α β γ ua ub uc s →
    ρ s (ua , α) ≡ 0ℚ → ρ s (ua , α) + (ρ s (ub , β) + ρ s (uc , γ)) ≡ 1ℚ →
    (α * a + (β * b + γ * c)) - (b + ρ s (uc , γ) * (c - b))
    ≡ (1ℚ - s) * ((α * a + (β * b + γ * c)) - (ua * a + (ub * b + uc * c)))
  edge-coord a b c α β γ ua ub uc s h0 hΣ =
    trans (go a b c α β γ ua ub uc s)
      (trans (cong₂ (λ p q → (1ℚ - s) * ((α * a + (β * b + γ * c)) - (ua * a + (ub * b + uc * c))) - p * (b - a) - b * (1ℚ - q)) h0 hΣ)
             (kill ((1ℚ - s) * ((α * a + (β * b + γ * c)) - (ua * a + (ub * b + uc * c)))) a b))
    where
    go : ∀ a b c α β γ ua ub uc s →
      (α * a + (β * b + γ * c)) - (b + (uc + s * (γ - uc)) * (c - b))
      ≡ (1ℚ - s) * ((α * a + (β * b + γ * c)) - (ua * a + (ub * b + uc * c)))
        - (ua + s * (α - ua)) * (b - a) - b * (1ℚ - ((ua + s * (α - ua)) + ((ub + s * (β - ub)) + (uc + s * (γ - uc)))))
    go = solve-∀
    kill : ∀ P a b → P - 0ℚ * (b - a) - b * (1ℚ - 1ℚ) ≡ P
    kill = solve-∀

core : ∀ {a b c x z α β γ ua ub uc s} →
  x ≡ add (scale α a) (add (scale β b) (scale γ c)) →
  z ≡ add (scale ua a) (add (scale ub b) (scale uc c)) →
  ρ s (ua , α) ≡ 0ℚ → 0ℚ ≤ ρ s (ub , β) → 0ℚ ≤ ρ s (uc , γ) →
  ρ s (ua , α) + (ρ s (ub , β) + ρ s (uc , γ)) ≡ 1ℚ → 0ℚ ≤ s → s ≤ 1ℚ →
  Σ Point λ r → Seg b c r × norm² (diff x r) ≤ norm² (diff x z)
core {a = a₁ , a₂} {b = b₁ , b₂} {c = c₁ , c₂} {α = α} {β} {γ} {ua} {ub} {uc} {s} refl refl h0 0≤ρb 0≤ρc hΣ 0≤s s≤1 =
  r , (ρc , 0≤ρc , ρc≤1 , refl) , Q.≤-trans (Q.≤-reflexive (cong norm² vec)) (shrink (1ℚ - s) (diff X Z) 0≤1-s 1-s≤1)
  where
  ρc = ρ s (uc , γ)
  ρb = ρ s (ub , β)
  X Z r : Point
  X = add (scale α (a₁ , a₂)) (add (scale β (b₁ , b₂)) (scale γ (c₁ , c₂)))
  Z = add (scale ua (a₁ , a₂)) (add (scale ub (b₁ , b₂)) (scale uc (c₁ , c₂)))
  r = add (b₁ , b₂) (scale ρc (diff (c₁ , c₂) (b₁ , b₂)))
  e : ρb + ρc ≡ 1ℚ
  e = trans (sym (trans (cong (λ t → t + (ρb + ρc)) h0) (Q.+-identityˡ (ρb + ρc)))) hΣ
  ρc≤1 : ρc ≤ 1ℚ
  ρc≤1 = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ ρc)))
           (Q.≤-trans (Q.+-monoʳ-≤ ρc 0≤ρb) (Q.≤-reflexive (trans (Q.+-comm ρc ρb) e)))
  0≤1-s : 0ℚ ≤ 1ℚ - s
  0≤1-s = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ s))) (Q.+-monoˡ-≤ (- s) s≤1)
  1-s≤1 : 1ℚ - s ≤ 1ℚ
  1-s≤1 = Q.≤-trans (Q.+-monoʳ-≤ 1ℚ (Q.neg-antimono-≤ 0≤s)) (Q.≤-reflexive (go1 1ℚ))
    where
    go1 : ∀ x → x + - 0ℚ ≡ x
    go1 = solve-∀
  vec : diff X r ≡ scale (1ℚ - s) (diff X Z)
  vec = cong₂ _,_ (edge-coord a₁ b₁ c₁ α β γ ua ub uc s h0 hΣ) (edge-coord a₂ b₂ c₂ α β γ ua ub uc s h0 hΣ)

private
  rho-sum : ∀ ua ub uc α β γ s → ua + (ub + uc) ≡ 1ℚ → α + (β + γ) ≡ 1ℚ →
    ρ s (ua , α) + (ρ s (ub , β) + ρ s (uc , γ)) ≡ 1ℚ
  rho-sum ua ub uc α β γ s hu hv =
    trans (ident ua ub uc α β γ s)
      (trans (cong₂ (λ p q → p + s * (q - p)) hu hv) (fin s))
    where
    ident : ∀ ua ub uc α β γ s →
      (ua + s * (α - ua)) + ((ub + s * (β - ub)) + (uc + s * (γ - uc)))
      ≡ (ua + (ub + uc)) + s * ((α + (β + γ)) - (ua + (ub + uc)))
    ident = solve-∀
    fin : ∀ s → 1ℚ + s * (1ℚ - 1ℚ) ≡ 1ℚ
    fin = solve-∀

  rot₁ : ∀ α β γ a b c → add (scale α a) (add (scale β b) (scale γ c))
                         ≡ add (scale β b) (add (scale γ c) (scale α a))
  rot₁ α β γ (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = cong₂ _,_ (go α β γ a₁ b₁ c₁) (go α β γ a₂ b₂ c₂)
    where
    go : ∀ α β γ a b c → α * a + (β * b + γ * c) ≡ β * b + (γ * c + α * a)
    go = solve-∀

  rot₂ : ∀ α β γ a b c → add (scale α a) (add (scale β b) (scale γ c))
                         ≡ add (scale γ c) (add (scale α a) (scale β b))
  rot₂ α β γ (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = cong₂ _,_ (go α β γ a₁ b₁ c₁) (go α β γ a₂ b₂ c₂)
    where
    go : ∀ α β γ a b c → α * a + (β * b + γ * c) ≡ γ * c + (α * a + β * b)
    go = solve-∀

  sum₁ : ∀ x y z → x + (y + z) ≡ 1ℚ → y + (z + x) ≡ 1ℚ
  sum₁ x y z h = trans (go x y z) h
    where
    go : ∀ x y z → y + (z + x) ≡ x + (y + z)
    go = solve-∀

  sum₂ : ∀ x y z → x + (y + z) ≡ 1ℚ → z + (x + y) ≡ 1ℚ
  sum₂ x y z h = trans (go x y z) h
    where
    go : ∀ x y z → z + (x + y) ≡ x + (y + z)
    go = solve-∀

-- Edge lemma: from a point of the triangle toward a point outside the hull.
Edge : List Point → Point → Point → Set
Edge A x z = Σ Point λ p → Σ Point λ q → p ∈ A × q ∈ A × Σ Point λ r → Seg p q r × norm² (diff x r) ≤ norm² (diff x z)

-- Three nonnegative coordinates of z.
record Coords (a b c z : Point) : Set where
  constructor coords
  field
    ua ub uc : ℚ
    0≤ua : 0ℚ ≤ ua
    0≤ub : 0ℚ ≤ ub
    0≤uc : 0ℚ ≤ uc
    usum : ua + (ub + uc) ≡ 1ℚ
    urep : z ≡ add (scale ua a) (add (scale ub b) (scale uc c))

seg-coords : ∀ {a b c y z} → Seg b c y → Seg y a z → Coords a b c z
seg-coords {a} {b} {c} sy sz with seg-bary {a} {b} {c} sy sz
... | ua , ub , uc , p , q , r , s , e = coords ua ub uc p q r s e

collinear-edge : ∀ {A x a b c y z} → a ∈ A → b ∈ A → c ∈ A → orient a b c ≡ 0ℚ →
  Seg b c y → Seg y a z → Edge A x z
collinear-edge {A} {x} {a} {b} {c} {y} {z} a∈A b∈A c∈A col sy sz =
  by-cases (collinear-between b c a (trans (sym (orient-cyclic a b c)) col))
  where
  by-cases : Seg c a b ⊎ Seg a b c ⊎ Seg b c a → Edge A x z
  by-cases (inj₁ cab) = c , a , c∈A , a∈A , z ,
    seg-sub {c} {a} {y} {a} (seg-sub {c} {a} {b} {c} cab (seg-left c a) sy) (seg-right c a) sz , Q.≤-refl
  by-cases (inj₂ (inj₁ abc)) = a , b , a∈A , b∈A , z ,
    seg-sub {a} {b} {y} {a} (seg-sub {a} {b} {b} {c} (seg-right a b) abc sy) (seg-left a b) sz , Q.≤-refl
  by-cases (inj₂ (inj₂ bca)) = b , c , b∈A , c∈A , z , seg-sub {b} {c} {y} {a} sy bca sz , Q.≤-refl

nondeg-edge : ∀ {A x a b c z} → ¬ InHull A x → a ∈ A → b ∈ A → c ∈ A →
  Bary a b c x → Coords a b c z → Edge A x z
nondeg-edge {A} {x} {a} {b} {c} {z} ¬h a∈A b∈A c∈A (bary-coords α β γ hα hx) (coords ua ub uc 0≤ua 0≤ub 0≤uc hu hz) =
  after (exit L (0≤ua ∷ 0≤ub ∷ 0≤uc ∷ []))
  where
  L : List Coord
  L = (ua , α) ∷ (ub , β) ∷ (uc , γ) ∷ []
  sum1 : ∀ s → ρ s (ua , α) + (ρ s (ub , β) + ρ s (uc , γ)) ≡ 1ℚ
  sum1 s = rho-sum ua ub uc α β γ s hu hα
  use : ∀ p q → p ∈ A → q ∈ A → (Σ Point λ r → Seg p q r × norm² (diff x r) ≤ norm² (diff x z)) → Edge A x z
  use p q p∈A q∈A (r , sr , le) = p , q , p∈A , q∈A , r , sr , le
  after : All (λ p → 0ℚ ≤ proj₂ p) L ⊎
    Σ ℚ (λ s → 0ℚ ≤ s × s ≤ 1ℚ × All (λ p → 0ℚ ≤ ρ s p) L × Any (λ p → ρ s p ≡ 0ℚ) L) →
    Edge A x z
  after (inj₁ (0≤α ∷ 0≤β ∷ 0≤γ ∷ [])) =
    ⊥-elim (¬h (subst (InHull A) (sym hx) (hull-tri a∈A b∈A c∈A 0≤α 0≤β 0≤γ hα)))
  after (inj₂ (s , 0≤s , s≤1 , (0≤ρa ∷ 0≤ρb ∷ 0≤ρc ∷ []) , here h0)) =
    use b c b∈A c∈A (core {a} {b} {c} {x} {z} {α} {β} {γ} {ua} {ub} {uc} {s} hx hz h0 0≤ρb 0≤ρc (sum1 s) 0≤s s≤1)
  after (inj₂ (s , 0≤s , s≤1 , (0≤ρa ∷ 0≤ρb ∷ 0≤ρc ∷ []) , there (here h0))) =
    use c a c∈A a∈A (core {b} {c} {a} {x} {z} {β} {γ} {α} {ub} {uc} {ua} {s}
      (trans hx (rot₁ α β γ a b c)) (trans hz (rot₁ ua ub uc a b c)) h0 0≤ρc 0≤ρa (sum₁ (ρ s (ua , α)) (ρ s (ub , β)) (ρ s (uc , γ)) (sum1 s)) 0≤s s≤1)
  after (inj₂ (s , 0≤s , s≤1 , (0≤ρa ∷ 0≤ρb ∷ 0≤ρc ∷ []) , there (there (here h0)))) =
    use a b a∈A b∈A (core {c} {a} {b} {x} {z} {γ} {α} {β} {uc} {ua} {ub} {s}
      (trans hx (rot₂ α β γ a b c)) (trans hz (rot₂ ua ub uc a b c)) h0 0≤ρa 0≤ρb (sum₂ (ρ s (ua , α)) (ρ s (ub , β)) (ρ s (uc , γ)) (sum1 s)) 0≤s s≤1)

edge : ∀ {A x a b c y z} → ¬ InHull A x → a ∈ A → b ∈ A → c ∈ A → Seg b c y → Seg y a z → Edge A x z
edge {A} {x} {a} {b} {c} {y} {z} ¬h a∈A b∈A c∈A sy sz with orient a b c Q.≟ 0ℚ
... | yes col = collinear-edge {A} {x} {a} {b} {c} {y} {z} a∈A b∈A c∈A col sy sz
... | no nz = nondeg-edge {A} {x} {a} {b} {c} {z} ¬h a∈A b∈A c∈A (bary a b c x nz) (seg-coords {a} {b} {c} {y} {z} sy sz)

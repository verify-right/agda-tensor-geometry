{-# OPTIONS --safe --without-K #-}
-- Constructive separation of a point from a finite planar point set.
--
-- Theorem `sep`. Let A be a finite list of rational points and x a rational
-- point not in conv A (`InHull`). Then there is a rational vector u with
--
--   dot u a < dot u x   for every a ∈ A.
--
-- Algorithm. The candidates are the points of A together with the nearest
-- point `Segment.closest` of x on each segment [b,c], b,c ∈ A. All are in
-- conv A. Let y be a candidate nearest to x (a comparison of rational squared
-- distances). Put u = x − y. Then u ≠ 0 since x ∉ conv A, and the variational
-- inequality dot u (a − y) ≤ 0 holds for all a ∈ A, which gives the claim.
--
-- Variational inequality. Suppose dot u (a − y) > 0. The nearest point z of
-- [y,a] to x is strictly closer than y (`closer`). If y ∈ A, z is a candidate.
-- If y is the nearest point of [b,c], then z lies in the triangle a b c and
-- Arithmetic.SeparationEdge.edge finds a facet point r of the triangle, on
-- a segment between points of A, with ‖x − r‖ ≤ ‖x − z‖; the nearest point
-- of that segment is a candidate no farther than r. Both contradict the
-- minimality of y. No square roots, order on radicals or linear programming
-- is used.
-- Source: this proof is a direct argument; compare the strict separation
-- theorems for polytopes, e.g. Ziegler, Lectures on Polytopes, Thm 1.1.
module Arithmetic.Separation where

open import Arithmetic.ConvexSplit using (Point; add; scale; diff)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.PlanarHull
open import Arithmetic.Segment
open import Arithmetic.SeparationEdge using (Edge; edge)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties
  using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻; ∈-concatMap⁺; ∈-concatMap⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

------------------------------------------------------------------------
-- The nearest point of [y,a] is strictly closer than y

private
  -- ‖x−y‖² = ‖x−z‖² + ‖y−z‖² − 2 (x−z)·(y−z)
  law-of-cosines : ∀ x y z →
    norm² (diff x y) ≡ norm² (diff x z) + (norm² (diff y z) - (dot (diff x z) (diff y z) + dot (diff x z) (diff y z)))
  law-of-cosines (x₁ , x₂) (y₁ , y₂) (z₁ , z₂) = go x₁ x₂ y₁ y₂ z₁ z₂
    where
    go : ∀ x₁ x₂ y₁ y₂ z₁ z₂ →
      (x₁ - y₁) * (x₁ - y₁) + (x₂ - y₂) * (x₂ - y₂)
      ≡ ((x₁ - z₁) * (x₁ - z₁) + (x₂ - z₂) * (x₂ - z₂))
        + (((y₁ - z₁) * (y₁ - z₁) + (y₂ - z₂) * (y₂ - z₂))
           - (((x₁ - z₁) * (y₁ - z₁) + (x₂ - z₂) * (y₂ - z₂)) + ((x₁ - z₁) * (y₁ - z₁) + (x₂ - z₂) * (y₂ - z₂))))
    go = solve-∀


-- z = nearest point of [y,a] to x. If (x−y)·(a−y) > 0 then z is closer to x than y.
closer : ∀ x y a → 0ℚ < dot (diff x y) (diff a y) →
  norm² (diff x (proj₁ (closest y a x))) < norm² (diff x y)
closer x y a d>0 with closest y a x
... | z , sz , vi with zero-or-pos (diff y z)
...   | inj₁ y-z≡0 = ⊥-elim (Q.≤⇒≯ (subst (λ w → dot (diff x w) (diff a w) ≤ 0ℚ) (sym (diff≡0⇒≡ y z y-z≡0)) (vi a (seg-right y a))) d>0)
...   | inj₂ pos = subst (norm² (diff x z) <_) (sym (law-of-cosines x y z)) step
  where
  N = norm² (diff x z)
  B = norm² (diff y z)
  D = dot (diff x z) (diff y z)
  D≤0 : D ≤ 0ℚ
  D≤0 = vi y (seg-left y a)
  0≤-DD : 0ℚ ≤ - (D + D)
  0≤-DD = Q.neg-antimono-≤ (Q.≤-trans (Q.+-mono-≤ D≤0 D≤0) (Q.≤-reflexive (Q.+-identityˡ 0ℚ)))
  gap : 0ℚ < B - (D + D)
  gap = Q.<-≤-trans pos (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ B))) (Q.+-monoʳ-≤ B 0≤-DD))
  step : N < N + (B - (D + D))
  step = subst (_< N + (B - (D + D))) (Q.+-identityʳ N) (Q.+-monoʳ-< N gap)

------------------------------------------------------------------------
-- Candidates

-- The vertices and the nearest points of x on all segments between vertices.
cands : List Point → Point → List Point
cands A x = A ++ concatMap (λ b → map (λ c → proj₁ (closest b c x)) A) A

cand-vertex : ∀ {A x a} → a ∈ A → a ∈ cands A x
cand-vertex a∈A = ∈-++⁺ˡ a∈A

cand-foot : ∀ {A x b c} → b ∈ A → c ∈ A → proj₁ (closest b c x) ∈ cands A x
cand-foot {A} {x} {b} {c} b∈A c∈A =
  ∈-++⁺ʳ A (∈-concatMap⁺ F (lose {P = λ b′ → proj₁ (closest b c x) ∈ F b′} b∈A in-map))
  where
  F : Point → List Point
  F b′ = map (λ c′ → proj₁ (closest b′ c′ x)) A
  in-map : proj₁ (closest b c x) ∈ F b
  in-map = ∈-map⁺ (λ c′ → proj₁ (closest b c′ x)) c∈A

cand-cases : ∀ {A x y} → y ∈ cands A x → y ∈ A ⊎ ∃ λ b → ∃ λ c → b ∈ A × c ∈ A × y ≡ proj₁ (closest b c x)
cand-cases {A} {x} {y} y∈ with ∈-++⁻ A y∈
... | inj₁ y∈A = inj₁ y∈A
... | inj₂ y∈cm with find (∈-concatMap⁻ (λ b′ → map (λ c′ → proj₁ (closest b′ c′ x)) A) y∈cm)
...   | b , b∈A , y∈map with ∈-map⁻ (λ c′ → proj₁ (closest b c′ x)) y∈map
...     | c , c∈A , eq = inj₂ (b , c , b∈A , c∈A , eq)

cand-in-hull : ∀ {A x y} → y ∈ cands A x → InHull A y
cand-in-hull y∈ with cand-cases y∈
... | inj₁ y∈A = hull-point y∈A
... | inj₂ (b , c , b∈A , c∈A , refl) = hull-seg b∈A c∈A (proj₁ (proj₂ (closest b c _)))

------------------------------------------------------------------------
-- A nearest candidate

-- A minimizer of a rational key over a nonempty list.
minimum : ∀ {X : Set} (key : X → ℚ) (x : X) (xs : List X) →
  Σ X λ m → m ∈ (x ∷ xs) × ∀ w → w ∈ (x ∷ xs) → key m ≤ key w
minimum key x [] = x , here refl , λ { w (here refl) → Q.≤-refl ; w (there ()) }
minimum key x (y ∷ xs) with minimum key y xs
... | m , m∈ , hm with key x Q.≤? key m
...   | yes x≤m = x , here refl , λ { w (here refl) → Q.≤-refl ; w (there w∈) → Q.≤-trans x≤m (hm w w∈) }
...   | no ¬x≤m = m , there m∈ , λ { w (here refl) → Q.<⇒≤ (Q.≰⇒> ¬x≤m) ; w (there w∈) → hm w w∈ }

------------------------------------------------------------------------
-- Variational inequality at a nearest candidate

private
  dist : Point → Point → ℚ
  dist x p = norm² (diff x p)

-- A candidate strictly closer than y, when (x−y)·(a−y) > 0.
better : ∀ {A x y a} → ¬ InHull A x → y ∈ cands A x → a ∈ A → 0ℚ < dot (diff x y) (diff a y) →
  Σ Point λ w → w ∈ cands A x × dist x w < dist x y
better {A} {x} {y} {a} ¬h y∈ a∈A d>0 = go (cand-cases y∈)
  where
  z : Point
  z = proj₁ (closest y a x)
  lt : dist x z < dist x y
  lt = closer x y a d>0
  go : y ∈ A ⊎ (∃ λ b → ∃ λ c → b ∈ A × c ∈ A × y ≡ proj₁ (closest b c x)) →
    Σ Point λ w → w ∈ cands A x × dist x w < dist x y
  go (inj₁ y∈A) = z , cand-foot y∈A a∈A , lt
  go (inj₂ (b , c , b∈A , c∈A , eq)) with edge ¬h a∈A b∈A c∈A
      (subst (Seg b c) (sym eq) (proj₁ (proj₂ (closest b c x)))) (proj₁ (proj₂ (closest y a x)))
  ... | p , q , p∈A , q∈A , r , sr , le =
    proj₁ (closest p q x) , cand-foot p∈A q∈A ,
    Q.≤-<-trans (Q.≤-trans (closest-min {p} {q} {x} {proj₁ (closest p q x)} (proj₂ (closest p q x)) r sr) le) lt

-- If y is a nearest candidate and x ∉ conv A, then (x−y)·(a−y) ≤ 0 for all a ∈ A.
vi : ∀ {A x y a} → ¬ InHull A x → y ∈ cands A x → (∀ w → w ∈ cands A x → dist x y ≤ dist x w) →
  a ∈ A → dot (diff x y) (diff a y) ≤ 0ℚ
vi {A} {x} {y} {a} ¬h y∈ min a∈A with 0ℚ Q.<? dot (diff x y) (diff a y)
... | no ¬pos = Q.≮⇒≥ ¬pos
... | yes d>0 with better ¬h y∈ a∈A d>0
...   | w , w∈ , lt = ⊥-elim (Q.≤⇒≯ (min w w∈) lt)

------------------------------------------------------------------------
-- Separation

private
  -- (x−y)·x = (x−y)·a + (‖x−y‖² − (x−y)·(a−y))
  sep-ident : ∀ x₁ x₂ y₁ y₂ a₁ a₂ →
    (x₁ - y₁) * x₁ + (x₂ - y₂) * x₂
    ≡ ((x₁ - y₁) * a₁ + (x₂ - y₂) * a₂)
      + (((x₁ - y₁) * (x₁ - y₁) + (x₂ - y₂) * (x₂ - y₂))
         - ((x₁ - y₁) * (a₁ - y₁) + (x₂ - y₂) * (a₂ - y₂)))
  sep-ident = solve-∀

sep-from : ∀ {A x y} → ¬ InHull A x → y ∈ cands A x → (∀ w → w ∈ cands A x → dist x y ≤ dist x w) →
  Σ Point λ u → ∀ a → a ∈ A → dot u a < dot u x
sep-from {A} {x@(x₁ , x₂)} {y@(y₁ , y₂)} ¬h y∈ min with zero-or-pos (diff x y)
... | inj₁ x-y≡0 = ⊥-elim (¬h (subst (InHull A) (sym (diff≡0⇒≡ x y x-y≡0)) (cand-in-hull y∈)))
... | inj₂ pos = diff x y , λ { (a₁ , a₂) a∈A →
      subst (dot (diff x y) (a₁ , a₂) <_) (sym (sep-ident x₁ x₂ y₁ y₂ a₁ a₂)) (step (a₁ , a₂) (vi {a = a₁ , a₂} ¬h y∈ min a∈A)) }
  where
  step : ∀ a → dot (diff x y) (diff a y) ≤ 0ℚ →
    dot (diff x y) a < dot (diff x y) a + (norm² (diff x y) - dot (diff x y) (diff a y))
  step a d≤0 = subst (_< P + (N - D)) (Q.+-identityʳ P) (Q.+-monoʳ-< P gap)
    where
    P = dot (diff x y) a
    N = norm² (diff x y)
    D = dot (diff x y) (diff a y)
    0≤-D : 0ℚ ≤ - D
    0≤-D = Q.neg-antimono-≤ d≤0
    gap : 0ℚ < N - D
    gap = Q.<-≤-trans pos (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ N))) (Q.+-monoʳ-≤ N 0≤-D))

sep : ∀ A x → ¬ InHull A x → Σ Point λ u → ∀ a → a ∈ A → dot u a < dot u x
sep [] x ¬h = (0ℚ , 0ℚ) , λ a ()
sep (a₀ ∷ A) x ¬h with minimum (dist x) a₀ (A ++ concatMap (λ b → map (λ c → proj₁ (closest b c x)) (a₀ ∷ A)) (a₀ ∷ A))
... | y , y∈ , min = sep-from ¬h y∈ min

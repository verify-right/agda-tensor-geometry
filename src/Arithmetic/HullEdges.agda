{-# OPTIONS --safe --without-K #-}
-- Edge lists of point chains.
--
-- `edges (a ∷ b ∷ s) = (b − a) ∷ edges (b ∷ s)`. For a chain C:
--   `vertices-edges`   the walk along edges (a ∷ C) from a visits a ∷ C;
--   `sum-edges`        Σ edges (a ∷ C) = last − a;
--   `edges-upper`      C increasing in the height-first order: every edge is Upper;
--   `edges-lower`      C decreasing: every edge is the negative of an Upper edge;
--   `edges-sorted`     a strictly left turning chain has pairwise Sorted edges,
--                      given that the edges lie in a half-plane where `Sorted`
--                      is transitive (Arithmetic.AngularOrder.sorted-trans).
module Arithmetic.HullEdges where

open import Arithmetic.AngularOrder using (sorted-trans)
open import Arithmetic.ConvexSplit using (Point; add; diff)
open import Arithmetic.LexOrder
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; Upper; Sorted; cross; neg; vertices; vecSum)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

edges : List Point → List Vec
edges (a ∷ b ∷ s) = diff b a ∷ edges (b ∷ s)
edges _ = []

-- Consecutive triples turn strictly left.
Convex : List Point → Set
Convex (a ∷ b ∷ c ∷ s) = 0ℚ < orient a b c × Convex (b ∷ c ∷ s)
Convex _ = ⊤

-- Consecutive edges are Sorted.
Consec : List Vec → Set
Consec (x ∷ y ∷ r) = Sorted x y × Consec (y ∷ r)
Consec _ = ⊤

bot : Point → List Point → Point
bot x [] = x
bot x (y ∷ ys) = bot y ys

add-diff : ∀ a b → add a (diff b a) ≡ b
add-diff (a₁ , a₂) (b₁ , b₂) = cong₂ _,_ (lem a₁ b₁) (lem a₂ b₂)
  where
  lem : ∀ a b → a + (b - a) ≡ b
  lem = solve-∀

private

  diff-add : ∀ a b c → add (diff b a) (diff c b) ≡ diff c a
  diff-add (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = cong₂ _,_ (lem a₁ b₁ c₁) (lem a₂ b₂ c₂)
    where
    lem : ∀ a b c → (b - a) + (c - b) ≡ c - a
    lem = solve-∀

  add-zero : ∀ v → add v (0ℚ , 0ℚ) ≡ v
  add-zero (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

vertices-edges : ∀ a C → vertices a (edges (a ∷ C)) ≡ a ∷ C
vertices-edges a [] = refl
vertices-edges a (b ∷ C) = cong (a ∷_)
  (trans (cong (λ q → vertices q (edges (b ∷ C))) (add-diff a b)) (vertices-edges b C))

-- Σ edges (a ∷ C) = bot a C − a.
sum-edges : ∀ a C → sumV (edges (a ∷ C)) ≡ diff (bot a C) a
sum-edges (a₁ , a₂) [] = cong₂ _,_ (sym (Q.+-inverseʳ a₁)) (sym (Q.+-inverseʳ a₂))
sum-edges a (b ∷ C) = trans (cong (add (diff b a)) (sum-edges b C)) (diff-add a b (bot b C))

------------------------------------------------------------------------
-- Upper edges

private
  diff-upper : ∀ {a b} → a <ˡ b → Upper (diff b a)
  diff-upper {a₁ , a₂} {b₁ , b₂} (inj₁ h) = inj₁ (subst (_< b₂ - a₂) (Q.+-inverseʳ a₂) (Q.+-monoˡ-< (- a₂) h))
  diff-upper {a₁ , a₂} {b₁ , b₂} (inj₂ (refl , h)) =
    inj₂ (Q.+-inverseʳ a₂ , subst (_< b₁ - a₁) (Q.+-inverseʳ a₁) (Q.+-monoˡ-< (- a₁) h))

  neg-diff : ∀ a b → neg (diff b a) ≡ diff a b
  neg-diff (a₁ , a₂) (b₁ , b₂) = cong₂ _,_ (lem a₁ b₁) (lem a₂ b₂)
    where
    lem : ∀ a b → - (b - a) ≡ a - b
    lem = solve-∀

private
  ap-tl : ∀ {A : Set} {R : A → A → Set} {x xs} → AllPairs R (x ∷ xs) → AllPairs R xs
  ap-tl (_ ∷ k) = k

  all-hd : ∀ {A : Set} {P : A → Set} {x xs} → All P (x ∷ xs) → P x
  all-hd (h ∷ _) = h

edges-upper : ∀ C → AllPairs _<ˡ_ C → All Upper (edges C)
edges-upper [] _ = []
edges-upper (a ∷ []) _ = []
edges-upper (a ∷ b ∷ s) (h ∷ hs) = diff-upper (all-hd h) ∷ edges-upper (b ∷ s) (ap-tl (h ∷ hs))

edges-lower : ∀ C → AllPairs (λ a b → b <ˡ a) C → All (λ e → Upper (neg e)) (edges C)
edges-lower [] _ = []
edges-lower (a ∷ []) _ = []
edges-lower (a ∷ b ∷ s) (h ∷ hs) =
  subst Upper (sym (neg-diff a b)) (diff-upper (all-hd h)) ∷ edges-lower (b ∷ s) (ap-tl (h ∷ hs))

------------------------------------------------------------------------
-- Sorted edges

private
  turn : ∀ a b c → cross (diff b a) (diff c b) ≡ orient a b c
  turn (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = lem a₁ a₂ b₁ b₂ c₁ c₂
    where
    lem : ∀ a₁ a₂ b₁ b₂ c₁ c₂ → (b₁ - a₁) * (c₂ - b₂) - (b₂ - a₂) * (c₁ - b₁)
      ≡ (b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)
    lem = solve-∀

edges-consec : ∀ C → Convex C → Consec (edges C)
edges-consec [] _ = tt
edges-consec (a ∷ []) _ = tt
edges-consec (a ∷ b ∷ []) _ = tt
edges-consec (a ∷ b ∷ c ∷ s) (h , hs) =
  subst (0ℚ ≤_) (sym (turn a b c)) (Q.<⇒≤ h) , edges-consec (b ∷ c ∷ s) hs

module Pairs (U : Vec → Set)
  (T : ∀ {x y z} → U x → U y → U z → Sorted x y → Sorted y z → Sorted x z) where

  private
    lift : ∀ {x y} r → U x → U y → Sorted x y → All U r → All (Sorted y) r → All (Sorted x) r
    lift [] ux uy sxy [] [] = []
    lift (w ∷ r) ux uy sxy (uw ∷ ur) (syw ∷ yr) = T ux uy uw sxy syw ∷ lift r ux uy sxy ur yr

  pairs : ∀ E → All U E → Consec E → AllPairs Sorted E
  pairs [] _ _ = []
  pairs (x ∷ []) _ _ = [] ∷ []
  pairs (x ∷ y ∷ r) (ux ∷ uy ∷ ur) (sxy , cr) with pairs (y ∷ r) (uy ∷ ur) cr
  ... | (hy ∷ hr) = (sxy ∷ lift r ux uy sxy ur hy) ∷ (hy ∷ hr)

edges-sorted-up : ∀ C → AllPairs _<ˡ_ C → Convex C → AllPairs Sorted (edges C)
edges-sorted-up C o cv = Pairs.pairs Upper sorted-trans (edges C) (edges-upper C o) (edges-consec C cv)

private
  cross-neg : ∀ x y → cross (neg x) (neg y) ≡ cross x y
  cross-neg (x₁ , x₂) (y₁ , y₂) = lem x₁ x₂ y₁ y₂
    where
    lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * (- y₂) - (- x₂) * (- y₁) ≡ x₁ * y₂ - x₂ * y₁
    lem = solve-∀

  sorted-neg : ∀ {x y} → Sorted x y → Sorted (neg x) (neg y)
  sorted-neg {x} {y} h = subst (0ℚ ≤_) (sym (cross-neg x y)) h

  sorted-neg⁻ : ∀ {x y} → Sorted (neg x) (neg y) → Sorted x y
  sorted-neg⁻ {x} {y} h = subst (0ℚ ≤_) (cross-neg x y) h

edges-sorted-down : ∀ C → AllPairs (λ a b → b <ˡ a) C → Convex C → AllPairs Sorted (edges C)
edges-sorted-down C o cv = Pairs.pairs (λ e → Upper (neg e)) T-down
  (edges C) (edges-lower C o) (edges-consec C cv)
  where
  T-down : ∀ {x y z} → Upper (neg x) → Upper (neg y) → Upper (neg z) → Sorted x y → Sorted y z → Sorted x z
  T-down {x} {y} {z} ux uy uz sxy syz =
    sorted-neg⁻ {x} {z} (sorted-trans {neg x} {neg y} {neg z} ux uy uz (sorted-neg {x} {y} sxy) (sorted-neg {y} {z} syz))

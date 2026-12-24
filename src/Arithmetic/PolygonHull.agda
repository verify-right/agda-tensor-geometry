{-# OPTIONS --safe --without-K #-}
-- The vertex hull of a Minkowski sum of polygons.
--
-- For polygons A, B with walks from p and q, the walk of A ⊞ B from p ⊕ q has
--
--   hull-⊞⁻   conv (vertices (p⊕q) (edges (A ⊞ B))) ⊆ conv V_A + conv V_B
--   hull-⊞⁺   conv V_A + conv V_B ⊆ conv (vertices (p⊕q) (edges (A ⊞ B)))
--
-- (⊆) The merged edge list is an interleaving of the edge lists of A and B
-- (`merge-shuf`), so each prefix sum splits into a prefix of A and a prefix of B.
-- (⊇) The sum of the maxima of ⟨u,·⟩ over V_A and V_B is at most the maximum
-- over the walk of A ⊞ B: by (⊆) the minima add up at least, and the spreads
-- add exactly (`width-posSum` with perimeter additivity); then support
-- extensionality (Arithmetic.PlanarSeparationInstance) gives the hull inclusion.
--
-- Standard: Schneider, Convex Bodies: The Brunn–Minkowski Theory, Thm 1.7.1
-- and Section 3.5.
module Arithmetic.PolygonHull where

open import Algebra.InterleavedSums using (∈-scanl⁻)
open import Algebra.Structures using (IsCommutativeSemigroup)
open import Arithmetic.ChainSpread using (sumℚ)
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexMinkowski
open import Arithmetic.PlanarSeparationInstance using (support-ext′)
open import Arithmetic.PolygonMerge
open import Arithmetic.PolygonSum
open import Arithmetic.PolygonSupport using (posSum; width-posSum)
open import Arithmetic.ProjectionChain
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.ConvexClipTransport using (QModule)
open import Data.List.Base using (List; []; _∷_; _++_; map; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻; ∈-cartesianProductWith⁺; ∈-cartesianProductWith⁻)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.List.Relation.Ternary.Interleaving.Propositional using (Interleaving; []; _∷ˡ_; _∷ʳ_; consˡ; consʳ)
open import Data.List.Relation.Ternary.Interleaving.Properties using (++⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Scans.Base using (scanl)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _⊔_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)
open import Relation.Binary.PropositionalEquality.Algebra using (isMagma)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open QModule QPlane using (_⊕_; ⊕-assoc; ⊕-comm)
open Mink QPlane using (Sum; conv-sum⁺; conv-sum⁻)
open Calc QPlane using (Conv; conv-mono)
open import Arithmetic.Zonogon using (∈L)

------------------------------------------------------------------------
-- Interleavings

private
  only-right : (ys : List Vec) → Interleaving [] ys ys
  only-right []       = []
  only-right (_ ∷ ys) = consʳ (only-right ys)

insert-shuf : ∀ {x xs ys zs} → All (Sorted x) xs → Interleaving xs ys zs → Interleaving (x ∷ xs) ys (insert x zs)
insert-shuf a [] = consˡ []
insert-shuf {x} (sz ∷ a) (_∷ˡ_ {c = z} refl s) with cmp x z
... | yes _ = consˡ (consˡ s)
... | no n  = contradiction sz n
insert-shuf {x} a (_∷ʳ_ {c = z} refl s) with cmp x z
... | yes _ = consˡ (consʳ s)
... | no _  = consʳ (insert-shuf a s)

merge-shuf : ∀ {xs} ys → AllPairs Sorted xs → Interleaving xs ys (merge xs ys)
merge-shuf {[]} ys [] = only-right ys
merge-shuf {x ∷ xs} ys (a ∷ as) = insert-shuf a (merge-shuf ys as)

shuf-⊞ : ∀ A B → Interleaving (edges A) (edges B) (edges (A ⊞ B))
shuf-⊞ A B = ++⁺ (merge-shuf (up B) (up-sorted A)) (merge-shuf (lo B) (lo-sorted A))

------------------------------------------------------------------------
-- Vertices of an interleaved walk

private
  ⊕-isCommutativeSemigroup : IsCommutativeSemigroup _≡_ _⊕_
  ⊕-isCommutativeSemigroup = record
    { isSemigroup = record { isMagma = isMagma _⊕_ ; assoc = ⊕-assoc }
    ; comm        = ⊕-comm
    }

  -- The vertices of a walk are the partial sums of its edges.
  vertices≡scanl : ∀ p es → vertices p es ≡ scanl _⊕_ p es
  vertices≡scanl p             []             = refl
  vertices≡scanl p@(p₁ , p₂) ((e₁ , e₂) ∷ es) = cong (p ∷_) (vertices≡scanl (p₁ + e₁ , p₂ + e₂) es)

vertices-⊞ : ∀ A B p q {v} → v ∈ vertices (p ⊕ q) (edges (A ⊞ B)) →
  ∃ λ a → ∃ λ b → a ∈ vertices p (edges A) × b ∈ vertices q (edges B) × v ≡ a ⊕ b
vertices-⊞ A B p q
  rewrite vertices≡scanl (p ⊕ q) (edges (A ⊞ B)) | vertices≡scanl p (edges A) | vertices≡scanl q (edges B)
  = ∈-scanl⁻ ⊕-isCommutativeSemigroup (shuf-⊞ A B) p q

------------------------------------------------------------------------
-- Support values

private
  dot-⊕ : ∀ u a b → dot u (a ⊕ b) ≡ dot u a + dot u b
  dot-⊕ (u₁ , u₂) (a₁ , a₂) (b₁ , b₂) = l u₁ u₂ a₁ a₂ b₁ b₂
    where
    l : ∀ u₁ u₂ a₁ a₂ b₁ b₂ → u₁ * (a₁ + b₁) + u₂ * (a₂ + b₂) ≡ (u₁ * a₁ + u₂ * a₂) + (u₁ * b₁ + u₂ * b₂)
    l = solve-∀

  posSum-perm : ∀ {as bs} → as ↭ bs → posSum as ≡ posSum bs
  posSum-perm refl = refl
  posSum-perm (prep a r) = cong (λ t → (a ⊔ 0ℚ) + t) (posSum-perm r)
  posSum-perm (swap {xs} {ys} a b r) =
    ≡-trans (l (a ⊔ 0ℚ) (b ⊔ 0ℚ) (posSum xs)) (cong (λ t → (b ⊔ 0ℚ) + ((a ⊔ 0ℚ) + t)) (posSum-perm r))
    where
    l : ∀ x y z → x + (y + z) ≡ y + (x + z)
    l = solve-∀
  posSum-perm (trans r s) = ≡-trans (posSum-perm r) (posSum-perm s)

  posSum-++ : ∀ as bs → posSum (as ++ bs) ≡ posSum as + posSum bs
  posSum-++ [] bs = sym (Q.+-identityˡ (posSum bs))
  posSum-++ (a ∷ as) bs =
    ≡-trans (cong ((a ⊔ 0ℚ) +_) (posSum-++ as bs)) (sym (Q.+-assoc (a ⊔ 0ℚ) (posSum as) (posSum bs)))

  posSum-⊞ : ∀ u A B → posSum (map (dot u) (edges (A ⊞ B))) ≡ posSum (map (dot u) (edges A)) + posSum (map (dot u) (edges B))
  posSum-⊞ u A B = ≡-trans (posSum-perm (map⁺ (dot u) (edges-⊞ A B)))
    (≡-trans (cong posSum (map-++ (dot u) (edges A) (edges B)))
             (posSum-++ (map (dot u) (edges A)) (map (dot u) (edges B))))

  arith : ∀ m n mA nA mB nB SA SB → m - n ≡ SA + SB → mA - nA ≡ SA → mB - nB ≡ SB → nA + nB ≤ n → mA + mB ≤ m
  arith m n mA nA mB nB SA SB e e₁ e₂ h =
    Q.≤-trans (Q.≤-reflexive (lhs))
      (Q.≤-trans (Q.+-monoˡ-≤ (SA + SB) h) (Q.≤-reflexive rhs))
    where
    lhs : mA + mB ≡ (nA + nB) + (SA + SB)
    lhs = ≡-trans (l₁ mA mB nA nB) (cong₂ (λ x y → (nA + nB) + (x + y)) e₁ e₂)
      where
      l₁ : ∀ mA mB nA nB → mA + mB ≡ (nA + nB) + ((mA - nA) + (mB - nB))
      l₁ = solve-∀
    rhs : n + (SA + SB) ≡ m
    rhs = ≡-trans (cong (n +_) (sym e)) (l₂ m n)
      where
      l₂ : ∀ m n → n + (m - n) ≡ m
      l₂ = solve-∀

-- The maxima of ⟨u,·⟩ add up at most to the maximum over A ⊞ B.
max-⊞ : ∀ A B u p q → maxProj A u p + maxProj B u q ≤ maxProj (A ⊞ B) u (p ⊕ q)
max-⊞ A B u p q = arith (maxProj (A ⊞ B) u (p ⊕ q)) (minProj (A ⊞ B) u (p ⊕ q))
  (maxProj A u p) (minProj A u p) (maxProj B u q) (minProj B u q)
  (posSum (map (dot u) (edges A))) (posSum (map (dot u) (edges B)))
  (≡-trans (width-posSum (A ⊞ B) u (p ⊕ q)) (posSum-⊞ u A B))
  (width-posSum A u p) (width-posSum B u q) min-≥
  where
  min-≥ : minProj A u p + minProj B u q ≤ minProj (A ⊞ B) u (p ⊕ q)
  min-≥ with minProj-attained (A ⊞ B) u (p ⊕ q)
  ... | v , m , eq with vertices-⊞ A B p q m
  ...   | a , b , ma , mb , refl = Q.≤-trans
          (Q.+-mono-≤ (lookup (minProj-bound A u p) ma) (lookup (minProj-bound B u q) mb))
          (Q.≤-trans (Q.≤-reflexive (sym (dot-⊕ u a b))) (Q.≤-reflexive eq))

------------------------------------------------------------------------
-- Hulls

pairSums : List Vec → List Vec → List Vec
pairSums = cartesianProductWith _⊕_

pairSums-∈ : ∀ {as bs a b} → a ∈ as → b ∈ bs → a ⊕ b ∈ pairSums as bs
pairSums-∈ = ∈-cartesianProductWith⁺ _⊕_

-- conv V_A + conv V_B ⊆ conv V_{A ⊞ B}
hull-⊞⁺ : ∀ A B p q {x y} → Conv (∈L (vertices p (edges A))) x → Conv (∈L (vertices q (edges B))) y →
  Conv (∈L (vertices (p ⊕ q) (edges (A ⊞ B)))) (x ⊕ y)
hull-⊞⁺ A B p q cx cy = support-ext′ (pairSums VA VB) VAB bound
  (conv-mono (λ { (a , b , ma , mb , refl) → pairSums-∈ ma mb }) (conv-sum⁺ cx cy))
  where
  VA = vertices p (edges A)
  VB = vertices q (edges B)
  VAB = vertices (p ⊕ q) (edges (A ⊞ B))

  pairs : ∀ {z} → z ∈ pairSums VA VB → ∃ λ a → ∃ λ b → a ∈ VA × b ∈ VB × z ≡ a ⊕ b
  pairs = ∈-cartesianProductWith⁻ _⊕_ VA VB

  bound : ∀ u c → (∀ {b} → b ∈ VAB → dot u b ≤ c) → ∀ {z} → z ∈ pairSums VA VB → dot u z ≤ c
  bound u c ub {z} m with pairs m
  ... | a , b , ma , mb , refl with maxProj-attained (A ⊞ B) u (p ⊕ q)
  ...   | v , mv , eq = Q.≤-trans (Q.≤-reflexive (dot-⊕ u a b))
          (Q.≤-trans (Q.+-mono-≤ (lookup (maxProj-bound A u p) ma) (lookup (maxProj-bound B u q) mb))
          (Q.≤-trans (max-⊞ A B u p q) (Q.≤-trans (Q.≤-reflexive (sym eq)) (ub mv))))

-- conv V_{A ⊞ B} ⊆ conv V_A + conv V_B
hull-⊞⁻ : ∀ A B p q {z} → Conv (∈L (vertices (p ⊕ q) (edges (A ⊞ B)))) z →
  ∃ λ x → ∃ λ y → Conv (∈L (vertices p (edges A))) x × Conv (∈L (vertices q (edges B))) y × x ⊕ y ≡ z
hull-⊞⁻ A B p q c =
  conv-sum⁻ {A = ∈L (vertices p (edges A))} {B = ∈L (vertices q (edges B))}
    (conv-mono (λ {v} m → let a , b , ma , mb , eq = vertices-⊞ A B p q m in a , b , ma , mb , sym eq) c)

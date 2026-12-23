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
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _⊔_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open QModule QPlane using (_⊕_)
open Mink QPlane using (Sum; conv-sum⁺; conv-sum⁻)
open Calc QPlane using (Conv; conv-mono)
open import Arithmetic.Zonogon using (∈L)

------------------------------------------------------------------------
-- Interleavings

data Shuf : List Vec → List Vec → List Vec → Set where
  nil   : Shuf [] [] []
  left  : ∀ {xs ys zs} x → Shuf xs ys zs → Shuf (x ∷ xs) ys (x ∷ zs)
  right : ∀ {xs ys zs} y → Shuf xs ys zs → Shuf xs (y ∷ ys) (y ∷ zs)

shuf-++ : ∀ {a b c a′ b′ c′} → Shuf a b c → Shuf a′ b′ c′ → Shuf (a ++ a′) (b ++ b′) (c ++ c′)
shuf-++ nil t = t
shuf-++ (left x s) t = left x (shuf-++ s t)
shuf-++ (right y s) t = right y (shuf-++ s t)

only-right : ∀ ys → Shuf [] ys ys
only-right [] = nil
only-right (y ∷ ys) = right y (only-right ys)

insert-shuf : ∀ {x xs ys zs} → All (Sorted x) xs → Shuf xs ys zs → Shuf (x ∷ xs) ys (insert x zs)
insert-shuf a nil = left _ nil
insert-shuf {x} (sz ∷ a) (left z s) with cmp x z
... | yes _ = left x (left z s)
... | no n  = contradiction sz n
insert-shuf {x} a (right z s) with cmp x z
... | yes _ = left x (right z s)
... | no _  = right z (insert-shuf a s)

merge-shuf : ∀ {xs} ys → AllPairs Sorted xs → Shuf xs ys (merge xs ys)
merge-shuf {[]} ys [] = only-right ys
merge-shuf {x ∷ xs} ys (a ∷ as) = insert-shuf a (merge-shuf ys as)

shuf-⊞ : ∀ A B → Shuf (edges A) (edges B) (edges (A ⊞ B))
shuf-⊞ A B = shuf-++ (merge-shuf (up B) (up-sorted A)) (merge-shuf (lo B) (lo-sorted A))

------------------------------------------------------------------------
-- Vertices of an interleaved walk

private
  shift : ∀ r s e → (proj₁ (r ⊕ s) + proj₁ e , proj₂ (r ⊕ s) + proj₂ e)
                  ≡ (proj₁ (r ⊕ e) + proj₁ s , proj₂ (r ⊕ e) + proj₂ s)
  shift (r₁ , r₂) (s₁ , s₂) (e₁ , e₂) = cong₂ _,_ (l r₁ s₁ e₁) (l r₂ s₂ e₂)
    where
    l : ∀ a b c → (a + b) + c ≡ (a + c) + b
    l = solve-∀

  shift′ : ∀ r s e → (proj₁ (r ⊕ s) + proj₁ e , proj₂ (r ⊕ s) + proj₂ e)
                   ≡ (proj₁ r + proj₁ (s ⊕ e) , proj₂ r + proj₂ (s ⊕ e))
  shift′ (r₁ , r₂) (s₁ , s₂) (e₁ , e₂) = cong₂ _,_ (l r₁ s₁ e₁) (l r₂ s₂ e₂)
    where
    l : ∀ a b c → (a + b) + c ≡ a + (b + c)
    l = solve-∀

vhead : ∀ p l → p ∈ vertices p l
vhead p [] = here refl
vhead p (e ∷ l) = here refl

shuf-vertices : ∀ {xs ys zs} → Shuf xs ys zs → ∀ r s {v} → v ∈ vertices (r ⊕ s) zs →
  ∃ λ a → ∃ λ b → a ∈ vertices r xs × b ∈ vertices s ys × v ≡ a ⊕ b
shuf-vertices nil r s (here refl) = r , s , here refl , here refl , refl
shuf-vertices (left e sh) r s (here refl) = r , s , here refl , vhead s _ , refl
shuf-vertices (left e sh) r s (there m) with shuf-vertices sh (r ⊕ e) s (subst (λ w → _ ∈ vertices w _) (shift r s e) m)
... | a , b , ma , mb , eq = a , b , there ma , mb , eq
shuf-vertices (right e sh) r s (here refl) = r , s , vhead r _ , here refl , refl
shuf-vertices (right e sh) r s (there m) with shuf-vertices sh r (s ⊕ e) (subst (λ w → _ ∈ vertices w _) (shift′ r s e) m)
... | a , b , ma , mb , eq = a , b , ma , there mb , eq

vertices-⊞ : ∀ A B p q {v} → v ∈ vertices (p ⊕ q) (edges (A ⊞ B)) →
  ∃ λ a → ∃ λ b → a ∈ vertices p (edges A) × b ∈ vertices q (edges B) × v ≡ a ⊕ b
vertices-⊞ A B p q = shuf-vertices (shuf-⊞ A B) p q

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
pairSums [] bs = []
pairSums (a ∷ as) bs = map (a ⊕_) bs ++ pairSums as bs

pairSums-∈ : ∀ {as bs a b} → a ∈ as → b ∈ bs → a ⊕ b ∈ pairSums as bs
pairSums-∈ {as = a ∷ as} (here refl) mb = ∈-++⁺ˡ (∈-map⁺ (a ⊕_) mb)
pairSums-∈ {as = a ∷ as} (there ma) mb = ∈-++⁺ʳ _ (pairSums-∈ ma mb)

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
  pairs {z} m = go VA m
    where
    go : ∀ as → z ∈ pairSums as VB → ∃ λ a → ∃ λ b → a ∈ as × b ∈ VB × z ≡ a ⊕ b
    go [] ()
    go (a ∷ as) m with ∈-++⁻ (map (a ⊕_) VB) m
    ... | inj₁ m′ with ∈-map⁻ (a ⊕_) m′
    ...   | b , mb , eq = a , b , here refl , mb , eq
    go (a ∷ as) m | inj₂ m′ with go as m′
    ...   | a′ , b , ma , mb , eq = a′ , b , there ma , mb , eq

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

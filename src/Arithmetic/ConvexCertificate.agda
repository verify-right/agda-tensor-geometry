{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Distances may take values outside ℚ. Only nonnegative homogeneity
-- of the norm and additive scalar action on each ray are needed.
open import Arithmetic.ConvexSplit
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; _⊆_; _∈_; _∪_; ⁅_⁆)
module Arithmetic.ConvexCertificate {n : ℕ} (x : Fin n → Point)
  (A : Subset n) (anchor : Nonempty A) where

open import Arithmetic.ConvexSites x A anchor
open import Data.List.Base using (List)
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Data.Fin.Subset.Properties using (x∈⁅y⁆⇒x≡y)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as R
open import Relation.Binary.PropositionalEquality as E using (_≡_; subst; cong; cong₂; subst₂)
open import Algebra.Bundles using (CommutativeMonoid)
import Arithmetic.PathHull as Path
import Arithmetic.Intersecting as Inter

module Placed (ts : List Term) {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (δ : Subset (size ts) → Carrier)
  (sub : Inter.Prices.Intersecting M _≤_ ref chain mono δ)
  (point : ∀ p → δ ⁅ p ⁆ ≈ ε)
  (grows : ∀ {I J} → Nonempty I → I ⊆ J → δ I ≤ δ J)
  (norm : Point → Carrier) (act : ℚ → Carrier → Carrier)
  (hom : ∀ t → 0ℚ Q.≤ t → ∀ w → norm (scale t w) ≈ act t (norm w))
  (plus : ∀ r t → 0ℚ Q.≤ r → 0ℚ Q.≤ t → ∀ d →
    (act r d ∙ act t d) ≈ act (r + t) d)
  (one : ∀ d → act 1ℚ d ≈ d)
  (distance : ∀ p q → δ (Path.pair p q) ≈ norm (diff (place ts q) (place ts p))) where

  private
    module G = Path.Geometry M _≤_ ref chain mono δ sub point grows
    site = place ts

    ray : ∀ {a b} (s : Split a b) w →
      (norm (scale (Split.v s) w) ∙ norm (scale (Split.u s) w)) ≈ norm w
    ray s w = trans (∙-cong (hom v right⁺ w) (hom u left⁺ w))
      (trans (plus v u right⁺ left⁺ (norm w))
        (subst (λ r → act r (norm w) ≈ norm w)
          (E.sym (E.trans (R.+-comm v u) unit)) (one (norm w))))
      where open Split s

  between : ∀ i j k {a b} (s : Split a b) →
    site j ≡ Blend.mix s (site i) (site k) → G.Between i j k
  between i j k s loc = ref (trans (∙-cong (distance i j) (distance j k))
    (trans middle (sym (distance i k))))
    where
    middle : (norm (diff (site j) (site i)) ∙ norm (diff (site k) (site j))) ≈
      norm (diff (site k) (site i))
    middle = subst (λ p → (norm (diff p (site i)) ∙ norm (diff (site k) p)) ≈
      norm (diff (site k) (site i))) (E.sym loc) at-mix
      where
      at-mix : let p = Blend.mix s (site i) (site k) in
        (norm (diff p (site i)) ∙ norm (diff (site k) p)) ≈ norm (diff (site k) (site i))
      at-mix = subst₂ (λ f g → (norm f ∙ norm g) ≈ norm (diff (site k) (site i)))
        (E.sym (Blend.from-left s (site i) (site k))) (E.sym (Blend.to-right s (site i) (site k)))
        (ray s (diff (site k) (site i)))

  certificate : G.Hull (base ts) (root ts)
  certificate = build ts (G.Hull (base ts)) (λ i → G.given {base ts} {i})
    (λ i j k s eq hi hk → G.segment {base ts} {i} {j} {k} hi hk (between i j k s eq))

  convex : mass ts ≡ 1ℚ →
    (site (root ts) ≡ weighted ts) × G.Hull (base ts) (root ts)
  convex unit = output ts unit , certificate

  invariant : Inter.Prices.Cancel M _≤_ ref chain mono δ →
    (∀ {x y} → x ≤ y → y ≤ x → x ≈ y) →
    δ (base ts ∪ ⁅ root ts ⁆) ≈ δ (base ts)
  invariant cancel anti = G.Closure.Exact.hull-invariant cancel anti (base ts) ⁅ root ts ⁆
    (original ts (proj₁ anchor) , included ts (proj₂ anchor))
    (λ h → subst (G.Hull (base ts)) (E.sym (x∈⁅y⁆⇒x≡y (root ts) h)) certificate)

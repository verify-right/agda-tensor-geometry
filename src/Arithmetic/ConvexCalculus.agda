{-# OPTIONS --safe --without-K #-}
-- Calculus of convex combinations in a module over ℚ.
--
-- For a set W ⊆ P, `Conv W x` is a finite convex combination of points of W
-- equal to x (nonnegative rational weights, total mass 1).  Proved here, in
-- every rational module:
--
--   gen          W x → Conv W x
--   conv-mono    W ⊆ V → Conv W ⊆ Conv V
--   conv-idem    Conv (Conv W) ⊆ Conv W           (flattening)
--   conv-mix     s x + t y ∈ Conv W,  s,t ≥ 0, s + t = 1, x,y ∈ Conv W
--   conv-empty   Conv ∅ x → ⊥
--   conv-image   an affine image of a hull lies in the hull of the image;
--                instances: translation and scaling by any rational
--                (so reflection, s = −1)
--   conv-normalize  a nonnegative combination of positive mass m, scaled by
--                1/m, is a convex combination
--
-- The weights are explicit lists, so each proof is a finite sum computation.
-- Standard facts about convex hulls; see Rockafellar, Convex Analysis,
-- Thm 2.3 (hull = all convex combinations) and Thm 3.1 (idempotence).
module Arithmetic.ConvexCalculus where

open import Arithmetic.ConvexClipTransport using (QModule)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_; _<_; 1/_; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

private
  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} x y = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative x}} b {{nonNegative y}}}}

  nn1 : 0ℚ ≤ 1ℚ
  nn1 = Q.nonNegative⁻¹ 1ℚ

module Calc (M : QModule) where
  open QModule M

  record Item (W : P → Set) : Set where
    constructor item
    field
      w : ℚ
      nn : 0ℚ ≤ w
      pt : P
      mem : W pt
  open Item public

  ⟦_⟧ : ∀ {W} → List (Item W) → P
  ⟦ [] ⟧ = 𝟎
  ⟦ i ∷ r ⟧ = w i ⊙ pt i ⊕ ⟦ r ⟧

  mass : ∀ {W} → List (Item W) → ℚ
  mass [] = 0ℚ
  mass (i ∷ r) = w i + mass r

  Conv : (P → Set) → P → Set
  Conv W x = Σ (List (Item W)) λ ws → mass ws ≡ 1ℚ × ⟦ ws ⟧ ≡ x

  ---------------------------------------------------------------------
  -- Vector identities

  swap : ∀ a c d → a ⊕ (c ⊕ d) ≡ c ⊕ (a ⊕ d)
  swap a c d = trans (sym (⊕-assoc a c d)) (trans (cong (_⊕ d) (⊕-comm a c)) (⊕-assoc c a d))

  interchange : ∀ a c d e → (a ⊕ c) ⊕ (d ⊕ e) ≡ (a ⊕ d) ⊕ (c ⊕ e)
  interchange a c d e = trans (⊕-assoc a c (d ⊕ e))
    (trans (cong (a ⊕_) (swap c d e)) (sym (⊕-assoc a d (c ⊕ e))))

  ⊕-identityʳ : ∀ x → x ⊕ 𝟎 ≡ x
  ⊕-identityʳ x = trans (⊕-comm x 𝟎) (⊕-identityˡ x)

  ⊙-𝟎 : ∀ s → s ⊙ 𝟎 ≡ 𝟎
  ⊙-𝟎 s = trans (cong (s ⊙_) (sym (⊙-zero 𝟎))) (trans (sym (⊙-assoc s 0ℚ 𝟎))
    (trans (cong (_⊙ 𝟎) (Q.*-zeroʳ s)) (⊙-zero 𝟎)))

  ---------------------------------------------------------------------
  -- Lists of weighted points

  ⟦++⟧ : ∀ {W} (xs ys : List (Item W)) → ⟦ xs ++ ys ⟧ ≡ ⟦ xs ⟧ ⊕ ⟦ ys ⟧
  ⟦++⟧ [] ys = sym (⊕-identityˡ _)
  ⟦++⟧ (i ∷ xs) ys = trans (cong (w i ⊙ pt i ⊕_) (⟦++⟧ xs ys)) (sym (⊕-assoc _ _ _))

  mass++ : ∀ {W} (xs ys : List (Item W)) → mass (xs ++ ys) ≡ mass xs + mass ys
  mass++ [] ys = sym (Q.+-identityˡ _)
  mass++ (i ∷ xs) ys = trans (cong (w i +_) (mass++ xs ys)) (sym (Q.+-assoc (w i) (mass xs) (mass ys)))

  mapItem : ∀ {W V} → (∀ {p} → W p → V p) → Item W → Item V
  mapItem g (item s n p m) = item s n p (g m)

  ⟦map⟧ : ∀ {W V} (g : ∀ {p} → W p → V p) (ws : List (Item W)) → ⟦ map (mapItem {W} {V} g) ws ⟧ ≡ ⟦ ws ⟧
  ⟦map⟧ g [] = refl
  ⟦map⟧ g (i ∷ ws) = cong (w i ⊙ pt i ⊕_) (⟦map⟧ g ws)

  mass-map : ∀ {W V} (g : ∀ {p} → W p → V p) (ws : List (Item W)) → mass (map (mapItem {W} {V} g) ws) ≡ mass ws
  mass-map g [] = refl
  mass-map g (i ∷ ws) = cong (w i +_) (mass-map g ws)

  -- scaling all weights by s ≥ 0
  scaleL : ∀ {W} (s : ℚ) → 0ℚ ≤ s → List (Item W) → List (Item W)
  scaleL s ns [] = []
  scaleL s ns (i ∷ r) = item (s * w i) (nn* ns (nn i)) (pt i) (mem i) ∷ scaleL s ns r

  ⟦scaleL⟧ : ∀ {W} s (ns : 0ℚ ≤ s) (ws : List (Item W)) → ⟦ scaleL s ns ws ⟧ ≡ s ⊙ ⟦ ws ⟧
  ⟦scaleL⟧ s ns [] = sym (⊙-𝟎 s)
  ⟦scaleL⟧ s ns (i ∷ r) =
    trans (cong₂ _⊕_ (⊙-assoc s (w i) (pt i)) (⟦scaleL⟧ s ns r)) (sym (⊙-distribˡ s _ _))

  mass-scaleL : ∀ {W} s (ns : 0ℚ ≤ s) (ws : List (Item W)) → mass (scaleL s ns ws) ≡ s * mass ws
  mass-scaleL s ns [] = sym (Q.*-zeroʳ s)
  mass-scaleL s ns (i ∷ r) =
    trans (cong (s * w i +_) (mass-scaleL s ns r)) (sym (Q.*-distribˡ-+ s (w i) (mass r)))

  ---------------------------------------------------------------------
  -- Generators, monotonicity, emptiness

  gen : ∀ {W x} → W x → Conv W x
  gen {x = x} m = item 1ℚ nn1 x m ∷ [] , Q.+-identityʳ 1ℚ , trans (cong (_⊕ 𝟎) (⊙-one x)) (⊕-identityʳ x)

  conv-mono : ∀ {W V} → (∀ {p} → W p → V p) → ∀ {x} → Conv W x → Conv V x
  conv-mono {W} {V} g (ws , m , e) = map (mapItem {W} {V} g) ws , trans (mass-map g ws) m , trans (⟦map⟧ g ws) e

  conv-empty : ∀ {x} → Conv (λ _ → ⊥) x → ⊥
  conv-empty ([] , () , _)
  conv-empty (i ∷ ws , m , e) = mem i

  ---------------------------------------------------------------------
  -- Flattening: Conv (Conv W) ⊆ Conv W

  flat : ∀ {W} → List (Item (Conv W)) → List (Item W)
  flat [] = []
  flat (i ∷ r) = scaleL (w i) (nn i) (proj₁ (mem i)) ++ flat r

  ⟦flat⟧ : ∀ {W} (ws : List (Item (Conv W))) → ⟦ flat ws ⟧ ≡ ⟦ ws ⟧
  ⟦flat⟧ [] = refl
  ⟦flat⟧ (i ∷ r) = trans (⟦++⟧ (scaleL (w i) (nn i) (proj₁ (mem i))) (flat r))
    (cong₂ _⊕_ (trans (⟦scaleL⟧ (w i) (nn i) (proj₁ (mem i)))
                      (cong (w i ⊙_) (proj₂ (proj₂ (mem i)))))
               (⟦flat⟧ r))

  mass-flat : ∀ {W} (ws : List (Item (Conv W))) → mass (flat ws) ≡ mass ws
  mass-flat [] = refl
  mass-flat (i ∷ r) = trans (mass++ (scaleL (w i) (nn i) (proj₁ (mem i))) (flat r))
    (cong₂ _+_ (trans (mass-scaleL (w i) (nn i) (proj₁ (mem i)))
                      (trans (cong (w i *_) (proj₁ (proj₂ (mem i)))) (Q.*-identityʳ (w i))))
               (mass-flat r))

  conv-idem : ∀ {W x} → Conv (Conv W) x → Conv W x
  conv-idem (ws , m , e) = flat ws , trans (mass-flat ws) m , trans (⟦flat⟧ ws) e

  ---------------------------------------------------------------------
  -- Mixing

  conv-mix : ∀ {W x y} s t → (ns : 0ℚ ≤ s) (nt : 0ℚ ≤ t) → s + t ≡ 1ℚ →
    Conv W x → Conv W y → Conv W (s ⊙ x ⊕ t ⊙ y)
  conv-mix s t ns nt st (ws , mw , ew) (vs , mv , ev) =
    scaleL s ns ws ++ scaleL t nt vs
    , trans (mass++ (scaleL s ns ws) (scaleL t nt vs))
        (trans (cong₂ _+_ (trans (mass-scaleL s ns ws) (trans (cong (s *_) mw) (Q.*-identityʳ s)))
                          (trans (mass-scaleL t nt vs) (trans (cong (t *_) mv) (Q.*-identityʳ t)))) st)
    , trans (⟦++⟧ (scaleL s ns ws) (scaleL t nt vs))
        (cong₂ _⊕_ (trans (⟦scaleL⟧ s ns ws) (cong (s ⊙_) ew)) (trans (⟦scaleL⟧ t nt vs) (cong (t ⊙_) ev)))

  -- A nonnegative combination of positive mass m, scaled by 1/m, has mass 1.
  conv-normalize : ∀ {W} (ws : List (Item W)) (κ : ℚ) (nk : 0ℚ ≤ κ) → κ * mass ws ≡ 1ℚ →
    Conv W (κ ⊙ ⟦ ws ⟧)
  conv-normalize ws κ nk km = scaleL κ nk ws , trans (mass-scaleL κ nk ws) km , ⟦scaleL⟧ κ nk ws

  ---------------------------------------------------------------------
  -- Images

  Image : (P → P) → (P → Set) → P → Set
  Image g W z = Σ P λ p → W p × g p ≡ z

  imgs : ∀ {W} (g : P → P) → List (Item W) → List (Item (Image g W))
  imgs g [] = []
  imgs g (i ∷ r) = item (w i) (nn i) (g (pt i)) (pt i , mem i , refl) ∷ imgs g r

  mass-imgs : ∀ {W} (g : P → P) (ws : List (Item W)) → mass (imgs g ws) ≡ mass ws
  mass-imgs g [] = refl
  mass-imgs g (i ∷ r) = cong (w i +_) (mass-imgs g r)

  -- an image law: g respects convex combinations
  conv-image : ∀ {W x} (g : P → P) →
    (∀ (ws : List (Item W)) → mass ws ≡ 1ℚ → ⟦ imgs g ws ⟧ ≡ g ⟦ ws ⟧) →
    Conv W x → Conv (Image g W) (g x)
  conv-image g law (ws , m , e) =
    imgs g ws , trans (mass-imgs g ws) m , trans (law ws m) (cong g e)

  ⟦imgs-⊕⟧ : ∀ {W} (a : P) (ws : List (Item W)) → ⟦ imgs (a ⊕_) ws ⟧ ≡ mass ws ⊙ a ⊕ ⟦ ws ⟧
  ⟦imgs-⊕⟧ a [] = sym (trans (cong (_⊕ 𝟎) (⊙-zero a)) (⊕-identityˡ 𝟎))
  ⟦imgs-⊕⟧ a (i ∷ r) =
    trans (cong₂ _⊕_ (⊙-distribˡ (w i) a (pt i)) (⟦imgs-⊕⟧ a r))
      (trans (interchange (w i ⊙ a) (w i ⊙ pt i) (mass r ⊙ a) ⟦ r ⟧)
             (cong (_⊕ (w i ⊙ pt i ⊕ ⟦ r ⟧)) (sym (⊙-distribʳ (w i) (mass r) a))))

  translate-law : ∀ {W} (a : P) (ws : List (Item W)) → mass ws ≡ 1ℚ → ⟦ imgs (a ⊕_) ws ⟧ ≡ a ⊕ ⟦ ws ⟧
  translate-law a ws m = trans (⟦imgs-⊕⟧ a ws) (cong₂ _⊕_ (trans (cong (_⊙ a) m) (⊙-one a)) refl)

  -- translation
  conv-translate : ∀ {W x} (a : P) → Conv W x → Conv (Image (a ⊕_) W) (a ⊕ x)
  conv-translate a = conv-image (a ⊕_) (translate-law a)

  -- Replace each generator p by a combination of V with value g p.
  conv-bind : ∀ {W V x} (g : P → P) →
    (∀ (ws : List (Item W)) → mass ws ≡ 1ℚ → ⟦ imgs g ws ⟧ ≡ g ⟦ ws ⟧) →
    (∀ {p} → W p → Conv V (g p)) → Conv W x → Conv V (g x)
  conv-bind {V = V} g law h c =
    conv-idem (conv-mono (λ {z} → pick z) (conv-image g law c))
    where
    pick : ∀ z → Image g _ z → Conv V z
    pick z (p , m , e) = subst (Conv V) e (h m)

  ⟦imgs-⊙⟧ : ∀ {W} (s : ℚ) (ws : List (Item W)) → ⟦ imgs (s ⊙_) ws ⟧ ≡ s ⊙ ⟦ ws ⟧
  ⟦imgs-⊙⟧ s [] = sym (⊙-𝟎 s)
  ⟦imgs-⊙⟧ s (i ∷ r) =
    trans (cong₂ _⊕_ (trans (sym (⊙-assoc (w i) s (pt i)))
                        (trans (cong (_⊙ pt i) (Q.*-comm (w i) s)) (⊙-assoc s (w i) (pt i))))
                      (⟦imgs-⊙⟧ s r))
          (sym (⊙-distribˡ s _ _))

  -- scaling by any rational s (s = −1 is reflection)
  conv-scale : ∀ {W x} (s : ℚ) → Conv W x → Conv (Image (s ⊙_) W) (s ⊙ x)
  conv-scale {W} s = conv-image (s ⊙_) (λ ws _ → ⟦imgs-⊙⟧ s ws)

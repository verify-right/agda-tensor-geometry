{-# OPTIONS --safe --without-K #-}
-- Nonnegativity of e along the A.9 cut tree, over an ordered abelian group G
-- of lengths (Arithmetic.CutTreeValid is the case G = ℚ).
--
-- Eto, The Integers We Thought We Knew, Lemma A.9 and Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- For a node Z with cut c, Lemma A.8 gives e(Z⁺) + e(Z⁻) ≤ e(Z), and
-- Corollary A.4(c) with Theorem A.6(a) give e(Z±) = e(Y±). `Node c` lists
-- exactly the facts a node needs beyond the combinatorics of
-- Arithmetic.CutTree: the fields of Arithmetic.FiniteHullBound.CutWitness,
-- the seam extremes E ⊆ K, Y± nonempty, every site of Z± in the hull of Y±,
-- and w Z± = w Y± (Theorem A.6(a)).
--
-- Proved here: δ Z± = δ Y± from the hull facts (`e-hull`), the split
-- e(Y⁺) + e(Y⁻) ≤ e(Z) (`node-split`), and e ≥ 0 at the root of a
-- valid tree (`nonneg`).
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutTreeValidG {n : ℕ} where

open import Arithmetic.CutMasks using (closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutStep {n} using (module Setting)
open import Arithmetic.CutTree {n}
open import Arithmetic.CutTreeMeasure using (Y⁺; Y⁻)
open import Arithmetic.CutTreeSides using (Y⁺-⊆; Y⁻-⊆)
open import Arithmetic.FiniteHullBound {n} using (module OverG)
open import Arithmetic.HullCutPrice {n} using (module Price)
open import Arithmetic.Intersecting {n} using (module Prices)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.Fin.Subset.Properties using (q⊆p∪q)
open import Level using () renaming (zero to lzero)
open import Data.Vec.Base using (replicate)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Arithmetic.CutMasks using (0s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)

private
  Mask = Subset n
  Site = Fin n

module OnTreesG (G : OrderedAbelianGroup lzero lzero)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Mask → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (w : Mask → V) where

  module O = OverG G δ sub point grows cancel w
  open O using (CutWitness; cut-split)
  open O.St using (e; Hull; Between; d)
  private
    module P = Price commutativeMonoid _≤_ ≤-reflexive ≤-trans
      +-mono-≤ δ sub point grows cancel ≤-antisym

  -- Hull invariance of the excess: Y ⊆ X ⊆ hull Y and w X = w Y give e X = e Y.
  e-hull : ∀ {X Y} → Nonempty Y → Y ⊆ X → (∀ {z} → z ∈ X → Hull Y z) →
    w X ≡ w Y → e X ≡ e Y
  e-hull {X} {Y} (y , y∈) Y⊆X cert wXY = cong₂- wXY δXY
    where
    ne-X : Nonempty X
    ne-X = y , Y⊆X y∈
    module H = P.Cut (replicate n 0s) Y X (y , y∈) cert
    δXY : δ X ≡ δ Y
    δXY = ≤-antisym
      (≤-trans (grows ne-X (q⊆p∪q Y X)) (≤-reflexive H.hull-price))
      (grows (y , y∈) Y⊆X)
    cong₂- : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a - b ≡ a′ - b′
    cong₂- refl refl = refl

  -- The facts one node of the tree needs.
  record Node {Z : Mask} (c : Cut Z) : Set where
    open Cut c
    field
      C : Mask
      ne : Nonempty Z
      cert : ∀ {z} → z ∈ C → Hull Z z
      p q : Site
      pk : p ∈ meet ss Z C
      qk : q ∈ meet ss Z C
      line : ∀ {z} → z ∈ meet ss Z C → Between p z q
      widths : w (closedSide⁺ ss Z C) + w (closedSide⁻ ss Z C)
             ≡ w (Z ∪ C) + w (meet ss Z C)
      hull-w : w (Z ∪ C) ≡ w Z
      flat-w : w (meet ss Z C) ≡ d p q
      E⊆K : E ⊆ meet ss Z C
      ne⁺ : Nonempty (Y⁺ ss Z E)
      ne⁻ : Nonempty (Y⁻ ss Z E)
      hull⁺ : ∀ {z} → z ∈ closedSide⁺ ss Z C → Hull (Y⁺ ss Z E) z
      hull⁻ : ∀ {z} → z ∈ closedSide⁻ ss Z C → Hull (Y⁻ ss Z E) z
      w⁺ : w (closedSide⁺ ss Z C) ≡ w (Y⁺ ss Z E)
      w⁻ : w (closedSide⁻ ss Z C) ≡ w (Y⁻ ss Z E)

  -- A.9 inductive step: e(Y⁺) + e(Y⁻) ≤ e(Z).
  node-split : ∀ {Z} (c : Cut Z) → Node c → (e (Y⁺ᶜ c) + e (Y⁻ᶜ c)) ≤ e Z
  node-split {Z} c N = ≤-trans
    (≤-reflexive (cong₂+ (sym e⁺) (sym e⁻)))
    (cut-split W)
    where
    open Cut c
    open Node N
    cong₂+ : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    cong₂+ refl refl = refl
    e⁺ : e (closedSide⁺ ss Z C) ≡ e (Y⁺ ss Z E)
    e⁺ = e-hull ne⁺ (Y⁺-⊆ ss Z C E E⊆K) hull⁺ w⁺
    e⁻ : e (closedSide⁻ ss Z C) ≡ e (Y⁻ ss Z E)
    e⁻ = e-hull ne⁻ (Y⁻-⊆ ss Z C E E⊆K) hull⁻ w⁻
    W : CutWitness Z (closedSide⁺ ss Z C) (closedSide⁻ ss Z C)
    W = record
      { ss = ss ; C = C ; ne = ne ; cert = cert ; p = p ; q = q ; pk = pk
      ; qk = qk ; line = line ; plus = refl ; minus = refl ; widths = widths
      ; hull-w = hull-w ; flat-w = flat-w }

  -- A tree is valid when every node carries its facts and every leaf is
  -- nonnegative.
  data Valid : ∀ {Z} → CutTree Z → Set where
    vleaf : ∀ {Z} → 0# ≤ e Z → Valid (leaf Z)
    vnode : ∀ {Z} {c : Cut Z} {l r} → Node c → Valid l → Valid r → Valid (node c l r)

  nonneg : ∀ {Z} {t : CutTree Z} → Valid t → 0# ≤ e Z
  nonneg (vleaf h) = h
  nonneg (vnode {c = c} N vl vr) = ≤-trans
    (≤-trans (≤-reflexive (sym (+-identityʳ 0#)))
      (+-mono-≤ (nonneg vl) (nonneg vr)))
    (node-split c N)

  -- The tree built by recursion on |Z| is valid when the input supplies the
  -- node facts and leaf bounds for every set the chooser visits.
  module Built (choose : ∀ Z → Maybe (Cut Z))
    (node-ok : ∀ Z (c : Cut Z) → choose Z ≡ just c → Node c)
    (leaf-ok : ∀ Z → choose Z ≡ nothing → 0# ≤ e Z) where

    built : ∀ Z → Σ (CutTree Z) Valid
    built = buildWith choose Valid (λ Z eq → vleaf (leaf-ok Z eq))
      (λ Z c eq vl vr → vnode (node-ok Z c eq) vl vr)

    -- A.9: e(Z) ≥ 0 for every Z.
    e-nonneg : ∀ Z → 0# ≤ e Z
    e-nonneg Z = nonneg (proj₂ (built Z))

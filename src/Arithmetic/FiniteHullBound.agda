{-# OPTIONS --safe --without-K #-}
-- Composition of cutting steps along a finite decomposition (queue item G9).
--
-- Eto, The Integers We Thought We Knew, A.6-A.10 (finite supporting cuts):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Consumers:
--   Arithmetic.CutInduction   needs  0 ≤ e(leaf a)  and  e l + e r ≤ e(join l r);
--   Arithmetic.SupportingCuts needs the same two facts plus a Chain.
-- Here e t = w(region t) - δ(region t) for a labelling `region` of a binary
-- tree by site sets. The split inequality at each join is the output of
-- Arithmetic.CutStep.cutting, so every open hypothesis of that module is a
-- field of `CutWitness`; `Decomposition` collects one witness per join and a
-- nonnegativity proof per leaf.
--
-- Nothing is assumed about a target: the Euclidean calibration (H5) stays a
-- hypothesis of the client. Degenerate leaves (a single site of zero width)
-- have e = 0 and are handled by `point-leaf`; empty leaves must supply their
-- own nonnegativity, because δ is only constrained on nonempty sets.
open import Data.Nat.Base using (ℕ)
module Arithmetic.FiniteHullBound {n : ℕ} where

open import Arithmetic.CutStep {n} using (module Setting)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.Intersecting {n} using (module Prices)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; trans; cong)

private
  Mask = Subset n
  Site = Fin n

module Over
  (δ : Mask → ℚ)
  (sub : Prices.Intersecting (Q.+-0-commutativeMonoid) _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0ℚ)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel (Q.+-0-commutativeMonoid) _≤_ Q.≤-reflexive Q.≤-trans Q.+-mono-≤ δ)
  (w : Mask → ℚ) where

  module St = Setting δ sub point grows cancel w
  open St using (e; Hull; Between; d)

  -- The open hypotheses of one cutting step, with its two pieces named.
  record CutWitness (Z Z⁺ Z⁻ : Mask) : Set where
    field
      ss    : Vec Sign n
      C     : Mask
      ne    : Nonempty Z
      cert  : ∀ {z} → z ∈ C → Hull Z z
      p q   : Site
      pk    : p ∈ meet ss Z C
      qk    : q ∈ meet ss Z C
      line  : ∀ {z} → z ∈ meet ss Z C → Between p z q
      plus  : Z⁺ ≡ closedSide⁺ ss Z C
      minus : Z⁻ ≡ closedSide⁻ ss Z C
      widths : w (closedSide⁺ ss Z C) + w (closedSide⁻ ss Z C)
             ≡ w (Z ∪ C) + w (meet ss Z C)
      hull-w : w (Z ∪ C) ≡ w Z
      flat-w : w (meet ss Z C) ≡ d p q

  -- e(Z⁺) + e(Z⁻) ≤ e(Z).
  cut-split : ∀ {Z Z⁺ Z⁻} → CutWitness Z Z⁺ Z⁻ → (e Z⁺ + e Z⁻) ≤ e Z
  cut-split {Z} {Z⁺} {Z⁻} W =
    subst (λ X → (e X + e Z⁻) ≤ e Z) (sym plus)
      (subst (λ X → (e (closedSide⁺ ss Z C) + e X) ≤ e Z) (sym minus)
        (St.Step.cutting ss Z C ne cert p q pk qk line widths hull-w flat-w))
    where open CutWitness W

  -- Leaves of zero width on one site have e = 0.
  point-leaf : ∀ {X i} → X ≡ ⁅ i ⁆ → w X ≡ 0ℚ → 0ℚ ≤ e X
  point-leaf {i = i} refl wz = Q.≤-reflexive (sym
    (trans (cong (λ x → x - δ ⁅ i ⁆) wz) (cong (λ y → 0ℚ - y) (point i))))

  -- Any leaf whose width dominates its price.
  bound-leaf : ∀ {X} → δ X ≤ w X → 0ℚ ≤ e X
  bound-leaf {X} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ (δ X))))
    (Q.+-monoˡ-≤ (- δ X) h)

  open import Arithmetic.SupportingCuts
    _+_ _≤_ 0ℚ Q.≤-refl Q.≤-trans
    (λ x {y} {z} h → Q.+-monoʳ-≤ x h) (λ {x} {y} z h → Q.+-monoˡ-≤ z h)
    Q.+-identityʳ Q.+-comm
    (λ {x} {y} {z} eq le → subst (_≤ z) eq le)
    (λ {x} {y} {z} eq le → subst (x ≤_) eq le)
    public using (Tree; leaf; join; Chain; here; keepˡ; keepʳ; skip)
    renaming (supporting to supporting′; nonnegative to nonnegative′)

  -- A finite binary decomposition: `region` labels the nodes of a tree by
  -- site sets, with one cutting witness per join (the parent is cut into the
  -- labels of its children) and nonnegativity of e at every leaf.
  record Decomposition (A : Set) (region : Tree A → Mask) : Set where
    field
      join-cut : ∀ l r → CutWitness (region (join l r)) (region l) (region r)
      leaf-nonneg : ∀ a → 0ℚ ≤ e (region (leaf a))

  module _ {A : Set} {region : Tree A → Mask} (D : Decomposition A region) where
    private
      E : Tree A → ℚ
      E t = e (region t)
      open Decomposition D
      split : ∀ l r → (E l + E r) ≤ E (join l r)
      split l r = cut-split (join-cut l r)

    -- Every node of the decomposition has nonnegative excess.
    nonnegative : ∀ t → 0ℚ ≤ E t
    nonnegative = nonnegative′ E leaf-nonneg split

    -- The target region of a chain of kept or skipped cuts has excess at
    -- most that of the initial region.
    supporting : ∀ {target initial} → Chain E target initial → E target ≤ E initial
    supporting = supporting′ E leaf-nonneg split

  -- Local form: only the joins that occur in the tree carry witnesses.
  -- `Valid t` is the decomposition witness required for the tree t.
  module Local {A : Set} (region : Tree A → Mask) where
    private E = λ t → e (region t)

    data Valid : Tree A → Set where
      vleaf : ∀ a → 0ℚ ≤ E (leaf a) → Valid (leaf a)
      vjoin : ∀ {l r} → CutWitness (region (join l r)) (region l) (region r) →
              Valid l → Valid r → Valid (join l r)

    nonneg : ∀ {t} → Valid t → 0ℚ ≤ E t
    nonneg (vleaf a h) = h
    nonneg (vjoin {l} {r} W vl vr) = Q.≤-trans
      (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ 0ℚ)))
        (Q.+-mono-≤ (nonneg vl) (nonneg vr)))
      (cut-split W)

    -- Discarding a nonnegative sibling.
    retainˡ-v : ∀ {l r} → Valid (join l r) → 0ℚ ≤ E r → E l ≤ E (join l r)
    retainˡ-v {l} {r} (vjoin W _ _) r≥0 = Q.≤-trans
      (Q.≤-reflexive (sym (Q.+-identityʳ (E l))))
      (Q.≤-trans (Q.+-monoʳ-≤ (E l) r≥0) (cut-split W))

    retainʳ-v : ∀ {l r} → Valid (join l r) → 0ℚ ≤ E l → E r ≤ E (join l r)
    retainʳ-v {l} {r} (vjoin W _ _) l≥0 = Q.≤-trans
      (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ (E r))))
        (Q.+-monoˡ-≤ (E r) l≥0))
      (cut-split W)

    valid-left : ∀ {l r} → Valid (join l r) → Valid l
    valid-left (vjoin _ vl _) = vl

    valid-right : ∀ {l r} → Valid (join l r) → Valid r
    valid-right (vjoin _ _ vr) = vr

    -- A chain whose skipped steps carry a valid intermediate tree, so that
    -- the induction never leaves the valid part of the decomposition.
    data ValidChain : Tree A → Tree A → Set where
      here  : ∀ {t} → ValidChain t t
      keepˡ : ∀ {l r t} → 0ℚ ≤ E r → ValidChain t l → ValidChain t (join l r)
      keepʳ : ∀ {l r t} → 0ℚ ≤ E l → ValidChain t r → ValidChain t (join l r)
      skip  : ∀ {s u t} → Valid u → E u ≤ E s → ValidChain t u → ValidChain t s

    supporting-v : ∀ {target initial} → Valid initial → ValidChain target initial →
      E target ≤ E initial
    supporting-v v here = Q.≤-refl
    supporting-v v (keepˡ r≥0 c) =
      Q.≤-trans (supporting-v (valid-left v) c) (retainˡ-v v r≥0)
    supporting-v v (keepʳ l≥0 c) =
      Q.≤-trans (supporting-v (valid-right v) c) (retainʳ-v v l≥0)
    supporting-v v (skip vu le c) = Q.≤-trans (supporting-v vu c) le

    -- A full Decomposition validates every tree, and a ValidChain forgets to
    -- a Chain, so `supporting` (global) recovers `supporting-v`.
    module _ (D : Decomposition A region) where
      valid : ∀ t → Valid t
      valid (leaf a) = vleaf a (Decomposition.leaf-nonneg D a)
      valid (join l r) = vjoin (Decomposition.join-cut D l r) (valid l) (valid r)

      forget : ∀ {t s} → ValidChain t s → Chain E t s
      forget here = here
      forget (keepˡ h c) = keepˡ h (forget c)
      forget (keepʳ h c) = keepʳ h (forget c)
      forget (skip _ le c) = skip le (forget c)

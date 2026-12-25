{-# OPTIONS --safe --without-K #-}

-- Laws of the rank of an object at a test and a placement.
-- The cut selected by a test f and a placement y has the bit list
-- `tabulate (f ∘ y)`. It depends on f, y and the arity k + 1, not on the object.
-- Objects can then be compared at the same cut, so the cut-rank laws
-- (monotone, multiplicative, zero, positive, wire) apply directly.
open import Data.Nat.Base using (ℕ)

module Arithmetic.PreflatPositionLaws (k : ℕ) where

open import Data.Nat.Base using (zero; suc; _≤_) renaming (_*_ to _×ₙ_)
open import Data.Bool.Base using (Bool; true; false; not; _∨_)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.Fin.Base as F using (Fin; cast)
open import Data.List.Base using (List; []; _∷_; length; tabulate; any)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)
open import Arithmetic.CutRank using (bits)
open import Arithmetic.TensorFlattening using (Sel)
open import Arithmetic.TensorFlatteningPure using (rk-positive)
open import Arithmetic.RankPriceKron using (rk-zero)
open import Arithmetic.UnitCutRank using (hasT; hasF)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k
  using (Obj; module Obj; IsZeroᵒ; _≲ᵒ_; _⊗ᵒ_; ⟨_⟩ᵒ)
open Obj using (shape; arity; tensor)
open import Arithmetic.PreflatCutRank k
open import Arithmetic.PreflatPosition k
open import Arithmetic.PreflatSiteRank k using (siteRank; member)
open import Arithmetic.ConvexSplit using (Point)

------------------------------------------------------------------------
-- The selected bits depend only on the test, the placement and the arity.

bits-select : ∀ ds n (e : length ds ≡ n) (g : Fin n → Bool) →
  bits (select ds (g ∘ cast e)) ≡ tabulate g
bits-select []       _                 refl g = refl
bits-select (d ∷ ds) .(suc (length ds)) refl g =
  cong (g F.zero ∷_) (bits-select ds (length ds) refl (g ∘ F.suc))

-- The cut of rank-at.
cut-at : ∀ {P} → (P → Bool) → Place P → (X : Obj) → Sel (shape X)
cut-at test y X = select (shape X) (test ∘ y ∘ cast (arity X))

rank-at-cut : ∀ {P} (test : P → Bool) (y : Place P) X →
  rank-at test y X ≡ rankᶜ X (cut-at test y X)
rank-at-cut test y X = refl

bits-cut : ∀ {P} (test : P → Bool) (y : Place P) X →
  bits (cut-at test y X) ≡ tabulate (test ∘ y)
bits-cut test y X = bits-select (shape X) (suc k) (arity X) (test ∘ y)

bits-cut-agree : ∀ {P} (test : P → Bool) (y : Place P) X Y →
  bits (cut-at test y X) ≡ bits (cut-at test y Y)
bits-cut-agree test y X Y = trans (bits-cut test y X) (sym (bits-cut test y Y))

------------------------------------------------------------------------
-- Laws

module _ {P : Set} (test : P → Bool) (y : Place P) where

  rank-at-mono : ∀ {X Y} → X ≲ᵒ Y → rank-at test y X ≤ rank-at test y Y
  rank-at-mono {X} {Y} r =
    rank-restrict-cut {X} {Y} r (cut-at test y Y) (cut-at test y X) (bits-cut-agree test y X Y)

  rank-at-⊗ : ∀ X Y → rank-at test y (X ⊗ᵒ Y) ≡ rank-at test y X ×ₙ rank-at test y Y
  rank-at-⊗ X Y = rank-kron-cutᵒ X Y (cut-at test y X) (cut-at test y Y) (cut-at test y (X ⊗ᵒ Y))
    (bits-cut-agree test y Y X) (bits-cut-agree test y (X ⊗ᵒ Y) X)

  rank-at-zero : ∀ {X} → IsZeroᵒ X → rank-at test y X ≡ 0
  rank-at-zero {X} z = rk-zero (cut-at test y X) (tensor X) z

  rank-at-positive : ∀ {X} → ¬ IsZeroᵒ X → 1 ≤ rank-at test y X
  rank-at-positive {X} nz = rk-positive (cut-at test y X) (tensor X) nz

------------------------------------------------------------------------
-- Wire: a test separating two legs.

private
  hasT-bits : ∀ {m ds} (b : Sel ds) → hasT {m} {ds} b ≡ any id (bits b)
  hasT-bits {_} {[]}    tt          = refl
  hasT-bits {_} {_ ∷ _} (true  , b) = refl
  hasT-bits {m} {_ ∷ _} (false , b) = hasT-bits {m} b

  hasF-bits : ∀ {m ds} (b : Sel ds) → hasF {m} {ds} b ≡ any not (bits b)
  hasF-bits {_} {[]}    tt          = refl
  hasF-bits {m} {_ ∷ _} (true  , b) = hasF-bits {m} b
  hasF-bits {_} {_ ∷ _} (false , b) = refl

  any-tabulate : ∀ {n} (p : Bool → Bool) (g : Fin n → Bool) (i : Fin n) →
    p (g i) ≡ true → any p (tabulate g) ≡ true
  any-tabulate p g F.zero    e = cong (_∨ any p (tabulate (g ∘ F.suc))) e
  any-tabulate p g (F.suc i) e =
    trans (cong (p (g F.zero) ∨_) (any-tabulate p (g ∘ F.suc) i e)) (∨-zeroʳ (p (g F.zero)))

rank-at-wire : ∀ {P} (test : P → Bool) (y : Place P) (m : ℕ) (i j : Leg) →
  test (y i) ≡ true → test (y j) ≡ false → rank-at test y ⟨ m ⟩ᵒ ≡ m
rank-at-wire test y m i j ti fj = rank-unitᵒ m (cut-at test y ⟨ m ⟩ᵒ)
  (trans (hasT-bits {m} (cut-at test y ⟨ m ⟩ᵒ)) (trans (cong (any id) (bits-cut test y ⟨ m ⟩ᵒ)) (any-tabulate id (test ∘ y) i ti)))
  (trans (hasF-bits {m} (cut-at test y ⟨ m ⟩ᵒ)) (trans (cong (any not) (bits-cut test y ⟨ m ⟩ᵒ)) (any-tabulate not (test ∘ y) j (cong not fj))))

------------------------------------------------------------------------
-- Site ranks: the test is membership in a list of sites.

module _ (y : Place Point) (L : List Point) where

  siteRank-mono : ∀ {X Y} → X ≲ᵒ Y → siteRank y X L ≤ siteRank y Y L
  siteRank-mono {X} {Y} = rank-at-mono {Point} (member L) y {X} {Y}

  siteRank-⊗ : ∀ X Y → siteRank y (X ⊗ᵒ Y) L ≡ siteRank y X L ×ₙ siteRank y Y L
  siteRank-⊗ X Y = rank-at-⊗ {Point} (member L) y X Y

  siteRank-zero : ∀ {X} → IsZeroᵒ X → siteRank y X L ≡ 0
  siteRank-zero {X} = rank-at-zero {Point} (member L) y {X}

  siteRank-positive : ∀ {X} → ¬ IsZeroᵒ X → 1 ≤ siteRank y X L
  siteRank-positive {X} = rank-at-positive {Point} (member L) y {X}

  siteRank-wire : ∀ m (i j : Leg) → member L (y i) ≡ true → member L (y j) ≡ false →
    siteRank y ⟨ m ⟩ᵒ L ≡ m
  siteRank-wire m = rank-at-wire {Point} (member L) y m

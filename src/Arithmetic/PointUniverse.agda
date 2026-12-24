{-# OPTIONS --safe --without-K #-}
-- Masks over a finite universe of distinct rational points.
--
-- A universe is a vector pts of points of ℚ² with distinct entries. A list
-- L of points becomes the mask `maskOf pts L` whose site i is inside when
-- pts[i] occurs in L. This module proves that the construction
--   * locates exactly the points of L that are in the universe;
--   * commutes with the parts of a list cut by a sign function:
--       maskOf (part s sg Z) = part s (map sg pts) (maskOf Z)
--     (the open sides and the line of Arithmetic.CutTreeMeasure);
--   * sends concatenation to union: maskOf (A ++ B) = maskOf A ∪ maskOf B;
--   * does not increase cardinality: ∣ maskOf L ∣ ≤ |L|;
--   * has at least k sites when L has k distinct points of the universe.
-- Arithmetic.PointCutFlatten uses it to turn a tree of point lists into
-- an Arithmetic.CutTree over Fin N.
module Arithmetic.PointUniverse where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Arithmetic.CutSeamSites using (Located)
open import Arithmetic.CutTreeMeasure using (isSide; size-∪) renaming (part to partM)
open import Arithmetic.PointCutTree using (ins; part; open⁺; online; open⁻)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Bool.Properties using (∧-zeroʳ; ∨-assoc; ∨-commutativeMonoid; ∧-distribʳ-∨)
open import Algebra.FoldMap as FoldMap using (rules)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; _∈_; _∪_; _∩_; inside; outside; ∣_∣)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_; ∃)
import Data.Product.Properties as ×
import Data.Rational.Properties as Q
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; zipWith)
import Data.Vec.Properties as V
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

_≟P_ : (p q : Point) → Dec (p ≡ q)
_≟P_ = ×.≡-dec Q._≟_ Q._≟_

-- Membership as a Bool.
memSide : Point → List Point → Bool
memSide q [] = false
memSide q (x ∷ xs) = does (q ≟P x) ∨ memSide q xs

memSide-sound : ∀ {q L} → memSide q L ≡ true → q ∈ˡ L
memSide-sound {q} {x ∷ L} h = go (q ≟P x) h
  where
  go : ∀ {q x L} (d : Dec (q ≡ x)) → does d ∨ memSide q L ≡ true → q ∈ˡ (x ∷ L)
  go {q} {x} {L} (yes refl) h = here refl
  go {q} {x} {L} (no _) h = there (memSide-sound h)

memSide-complete : ∀ {q L} → q ∈ˡ L → memSide q L ≡ true
memSide-complete {q} {x ∷ L} (here refl) = cong (_∨ memSide q L) (dec-true (q ≟P q) refl)
memSide-complete {q} {x ∷ L} (there m) = go {q} {x} {L} (q ≟P x) (memSide-complete m)
  where
  go : ∀ {q x L} (d : Dec (q ≡ x)) → memSide q L ≡ true → does d ∨ memSide q L ≡ true
  go (yes _) _ = refl
  go (no _) h = h

------------------------------------------------------------------------
-- memSide commutes with the parts of a cut list.

private
  yes-case : ∀ s t x r m → memSide x r ≡ m ∧ isSide s t → memSide x (ins s t x r) ≡ isSide s t
  yes-case ⊕ ⊕ x r m h = cong (_∨ memSide x r) (dec-true (x ≟P x) refl)
  yes-case 0s 0s x r m h = cong (_∨ memSide x r) (dec-true (x ≟P x) refl)
  yes-case ⊖ ⊖ x r m h = cong (_∨ memSide x r) (dec-true (x ≟P x) refl)
  yes-case ⊕ 0s x r m h = trans h (∧-zeroʳ m)
  yes-case ⊕ ⊖ x r m h = trans h (∧-zeroʳ m)
  yes-case 0s ⊕ x r m h = trans h (∧-zeroʳ m)
  yes-case 0s ⊖ x r m h = trans h (∧-zeroʳ m)
  yes-case ⊖ ⊕ x r m h = trans h (∧-zeroʳ m)
  yes-case ⊖ 0s x r m h = trans h (∧-zeroʳ m)

  no-case : ∀ s t q x r m i → (q ≡ x → ⊥) → memSide q r ≡ m ∧ i → memSide q (ins s t x r) ≡ m ∧ i
  no-case s t q x r m i ne h = go s t
    where
    ne′ : does (q ≟P x) ≡ false
    ne′ = dec-false (q ≟P x) ne
    go : ∀ s t → memSide q (ins s t x r) ≡ m ∧ i
    go ⊕ ⊕ = trans (cong (_∨ memSide q r) ne′) h
    go 0s 0s = trans (cong (_∨ memSide q r) ne′) h
    go ⊖ ⊖ = trans (cong (_∨ memSide q r) ne′) h
    go ⊕ 0s = h
    go ⊕ ⊖ = h
    go 0s ⊕ = h
    go 0s ⊖ = h
    go ⊖ ⊕ = h
    go ⊖ 0s = h

memSide-part : ∀ s sg q Z → memSide q (part s sg Z) ≡ memSide q Z ∧ isSide s (sg q)
memSide-part s sg q [] = refl
memSide-part s sg q (x ∷ Z) = go (q ≟P x) (memSide-part s sg q Z)
  where
  go : ∀ (d : Dec (q ≡ x)) → memSide q (part s sg Z) ≡ memSide q Z ∧ isSide s (sg q) →
    memSide q (ins s (sg x) x (part s sg Z)) ≡ (does d ∨ memSide q Z) ∧ isSide s (sg q)
  go (yes refl) ih = yes-case s (sg q) q (part s sg Z) (memSide q Z) ih
  go (no ne) ih = no-case s (sg x) q x (part s sg Z) (memSide q Z) (isSide s (sg q)) ne ih

memSide-++ : ∀ q A B → memSide q (A ++ B) ≡ memSide q A ∨ memSide q B
memSide-++ q = FoldMap.Laws.++-homo (CommutativeMonoid.monoid ∨-commutativeMonoid) {h = memSide q} (rules refl λ _ _ → refl)

------------------------------------------------------------------------
-- The mask of a list over a universe.

module _ {N : ℕ} (pts : Vec Point N) where

  maskOf : List Point → Subset N
  maskOf L = map (λ q → memSide q L) pts

  lookup-maskOf : ∀ L i → lookup (maskOf L) i ≡ memSide (lookup pts i) L
  lookup-maskOf L i = V.lookup-map i (λ q → memSide q L) pts

  -- The mask locates exactly the points of the universe that occur in L.
  located⇒∈ : ∀ {L p} → Located pts (maskOf L) p → p ∈ˡ L
  located⇒∈ {L} (i , in-L , refl) = memSide-sound (trans (sym (lookup-maskOf L i)) in-L)

  ∈⇒located : ∀ {L p} → p ∈ˡ L → (i : Fin N) → lookup pts i ≡ p → Located pts (maskOf L) p
  ∈⇒located {L} m i refl = i , trans (lookup-maskOf L i) (memSide-complete m) , refl

  -- Commutation with the parts of a cut.
  private
    map-∧ : ∀ {m} (f g : Point → Bool) (V : Vec Point m) →
      map (λ q → f q ∧ g q) V ≡ zipWith _∧_ (map f V) (map g V)
    map-∧ f g [] = refl
    map-∧ f g (v ∷ V) = cong ((f v ∧ g v) ∷_) (map-∧ f g V)

    map-∨ : ∀ {m} (f g : Point → Bool) (V : Vec Point m) →
      map (λ q → f q ∨ g q) V ≡ zipWith _∨_ (map f V) (map g V)
    map-∨ f g [] = refl
    map-∨ f g (v ∷ V) = cong ((f v ∨ g v) ∷_) (map-∨ f g V)

  maskOf-part : ∀ s sg Z → maskOf (part s sg Z) ≡ partM s (map sg pts) (maskOf Z)
  maskOf-part s sg Z =
    trans (V.map-cong (λ q → memSide-part s sg q Z) pts)
      (trans (map-∧ (λ q → memSide q Z) (λ q → isSide s (sg q)) pts)
        (cong (zipWith _∧_ (maskOf Z)) (V.map-∘ (isSide s) sg pts)))

  maskOf-++ : ∀ A B → maskOf (A ++ B) ≡ maskOf A ∪ maskOf B
  maskOf-++ A B = trans (V.map-cong (λ q → memSide-++ q A B) pts) (map-∨ (λ q → memSide q A) (λ q → memSide q B) pts)

------------------------------------------------------------------------
-- Cardinality of masks.

-- A site inside gives one element; two distinct sites inside give two.
1≤∣_∣ : ∀ {n} (M : Subset n) (i : Fin n) → lookup M i ≡ inside → 1 ≤ ∣ M ∣
1≤∣ inside ∷ M ∣ zero h = s≤s z≤n
1≤∣ outside ∷ M ∣ zero ()
1≤∣ inside ∷ M ∣ (suc i) h = N.≤-trans (1≤∣ M ∣ i h) (N.n≤1+n _)
1≤∣ outside ∷ M ∣ (suc i) h = 1≤∣ M ∣ i h

2≤∣_∣ : ∀ {n} (M : Subset n) (i j : Fin n) → (i ≡ j → ⊥) →
  lookup M i ≡ inside → lookup M j ≡ inside → 2 ≤ ∣ M ∣
2≤∣ inside ∷ M ∣ zero zero ne hi hj = ⊥-elim (ne refl)
2≤∣ inside ∷ M ∣ zero (suc j) ne hi hj = s≤s (1≤∣ M ∣ j hj)
2≤∣ inside ∷ M ∣ (suc i) zero ne hi hj = s≤s (1≤∣ M ∣ i hi)
2≤∣ inside ∷ M ∣ (suc i) (suc j) ne hi hj = N.≤-trans (2≤∣ M ∣ i j (λ e → ne (cong suc e)) hi hj) (N.n≤1+n _)
2≤∣ outside ∷ M ∣ zero j ne () hj
2≤∣ outside ∷ M ∣ (suc i) zero ne hi ()
2≤∣ outside ∷ M ∣ (suc i) (suc j) ne hi hj = 2≤∣ M ∣ i j (λ e → ne (cong suc e)) hi hj

-- A mask with at most one inside site has cardinality ≤ 1.
at-most-one : ∀ {n} (M : Subset n) → (∀ i j → lookup M i ≡ inside → lookup M j ≡ inside → i ≡ j) → ∣ M ∣ ≤ 1
at-most-one [] h = z≤n
at-most-one (outside ∷ M) h = at-most-one M (λ i j hi hj → suc-inj (h (suc i) (suc j) hi hj))
  where
  suc-inj : ∀ {n} {i j : Fin n} → suc i ≡ suc j → i ≡ j
  suc-inj refl = refl
at-most-one (inside ∷ M) h = s≤s (none M (λ j hj → no-suc (h zero (suc j) refl hj)))
  where
  no-suc : ∀ {n} {j : Fin n} → zero ≡ suc j → ⊥
  no-suc ()
  none : ∀ {n} (M : Subset n) → (∀ j → lookup M j ≡ inside → ⊥) → ∣ M ∣ ≤ 0
  none [] h = z≤n
  none (inside ∷ M) h = ⊥-elim (h zero refl)
  none (outside ∷ M) h = none M (λ j hj → h (suc j) hj)

module _ {N : ℕ} (pts : Vec Point N) (inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j) where

  private
    -- The mask of one point has at most one site.
    single : ∀ x → ∣ maskOf pts (x ∷ []) ∣ ≤ 1
    single x = at-most-one (maskOf pts (x ∷ [])) λ i j hi hj →
      inj i j (trans (eq i hi) (sym (eq j hj)))
      where
      eq : ∀ i → lookup (maskOf pts (x ∷ [])) i ≡ inside → lookup pts i ≡ x
      eq i h with located⇒∈ pts {x ∷ []} (i , h , refl)
      ... | here refl = refl

    -- maskOf (x ∷ L) = maskOf [x] ∪ maskOf L, since [x] ++ L = x ∷ L.
    cons-card : ∀ x L → ∣ maskOf pts (x ∷ L) ∣ ≤ 1 + ∣ maskOf pts L ∣
    cons-card x L = N.≤-trans (N.≤-reflexive (cong ∣_∣ (maskOf-++ pts (x ∷ []) L)))
      (N.≤-trans (size-∪ (maskOf pts (x ∷ [])) (maskOf pts L)) (N.+-monoˡ-≤ _ (single x)))

  ∣maskOf∣≤ : ∀ L → ∣ maskOf pts L ∣ ≤ length L
  ∣maskOf∣≤ [] = N.≤-reflexive (∣⊥∣ pts)
    where
    ∣⊥∣ : ∀ {m} (V : Vec Point m) → ∣ map (λ q → false) V ∣ ≡ 0
    ∣⊥∣ [] = refl
    ∣⊥∣ (_ ∷ V) = ∣⊥∣ V
  ∣maskOf∣≤ (x ∷ L) = N.≤-trans (cons-card x L) (s≤s (∣maskOf∣≤ L))

{-# OPTIONS --safe --without-K #-}
-- The cut tree of Eto's Lemma A.9 over lists of rational points.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9 and Lemma A.7(a):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Arithmetic.CutTree recurses on masks over a fixed Fin n, so every seam
-- point must already be a site. Here a node carries a list of points of
-- ℚ², a cut introduces its seam points E explicitly as new list entries,
-- and the children are
--   Y⁺ = (Z ∩ open side⁺) ++ E,   Y⁻ = (Z ∩ open side⁻) ++ E.
-- Termination: |Y±| ≤ |open±| + 2 < |Z| because the line carries two
-- distinct points of Z, which are removed from Y±. The measure is the
-- length of the node's list, which counts seam points added earlier; the
-- new points E are paid for by the points of Z on the line.
module Arithmetic.PointCutTree where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Induction using (<-rec)
import Data.Nat.Properties as N
open import Data.Product.Base using (Σ; _,_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

------------------------------------------------------------------------
-- The parts of a list cut by a sign function.

ins : Sign → Sign → Point → List Point → List Point
ins ⊕ ⊕ x r = x ∷ r
ins 0s 0s x r = x ∷ r
ins ⊖ ⊖ x r = x ∷ r
ins _ _ x r = r

-- Z ∩ {sg = s}, in the order of Z.
part : Sign → (Point → Sign) → List Point → List Point
part s sg [] = []
part s sg (x ∷ xs) = ins s (sg x) x (part s sg xs)

open⁺ online open⁻ : (Point → Sign) → List Point → List Point
open⁺ = part ⊕
online = part 0s
open⁻ = part ⊖

private
  step : ∀ (t : Sign) (x : Point) (xs A B C : List Point) →
    length xs ≡ length A + (length B + length C) →
    suc (length xs) ≡ length (ins ⊕ t x A) + (length (ins 0s t x B) + length (ins ⊖ t x C))
  step ⊕ x xs A B C h = cong suc h
  step 0s x xs A B C h = trans (cong suc h) (sym (N.+-suc (length A) _))
  step ⊖ x xs A B C h = trans (cong suc h)
    (sym (trans (cong (length A +_) (N.+-suc (length B) _)) (N.+-suc (length A) _)))

-- |Z| = |open⁺| + (|line| + |open⁻|).
length-split : ∀ sg Z → length Z ≡ length (open⁺ sg Z) + (length (online sg Z) + length (open⁻ sg Z))
length-split sg [] = refl
length-split sg (x ∷ xs) = step (sg x) x xs _ _ _ (length-split sg xs)

-- Membership is preserved by the part of the right sign.
∈-part : ∀ {x : Point} {sg : Point → Sign} {Z : List Point} → x ∈ Z → ∀ {s} → sg x ≡ s → x ∈ part s sg Z
∈-part {x} {sg} {.x ∷ Z} (here refl) {s} h = lemma s (sg x) h
  where
  lemma : ∀ s t → t ≡ s → x ∈ ins s t x (part s sg Z)
  lemma ⊕ .⊕ refl = here refl
  lemma 0s .0s refl = here refl
  lemma ⊖ .⊖ refl = here refl
∈-part {x} {sg} {y ∷ Z} (there m) {s} h = lemma s (sg y) (∈-part m h)
  where
  lemma : ∀ s t → x ∈ part s sg Z → x ∈ ins s t y (part s sg Z)
  lemma ⊕ ⊕ m = there m
  lemma ⊕ 0s m = m
  lemma ⊕ ⊖ m = m
  lemma 0s ⊕ m = m
  lemma 0s 0s m = there m
  lemma 0s ⊖ m = m
  lemma ⊖ ⊕ m = m
  lemma ⊖ 0s m = m
  lemma ⊖ ⊖ m = there m

-- A list with a member has length at least 1; with two distinct members, 2.
1≤length : ∀ {x} {L : List Point} → x ∈ L → 1 ≤ length L
1≤length (here _) = s≤s z≤n
1≤length (there _) = s≤s z≤n

2≤length : ∀ {p q} {L : List Point} → (p ≡ q → ⊥) → p ∈ L → q ∈ L → 2 ≤ length L
2≤length {L = x ∷ xs} ne (here refl) (here refl) = ⊥-elim (ne refl)
2≤length {L = x ∷ xs} ne (here refl) (there q∈) = s≤s (1≤length q∈)
2≤length {L = x ∷ xs} ne (there p∈) (here refl) = s≤s (1≤length p∈)
2≤length {L = x ∷ xs} ne (there p∈) (there q∈) = s≤s (1≤length p∈)

------------------------------------------------------------------------
-- Cuts and trees.

-- One cut of Z: the sign function of an affine form, the seam points E
-- (at most two, on the line), two distinct points of Z on the line, and
-- a point of Z strictly on each side.
record PCut (Z : List Point) : Set where
  field
    sg : Point → Sign
    E : List Point
    E≤2 : length E ≤ 2
    E-line : All (λ e → sg e ≡ 0s) E
    p q : Point
    p≢q : p ≡ q → ⊥
    p∈ : p ∈ Z
    q∈ : q ∈ Z
    p-line : sg p ≡ 0s
    q-line : sg q ≡ 0s
    a b : Point
    a∈ : a ∈ Z
    b∈ : b ∈ Z
    a⁺ : sg a ≡ ⊕
    b⁻ : sg b ≡ ⊖

module _ {Z : List Point} (c : PCut Z) where
  open PCut c
  Y⁺ Y⁻ : List Point
  Y⁺ = open⁺ sg Z ++ E
  Y⁻ = open⁻ sg Z ++ E

  private
    len++ : ∀ (A : List Point) → length (A ++ E) ≤ length A + 2
    len++ [] = E≤2
    len++ (x ∷ A) = s≤s (len++ A)

    line≥2 : 2 ≤ length (online sg Z)
    line≥2 = 2≤length p≢q (∈-part p∈ p-line) (∈-part q∈ q-line)

  -- The measure decreases although E adds points: |Y±| < |Z|.
  Y⁺< : length Y⁺ < length Z
  Y⁺< = N.≤-trans (s≤s (len++ (open⁺ sg Z)))
    (N.≤-trans (N.≤-reflexive (sym (N.+-suc (length (open⁺ sg Z)) 2)))
      (N.≤-trans (N.+-monoʳ-≤ _ (N.+-mono-≤ line≥2 (1≤length (∈-part b∈ b⁻))))
        (N.≤-reflexive (sym (length-split sg Z)))))

  Y⁻< : length Y⁻ < length Z
  Y⁻< = N.≤-trans (s≤s (N.≤-trans (len++ (open⁻ sg Z)) (N.≤-reflexive (N.+-comm _ 2))))
    (N.≤-trans (N.+-mono-≤ (1≤length (∈-part a∈ a⁺)) (N.+-monoˡ-≤ _ line≥2))
      (N.≤-reflexive (sym (length-split sg Z))))

data PTree : List Point → Set where
  leaf : ∀ Z → PTree Z
  node : ∀ {Z} (c : PCut Z) → PTree (Y⁺ c) → PTree (Y⁻ c) → PTree Z

-- Recursion on the length of the node list, carrying a property Q.
buildWith : (choose : ∀ Z → Maybe (PCut Z))
  (Q : ∀ {Z} → PTree Z → Set)
  (qleaf : ∀ Z → choose Z ≡ nothing → Q (leaf Z))
  (qnode : ∀ Z (c : PCut Z) → choose Z ≡ just c →
           ∀ {l r} → Q l → Q r → Q (node c l r)) →
  ∀ Z → Σ (PTree Z) Q
buildWith choose Q qleaf qnode Z =
  <-rec (λ m → ∀ Z → length Z ≡ m → Σ (PTree Z) Q) step′ (length Z) Z refl
  where
  step′ : ∀ m → (∀ {k} → k < m → ∀ Z → length Z ≡ k → Σ (PTree Z) Q) →
    ∀ Z → length Z ≡ m → Σ (PTree Z) Q
  step′ m rec Z refl with choose Z in eq
  ... | nothing = leaf Z , qleaf Z eq
  ... | just c with rec (Y⁺< c) _ refl | rec (Y⁻< c) _ refl
  ...   | l , ql | r , qr = node c l r , qnode Z c eq ql qr

build : (choose : ∀ Z → Maybe (PCut Z)) → ∀ Z → PTree Z
build choose Z = proj₁ (buildWith choose (λ _ → ⊤) (λ _ _ → tt) (λ _ _ _ _ _ → tt) Z)

-- Every point appearing in any node.
sites : ∀ {Z} → PTree Z → List Point
sites {Z} (leaf _) = Z
sites {Z} (node _ l r) = Z ++ (sites l ++ sites r)

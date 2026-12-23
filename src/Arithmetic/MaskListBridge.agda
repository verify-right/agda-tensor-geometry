{-# OPTIONS --safe --without-K #-}
-- Masks and lists of points over a universe of distinct points.
--
-- Over a universe pts : Vec Point N (Arithmetic.PointUniverse) a list L has the mask
-- `maskOf pts L`, and a mask Z has the list `members (lookup pts) Z` (Arithmetic.MaskMembers).
-- Any function e on masks gives the function L ↦ e (maskOf pts L) on lists.
--
-- Results (inj : pts has distinct entries).
--   maskOf-≈          lists with the same members have the same mask;
--                     so e (maskOf –) is constant on list-equivalent lists.
--   maskOf-members    maskOf pts (members (lookup pts) Z) ≡ Z       (needs inj)
--   members-maskOf    if Covers pts L, then members (lookup pts) (maskOf pts L) and L have the same members
-- Hence for every e on masks and every mask Z,
--   e (maskOf pts (members (lookup pts) Z)) ≡ e Z,
-- and for covered lists the passage list → mask → list preserves the members.
module Arithmetic.MaskListBridge where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.MaskMembers using (members; members-sites; sites-members)
open import Arithmetic.PointCutFlatten using (Covers)
open import Arithmetic.PointUniverse using (memSide; memSide-sound; memSide-complete; maskOf; lookup-maskOf; located⇒∈)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Properties as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  t≢f : true ≡ false → ⊥
  t≢f ()

-- Equal membership gives equal membership tests.
memSide-≈ : ∀ {A B : List Point} → (∀ {x} → x ∈ˡ A → x ∈ˡ B) → (∀ {x} → x ∈ˡ B → x ∈ˡ A) →
  ∀ q → memSide q A ≡ memSide q B
memSide-≈ {A} {B} AB BA q = go (memSide q A) (memSide q B) refl refl
  where
  go : ∀ a b → memSide q A ≡ a → memSide q B ≡ b → a ≡ b
  go true true _ _ = refl
  go false false _ _ = refl
  go true false ha hb = ⊥-elim (t≢f (trans (sym (memSide-complete (AB (memSide-sound ha)))) hb))
  go false true ha hb = ⊥-elim (t≢f (trans (sym (memSide-complete (BA (memSide-sound hb)))) ha))

module _ {N : ℕ} (pts : Vec Point N) where

  maskOf-≈ : ∀ {A B : List Point} → (∀ {x} → x ∈ˡ A → x ∈ˡ B) → (∀ {x} → x ∈ˡ B → x ∈ˡ A) →
    maskOf pts A ≡ maskOf pts B
  maskOf-≈ AB BA = V.map-cong (memSide-≈ AB BA) pts

  module _ (inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j) where

    private
      -- Sites inside Z are found in `members`, sites outside Z are not (injectivity).
      test : ∀ (Z : Subset N) i → memSide (lookup pts i) (members (lookup pts) Z) ≡ lookup Z i
      test Z i = go (lookup Z i) refl
        where
        go : ∀ b → lookup Z i ≡ b → memSide (lookup pts i) (members (lookup pts) Z) ≡ b
        go true h = memSide-complete (sites-members (lookup pts) Z (i , V.lookup⇒[]= i Z h , refl))
        go false h = go′ (memSide (lookup pts i) (members (lookup pts) Z)) refl
          where
          go′ : ∀ m → memSide (lookup pts i) (members (lookup pts) Z) ≡ m → m ≡ false
          go′ false eq = refl
          go′ true eq = ⊥-elim (found (members-sites (lookup pts) Z (memSide-sound eq)))
            where
            found : (∃ λ j → j ∈ Z × lookup pts j ≡ lookup pts i) → ⊥
            found (j , j∈ , pj) = t≢f (trans (sym (trans (cong (lookup Z) (sym (inj j i pj))) (V.[]=⇒lookup j∈))) h)

    maskOf-members : ∀ Z → maskOf pts (members (lookup pts) Z) ≡ Z
    maskOf-members Z = trans (sym (V.tabulate∘lookup _))
      (trans (V.tabulate-cong (λ i → trans (lookup-maskOf pts (members (lookup pts) Z) i) (test Z i)))
        (V.tabulate∘lookup Z))

  -- For a covered list, `members` of its mask has the same members.
  members-maskOf : ∀ {L} → Covers pts L → ∀ {x} → (x ∈ˡ L → x ∈ˡ members (lookup pts) (maskOf pts L)) × (x ∈ˡ members (lookup pts) (maskOf pts L) → x ∈ˡ L)
  members-maskOf {L} cov = fwd , bwd
    where
    fwd : ∀ {x} → x ∈ˡ L → x ∈ˡ members (lookup pts) (maskOf pts L)
    fwd {x} m with cov m
    ... | i , refl = sites-members (lookup pts) (maskOf pts L) (i , V.lookup⇒[]= i _ (trans (lookup-maskOf pts L i) (memSide-complete m)) , refl)
    bwd : ∀ {x} → x ∈ˡ members (lookup pts) (maskOf pts L) → x ∈ˡ L
    bwd m with members-sites (lookup pts) (maskOf pts L) m
    ... | i , i∈ , refl = located⇒∈ pts (i , V.[]=⇒lookup i∈ , refl)

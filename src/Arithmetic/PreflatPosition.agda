{-# OPTIONS --safe --without-K #-}

-- A placement assigns a point to each leg. Pulling it back along h
-- gives all legs in each fibre the same point. A Boolean test on points
-- therefore selects whole fibres, even when distinct output legs share a point.
open import Data.Nat.Base using (ℕ; zero; suc)

module Arithmetic.PreflatPosition (k : ℕ) where

open import Data.Bool.Base using (Bool)
open import Data.Fin.Base as F using (Fin; cast)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Tensor.Index using (Shape)
open import Arithmetic.TensorFlattening using (Sel)
open import Arithmetic.TensorFlatteningFibre using
  (LShape; dims; label; dims-label; selLab; sel-all; fibres; rest)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k using (Obj; module Obj; IsZeroᵒ)
open Obj using (shape; arity)
open import Arithmetic.PreflatCutRank k

Leg : Set
Leg = Fin (suc k)

Hom : Set
Hom = Leg → Leg

Place : Set → Set
Place P = Leg → P

_∘ʰ_ : ∀ {P} → Place P → Hom → Place P
y ∘ʰ h = y ∘ h

private
  select : ∀ ds → (Fin (length ds) → Bool) → Sel ds
  select [] S = tt
  select (d ∷ ds) S = S F.zero , select ds (S ∘ F.suc)

  select-fibres : ∀ m (ls : LShape m) S →
    select (fibres m ls) (S ∘ cast (length-fibres m ls)) ≡ sel-all m S ls
  select-fibres zero ls S = refl
  select-fibres (suc m) ls S = cong (S F.zero ,_) (select-fibres m (rest ls) (S ∘ F.suc))

  select-label : ∀ ds (h : Fin (length ds) → Leg) S →
    subst Sel (sym (sym (dims-label ds h))) (selLab S (label ds h)) ≡ select ds (S ∘ h)
  select-label [] h S = refl
  select-label (d ∷ ds) h S = trans
    (transport d (S (h F.zero)) (dims-label ds (h ∘ F.suc)) (selLab S (label ds (h ∘ F.suc))))
    (cong (S (h F.zero) ,_) (select-label ds (h ∘ F.suc) S))
    where
    transport : ∀ d b {xs ys : Shape} (e : xs ≡ ys) (s : Sel xs) →
      subst Sel (sym (sym (cong (d ∷_) e))) (b , s) ≡ (b , subst Sel (sym (sym e)) s)
    transport d b refl s = refl

  labels : Hom → Obj → LShape (suc k)
  labels h X = label (shape X) (h ∘ cast (arity X))

  same : ∀ h X → shape X ≡ dims (labels h X)
  same h X = sym (dims-label (shape X) (h ∘ cast (arity X)))

push∗ : Hom → Obj → Obj
push∗ h X = pushᵒ (labels h X) X (same h X)

push-nz : ∀ h {X} → ¬ IsZeroᵒ X → ¬ IsZeroᵒ (push∗ h X)
push-nz h {X} = push-nonzeroᵒ (labels h X) X (same h X)

rank-at : ∀ {P} → (P → Bool) → Place P → Obj → ℕ
rank-at test y X = rankᶜ X (select (shape X) (test ∘ y ∘ cast (arity X)))

rank-push : ∀ {P} (test : P → Bool) (y : Place P) h X →
  rank-at test y (push∗ h X) ≡ rank-at test (y ∘ʰ h) X
rank-push test y h X =
  trans (cong (rankᶜ (push∗ h X)) (select-fibres (suc k) (labels h X) (test ∘ y)))
  (trans (rank-fibreᵒ (test ∘ y) (labels h X) X (same h X))
         (cong (rankᶜ X) (select-label (shape X) (h ∘ cast (arity X)) (test ∘ y))))

-- Pointwise agreement suffices because the cut inspects finitely many legs.
rank-at-cong : ∀ {P} {f g : P → Bool} → (∀ p → f p ≡ g p) →
  ∀ y X → rank-at f y X ≡ rank-at g y X
rank-at-cong {f = f} {g} eq y X = cong (rankᶜ X) (go (shape X) (y ∘ cast (arity X)))
  where
  go : ∀ ds z → select ds (f ∘ z) ≡ select ds (g ∘ z)
  go [] z = refl
  go (d ∷ ds) z rewrite eq (z F.zero) = cong (g (z F.zero) ,_) (go ds (z ∘ F.suc))

{-# OPTIONS --safe --without-K #-}
-- Flattening rank of a subgroup of A × B.
--
-- C ≤ A × B (finite abelian groups on Fin a, Fin b; C a Boolean table closed under subtraction), with
-- indicator tensor 1_C of shape [a, b] over a finite field F. Let n be the number of difunctional classes
-- of C (`Group.CodeCut`). Then
--   (1) 1_C factors through F^n:                         `Factor n (Rel C)`;
--   (2) every factorization has length ≥ n;              so the flattening rank of 1_C is n;
--   (3) n · |C| = |X| · |Y|, where X, Y are the projections of C to A and B.
-- Hence rank(1_C) = |X||Y| / |C| = |A_C||B_C| / |C| independent of the field. No quotient group is used.
open import Algebra.Structures using (IsCommutativeRing; IsAbelianGroup)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
module Group.SubgroupRank {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {a b : ℕ}
  (_+ᴬ_ : Fin a → Fin a → Fin a) (-ᴬ_ : Fin a → Fin a) (0ᴬ : Fin a) (isA : IsAbelianGroup _≡_ _+ᴬ_ 0ᴬ -ᴬ_)
  (_+ᴮ_ : Fin b → Fin b → Fin b) (-ᴮ_ : Fin b → Fin b) (0ᴮ : Fin b) (isB : IsAbelianGroup _≡_ _+ᴮ_ 0ᴮ -ᴮ_)
  (C : Fin a → Fin b → Bool)
  (C0 : C 0ᴬ 0ᴮ ≡ true)
  (Csub : ∀ {x y x′ y′} → C x y ≡ true → C x′ y′ ≡ true →
          C (x +ᴬ (-ᴬ x′)) (y +ᴮ (-ᴮ y′)) ≡ true) where

import Data.Nat.Properties
open import Data.Nat.Base using (_*_; _≤_)
open import Data.Maybe.Base using (Maybe; is-just; just; nothing)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Data.Fin.Properties using (any?)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (trans; sym; cong)
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using (sum-cong-≋)
import Data.Nat.Properties
open import Algebra.Properties.CommutativeMonoid.Sum Data.Nat.Properties.+-0-commutativeMonoid using (sum)
open import Relation.Difunctional using (classes; Classes)
import Relation.Binary.PropositionalEquality
open import Finite.Partition using (ind)
import Group.CodeCut _+ᴬ_ -ᴬ_ 0ᴬ isA _+ᴮ_ -ᴮ_ 0ᴮ isB C C0 Csub as GC
open GC using (difunctional)
open import Tensor.RelationRank isField inverse nontrivial using (Rel; relation-factor; relation-lower)
open import Algebra.Bundles using (CommutativeRing)
private
  Fld : CommutativeRing _ _
  Fld = record { isCommutativeRing = isField }
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Fld) using (Factor)
open import Data.List.Base using (_∷_; [])

-- The classes of C.
cls : Classes C
cls = classes C difunctional

n : ℕ
n = Classes.n cls

-- |C|, and the sizes of the projections |X|, |Y|.
card-C : ℕ
card-C = sum {a} (λ x → sum {b} (λ y → ind (C x y)))

-- (1) and (2): the flattening rank of the indicator of C is n.
rank-upper : Factor {a ∷ []} {b ∷ []} n (Rel C difunctional)
rank-upper = relation-factor C difunctional

rank-lower : ∀ {r} → Factor {a ∷ []} {b ∷ []} r (Rel C difunctional) → n ≤ r
rank-lower = relation-lower C difunctional

-- Projections X = {x | ∃y. (x,y) ∈ C} and Y.
card-X : ℕ
card-X = sum {a} (λ x → ind (does (any? (λ y → C x y ≟ᵇ true))))

card-Y : ℕ
card-Y = sum {b} (λ y → ind (does (any? (λ x → C x y ≟ᵇ true))))

private
  open Classes cls hiding (n)
  bool-dec : ∀ {Q : Set} (p : Bool) (d : Dec Q) → (p ≡ true → Q) → (Q → p ≡ true) → p ≡ does d
  bool-dec true (yes _) _ _ = refl
  bool-dec true (no ¬q) f _ = ⊥-elim (¬q (f refl))
  bool-dec false (yes q) _ g with g q
  ... | ()
  bool-dec false (no _) _ _ = refl

module F = GC.Fibres cls

private
  just-true : ∀ {m : Maybe (Fin n)} {k} → m ≡ just k → is-just m ≡ true
  just-true refl = refl

  occ-X : ∀ x → is-just (π x) ≡ does (any? (λ y → C x y ≟ᵇ true))
  occ-X x = bool-dec (is-just (π x)) (any? (λ y → C x y ≟ᵇ true)) fwd bwd
    where
    fwd : is-just (π x) ≡ true → ∃ λ y → C x y ≡ true
    fwd h with π x in px
    ... | just k = v k , ⇐iff px (ρv k)
    bwd : (∃ λ y → C x y ≡ true) → is-just (π x) ≡ true
    bwd (y , cxy) with iff⇒ cxy
    ... | k , px , _ = trans (cong is-just px) refl

  occ-Y : ∀ y → is-just (ρ y) ≡ does (any? (λ x → C x y ≟ᵇ true))
  occ-Y y = bool-dec (is-just (ρ y)) (any? (λ x → C x y ≟ᵇ true)) fwd bwd
    where
    fwd : is-just (ρ y) ≡ true → ∃ λ x → C x y ≡ true
    fwd h with ρ y in ry
    ... | just k = u k , ⇐iff (πu k) ry
    bwd : (∃ λ x → C x y ≡ true) → is-just (ρ y) ≡ true
    bwd (x , cxy) with iff⇒ cxy
    ... | k , _ , ry = trans (cong is-just ry) refl

-- (3) n · |C| = |X| · |Y|.
code-cut : n * card-C ≡ card-X * card-Y
code-cut = trans F.code-cut (Relation.Binary.PropositionalEquality.cong₂ _*_ X≡ Y≡)
  where
  X≡ : sum {a} (λ x → ind (is-just (π x))) ≡ card-X
  X≡ = sum-cong-≋ {a} (λ x → cong ind (occ-X x))
  Y≡ : sum {b} (λ y → ind (is-just (ρ y))) ≡ card-Y
  Y≡ = sum-cong-≋ {b} (λ y → cong ind (occ-Y y))

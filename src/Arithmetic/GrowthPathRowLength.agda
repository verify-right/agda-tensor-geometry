{-# OPTIONS --safe --without-K #-}
-- Row lengths of the shapes along a growth path.
--
-- A growth path t : SYT n ν (`Arithmetic.YoungDiagram`) is a chain of shapes ∅ ⊂ ν¹ ⊂ … ⊂ νⁿ = ν, each step adding one box.  It
-- fills the box (r, j) with the number `entry t r j` of steps before it (`Arithmetic.GrowthPathFilling`).
-- `shape-at t m` is the shape ν^m of the first m boxes (for m ≥ n it is ν).
--
-- Results, for every partition ν.
--   * `below-iff`:  for a box (r, j) of ν,  entry t r j < m  ⇔  j < (length of row r of ν^m).
--     So the entries of row r below m are exactly the first (ν^m)_r boxes of the row: the number of entries of row r that are
--     smaller than the entry m of a box q equals the length of row r of the shape just before q is added.
--   * `shape-before`:  ν^n is the shape `remove ν c` of the tail of a path `grow c t`.
--   * `row-before`:  the rows above the new box keep their length, (ν^n)_r = ν_r for r above the corner.
-- Used by `Arithmetic.SeminormalRecursiveProduct`.
-- Reference: B. Sagan, The Symmetric Group, 2nd ed., GTM 203, §3.10 (growth of tableaux).
module Arithmetic.GrowthPathRowLength where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.YoungDiagram
open import Arithmetic.GrowthPathFilling

------------------------------------------------------------------------
-- Choosing by a decision

pick : ∀ {A P : Set} → Dec P → A → A → A
pick (yes _) x y = x
pick (no _) x y = y

pick-yes : ∀ {A P : Set} (d : Dec P) {x y : A} → P → pick d x y ≡ x
pick-yes (yes _) h = refl
pick-yes (no n) h = ⊥-elim (n h)

pick-no : ∀ {A P : Set} (d : Dec P) {x y : A} → ¬ P → pick d x y ≡ y
pick-no (yes h) n = ⊥-elim (n h)
pick-no (no _) n = refl

------------------------------------------------------------------------
-- The shape after m steps

private variable
  a n : ℕ

shape-at : ∀ {ν : Partition a} → SYT n ν → ℕ → Vec ℕ a
shape-at {ν = ν} (nil _) m = rows ν
shape-at {ν = ν} (grow {n} c t) m = pick (m NP.≤? n) (shape-at t m) (rows ν)

-- After at least n steps the whole shape has been built.
shape-full : ∀ {ν : Partition a} (t : SYT n ν) m → n ≤ m → shape-at t m ≡ rows ν
shape-full (nil _) m _ = refl
shape-full {ν = ν} (grow {n} c t) m le = pick-no (m NP.≤? n) (NP.<⇒≱ le)

-- The shape ν^n before the last box is the shape of the tail.
shape-before : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) (t : SYT n (remove ν c)) → shape-at t n ≡ dec (rows ν) k
shape-before c t = shape-full t _ NP.≤-refl

-- A step is the identity on the shapes before it.
shape-grow : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) (t : SYT n (remove ν c)) m → m ≤ n → shape-at (grow {ν = ν} c t) m ≡ shape-at t m
shape-grow c t m le = pick-yes (m NP.≤? _) le

dec-≤ : ∀ (ν : Vec ℕ a) k r → lookup (dec ν k) r ≤ lookup ν r
dec-≤ (x ∷ ν) zero zero = NP.pred[n]≤n
dec-≤ (x ∷ ν) zero (suc r) = NP.≤-refl
dec-≤ (x ∷ ν) (suc k) zero = NP.≤-refl
dec-≤ (x ∷ ν) (suc k) (suc r) = dec-≤ ν k r

shape-⊆ : ∀ {ν : Partition a} (t : SYT n ν) m r → lookup (shape-at t m) r ≤ lookup (rows ν) r
shape-⊆ (nil _) m r = NP.≤-refl
shape-⊆ {ν = ν} (grow {n} {k = k} c t) m r = go (m NP.≤? n)
  where
  go : ∀ d → lookup (pick d (shape-at t m) (rows ν)) r ≤ lookup (rows ν) r
  go (yes _) = NP.≤-trans (shape-⊆ t m r) (dec-≤ (rows ν) k r)
  go (no _) = NP.≤-refl

-- The rows above the corner keep their length.
row-before : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) {r} → r Fin.< k → lookup (dec (rows ν) k) r ≡ lookup (rows ν) r
row-before {ν = ν} {k = k} c {r} lt = dec-other (rows ν) {k} {r} (λ e → NP.<-irrefl (cong toℕ e) lt)

------------------------------------------------------------------------
-- Entries below m are the boxes of ν^m

below-iff : ∀ {ν : Partition a} (t : SYT n ν) m {r j} → j < lookup (rows ν) r →
  (entry t r j < m → j < lookup (shape-at t m) r) × (j < lookup (shape-at t m) r → entry t r j < m)
below-iff {ν = ν} (nil z) m {r} lt = ⊥-elim (NP.n≮0 (subst (_ <_) (all-zero-lookup z r) lt))
below-iff {ν = ν} (grow {n} {k = k} c t) m {r} {j} lt = go (m NP.≤? n)
  where
  go : ∀ d → (entry (grow {ν = ν} c t) r j < m → j < lookup (pick d (shape-at t m) (rows ν)) r)
    × (j < lookup (pick d (shape-at t m) (rows ν)) r → entry (grow {ν = ν} c t) r j < m)
  go (no ¬h) = (λ _ → lt) , λ _ → NP.<-≤-trans (IsFilling.bound (filling (grow {ν = ν} c t)) lt) (NP.≰⇒> ¬h)
  go (yes h) = split (place c lt)
    where
    split : (r ≡ k × j ≡ end (rows ν) k) ⊎ j < lookup (dec (rows ν) k) r →
      (entry (grow {ν = ν} c t) r j < m → j < lookup (shape-at t m) r) × (j < lookup (shape-at t m) r → entry (grow {ν = ν} c t) r j < m)
    split (inj₁ (refl , refl)) = (λ e → ⊥-elim (NP.<⇒≱ (subst (_< m) (entry-end {ν = ν} c t (refl , refl)) e) h))
      , λ l → ⊥-elim (NP.<⇒≱ l (shape-⊆ t m _))
    split (inj₂ l) = (λ e → proj₁ IH (subst (_< m) eq e)) , λ s → subst (_< m) (sym eq) (proj₂ IH s)
      where
      eq = entry-below {ν = ν} c t l
      IH = below-iff t m l

{-# OPTIONS --safe --without-K #-}
-- A proper hyperplane contains few points of the moment curve; hence finitely many hyperplanes can be avoided.
--
-- The moment curve is s ↦ (1, s, s², …, s^{d−1}). A linear functional c on R^d (coefficient vector c : Fin d → R,
-- not all zero) takes the value Σₖ cₖ sᵏ at the curve point of s: the value of a nonzero polynomial of degree < d.
--
-- Results (R a commutative ring with decidable equality; Sep as: differences of later and earlier scalars are units).
--   * `root-bound`: among the scalars of a `Sep` list, fewer than d are zeros of a nonzero functional c on R^d.
--     This is the multiplicity-one root bound `Polynomial.UnitNodeVanishing.zero-of-values` applied to the sublist of zeros.
--     It needs no integral domain; over a field every list of pairwise distinct scalars is `Sep`.
--   * `hit`: if k functionals are nonzero and the list has more than k·(d−1) scalars, some scalar is a nonzero of every
--     functional, i.e. its curve point lies on none of the k hyperplanes (`Combinatorics.UnionAvoidance.avoid`).
-- Count. The hypothesis is k·(d−1) < length, not k+1 < length: each hyperplane may contain d−1 distinct curve points,
-- and d−1 = 1 only for d = 2. Nothing here compares the field-size condition |F| > R with |F| > R+1.
--
-- Reference for the root bound: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. IV §1 (a nonzero polynomial of degree n
-- has at most n roots); the Vandermonde viewpoint is that d curve points are linearly independent.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary using (Decidable)
module Arithmetic.MomentCurveHitting {c ℓ} (R : CommutativeRing c ℓ)
  (let open CommutativeRing R using (Carrier; _≈_; 0#)) (_≟_ : Decidable _≈_) where

open CommutativeRing R using (_*_; refl; sym; trans)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; pred)
open import Data.Nat.Base using () renaming (_*_ to _*ℕ_)
import Level
open import Data.Nat.Properties using (_≤?_; ≰⇒>; <⇒≤pred; ≤-trans)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length; tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Polynomial.ListRing R using (Poly; coeff; eval; at; coeffs)
open import Polynomial.UnitNodeVanishing R using (Sep; sep-nil; sep-cons; Lt; zero-of-values)
open import Arithmetic.VandermondeInverse R using (pw; eval-tabulate; coeff-tabulate; Lt-tabulate)
open import Matrix.Base (CommutativeRing.semiring R) using (sum)
open import Combinatorics.UnionAvoidance using (count; avoid)

-- The value of the functional c at the curve point of s.
value : ∀ {d} → (Fin d → Carrier) → Carrier → Carrier
value c s = sum (λ k → c k * pw s (toℕ k))

Nonzero : ∀ {d} → (Fin d → Carrier) → Set ℓ
Nonzero {d} f = Σ (Fin d) (λ k → ¬ f k ≈ 0#)

-- Boolean test "the curve point of s lies on the hyperplane ker c".
on-plane : ∀ {d} → (Fin d → Carrier) → Carrier → Bool
on-plane c s = does (value c s ≟ 0#)

on-plane⇒ : ∀ {d} (c : Fin d → Carrier) s → on-plane c s ≡ true → value c s ≈ 0#
on-plane⇒ c s e = go (value c s ≟ 0#) e
  where
  go : ∀ {P : Set ℓ} (x : Dec P) → does x ≡ true → P
  go (yes p) _ = p

off-plane⇒ : ∀ {d} (c : Fin d → Carrier) s → on-plane c s ≡ false → ¬ value c s ≈ 0#
off-plane⇒ c s e = go (value c s ≟ 0#) e
  where
  go : ∀ {P : Set ℓ} (x : Dec P) → does x ≡ false → ¬ P
  go (no ¬p) _ = ¬p

-- The scalars satisfying a Boolean test, in order.
select : (Carrier → Bool) → List Carrier → List Carrier
select p [] = []
select p (a ∷ as) with p a
... | true  = a ∷ select p as
... | false = select p as

length-select : ∀ p as → length (select p as) ≡ count p as
length-select p [] = ≡.refl
length-select p (a ∷ as) with p a
... | true  = ≡.cong suc (length-select p as)
... | false = length-select p as

All-select : ∀ p as → All (λ a → p a ≡ true) (select p as)
All-select p [] = []
All-select p (a ∷ as) with p a in e
... | true  = e ∷ All-select p as
... | false = All-select p as

-- A sublist of a Sep list is Sep.

All-select-⊆ : ∀ {Q : Carrier → Set (c Level.⊔ ℓ)} p {as} → All Q as → All Q (select p as)
All-select-⊆ p {[]} [] = []
All-select-⊆ p {a ∷ as} (q ∷ qs) with p a
... | true  = q ∷ All-select-⊆ p qs
... | false = All-select-⊆ p qs

Sep-select : ∀ p {as} → Sep as → Sep (select p as)
Sep-select p sep-nil = sep-nil
Sep-select p (sep-cons {a} {as} u s) with p a
... | true  = sep-cons (All-select-⊆ p u) (Sep-select p s)
... | false = Sep-select p s

-- Fewer than d scalars of a Sep list lie on a nonzero hyperplane of R^d.
root-bound : ∀ {d} (f : Fin d → Carrier) → Nonzero f → ∀ {as} → Sep as → count (on-plane f) as < d
root-bound {d} f (k , fk≢0) {as} s with d ≤? count (on-plane f) as
... | no ¬d≤n = ≰⇒> ¬d≤n
... | yes d≤n = ⊥-elim (fk≢0 (trans (sym (coeff-tabulate f k)) (trans (at p≈0 (toℕ k)) refl)))
  where
  sel = select (on-plane f) as
  d≤len : d ≤ length sel
  d≤len = ≡.subst (d ≤_) (≡.sym (length-select (on-plane f) as)) d≤n
  lt : Lt (length sel) (tabulate f)
  lt i len≤i = Lt-tabulate f i (≤-trans d≤len len≤i)
  vanish : All (λ a → eval (tabulate f) a ≈ 0#) sel
  vanish = go (All-select (on-plane f) as)
    where
    go : ∀ {xs} → All (λ a → on-plane f a ≡ true) xs → All (λ a → eval (tabulate f) a ≈ 0#) xs
    go [] = []
    go (e ∷ es) = trans (eval-tabulate f _) (on-plane⇒ f _ e) ∷ go es
  p≈0 = zero-of-values sel (Sep-select (on-plane f) s) (tabulate f) lt vanish

-- Hitting set: avoiding k hyperplanes among more than k·(d−1) distinct scalars.
hit : ∀ {d k} (fs : Fin k → Fin d → Carrier) → (∀ j → Nonzero (fs j)) → ∀ {as} → Sep as →
      k *ℕ pred d < length as → Σ Carrier (λ a → a ∈ as × (∀ j → ¬ value (fs j) a ≈ 0#))
hit {d} fs nz {as} s big with avoid (λ j → on-plane (fs j)) (pred d) as (λ j → <⇒≤pred (root-bound (fs j) (nz j) s)) big
... | a , a∈ , ok = a , a∈ , (λ j → off-plane⇒ (fs j) a (ok j))


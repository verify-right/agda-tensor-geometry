{-# OPTIONS --safe --without-K #-}
-- The diagonal unit ⟨m⟩ = CopyRestriction.unit m ds under relabeling of alphabets.
--   unit-inject   ⟨m⟩ is a restriction of ⟨n⟩ for m ≤ n (injective relabeling);
--   unit-kron     ⟨m⟩ ⊗ ⟨n⟩ and ⟨m·n⟩ agree up to the identification Fin (m·n) = Fin m × Fin n
--                 on every leg (`unit-kron`, `unit-kron⁻`);
--   unit-one      ⟨1⟩ is the constant tensor 1 on Fin 1 legs;
--   unit-zero     the entry of ⟨n+1⟩ at the all-zero index is 1.
-- Each statement is for a shape d ∷ ds with at least one leg: on zero legs ⟨m⟩ = m·1.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.UnitReindex {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; suc; _≤_; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; inject≤)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.List.Base using (List; []; _∷_; map; zipWith)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Decomposition R using (Pure; value; eval; flatten; flatten-law)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (kron; pair; product-law)
open import Matrix.Kronecker R using (sum-combine; I-combine)
open import Arithmetic.CopyRestriction R using (unit; labels; diagonal; unit-entry)
open import Tensor.Reindex R using (Legs; []; _∷_; at; restricts-along)
open import Tensor.Restriction R using (Restricts)

------------------------------------------------------------------------
-- Injective relabeling of every alphabet

-- The same function on every leg of labels.
allFn : ∀ {m n} (f : Fin m → Fin n) ds → Legs (labels m ds) (labels n ds)
allFn f []       = []
allFn f (d ∷ ds) = f ∷ allFn f ds

diag-fn : ∀ {m n} (f : Fin m → Fin n) → (∀ x y → I (f x) (f y) ≈ I x y) →
  ∀ ds (i : Fin m) is → value (diagonal ds (f i)) (at (allFn f ds) is) ≈ value (diagonal ds i) is
diag-fn f hI []       i tt       = refl
diag-fn f hI (d ∷ ds) i (j , js) = *-cong (hI i j) (diag-fn f hI ds i js)

I-inject : ∀ {m n} (p : m ≤ n) (x y : Fin m) → I (inject≤ x p) (inject≤ y p) ≡ I x y
I-inject (s≤s p) zero    zero    = E.refl
I-inject (s≤s p) zero    (suc y) = E.refl
I-inject (s≤s p) (suc x) zero    = E.refl
I-inject (s≤s p) (suc x) (suc y) = I-inject p x y

unit-inject : ∀ {m n} (p : m ≤ n) d ds x →
  unit n (d ∷ ds) (at (allFn (λ i → inject≤ i p) (d ∷ ds)) x) ≈ unit m (d ∷ ds) x
unit-inject {m} {n} p d ds (i , is) =
  trans (unit-entry {n} {d} {ds} (inject≤ i p) (at (allFn (λ i → inject≤ i p) ds) is))
    (trans (diag-fn (λ i → inject≤ i p) (λ x y → reflexive (I-inject p x y)) ds i is)
           (sym (unit-entry {m} {d} {ds} i is)))

-- ⟨m⟩ is a restriction of ⟨n⟩ when m ≤ n.
restricts-unit-inject : ∀ {m n} (p : m ≤ n) d ds → Restricts (unit n (d ∷ ds)) (unit m (d ∷ ds))
restricts-unit-inject p d ds = restricts-along (allFn (λ i → inject≤ i p) (d ∷ ds)) (unit-inject p d ds)

------------------------------------------------------------------------
-- ⟨m⟩ ⊗ ⟨n⟩ = ⟨m·n⟩

-- The identification Fin (m·n) = Fin (m·n) on every leg, for any Kronecker shape fs.
castZ : ∀ {m n} ds {fs} → Zip N._*_ (labels m ds) (labels n ds) fs → Legs fs (labels (m N.* n) ds)
castZ []       end     = []
castZ (d ∷ ds) (leg z) = (λ i → i) ∷ castZ ds z

castZ′ : ∀ {m n} ds {fs} → Zip N._*_ (labels m ds) (labels n ds) fs → Legs (labels (m N.* n) ds) fs
castZ′ []       end     = []
castZ′ (d ∷ ds) (leg z) = (λ i → i) ∷ castZ′ ds z

castZ-roundtrip : ∀ {m n} ds {fs} (z : Zip N._*_ (labels m ds) (labels n ds) fs) y →
  at (castZ ds z) (at (castZ′ ds z) y) E.≡ y
castZ-roundtrip []       end     tt       = E.refl
castZ-roundtrip (d ∷ ds) (leg z) (i , is) = E.cong (i ,_) (castZ-roundtrip ds z is)

pair-diag : ∀ {m n} ds {fs} (z : Zip N._*_ (labels m ds) (labels n ds) fs) (a : Fin m) (b : Fin n) x →
  value (pair z (diagonal ds a) (diagonal ds b)) x ≈ value (diagonal ds (combine a b)) (at (castZ ds z) x)
pair-diag []       end     a b tt       = refl
pair-diag {m} {n} (d ∷ ds) (leg z) a b (i , is) = *-cong head (pair-diag ds z a b is)
  where
  head : I a (proj₁ (remQuot {m} n i)) * I b (proj₂ (remQuot {m} n i)) ≈ I (combine a b) i
  head = trans (sym (I-combine a (proj₁ (remQuot {m} n i)) b (proj₂ (remQuot {m} n i))))
               (reflexive (E.cong (I (combine a b)) (combine-remQuot {m} n i)))

unit-kron : ∀ {m n} ds {fs} (z : Zip N._*_ (labels m ds) (labels n ds) fs) x →
  kron z (unit m ds) (unit n ds) x ≈ unit (m N.* n) ds (at (castZ ds z) x)
unit-kron {m} {n} ds z x = trans (sym (product-law z (diagonal ds) (diagonal ds) x))
  (sum-cong-≋ {m N.* n} (λ k → trans
    (pair-diag ds z (proj₁ (remQuot {m} n k)) (proj₂ (remQuot {m} n k)) x)
    (reflexive (E.cong (λ k′ → value (diagonal ds k′) (at (castZ ds z) x)) (combine-remQuot {m} n k)))))

unit-kron⁻ : ∀ {m n} ds {fs} (z : Zip N._*_ (labels m ds) (labels n ds) fs) y →
  kron z (unit m ds) (unit n ds) (at (castZ′ ds z) y) ≈ unit (m N.* n) ds y
unit-kron⁻ ds z y = trans (unit-kron ds z (at (castZ′ ds z) y))
  (reflexive (E.cong (unit _ ds) (castZ-roundtrip ds z y)))

-- ⟨m⟩ ⊗ ⟨n⟩ is a restriction of ⟨m·n⟩, and conversely.
restricts-unit-kron : ∀ {m n} ds {fs} (z : Zip N._*_ (labels m ds) (labels n ds) fs) →
  Restricts (unit (m N.* n) ds) (kron z (unit m ds) (unit n ds))
restricts-unit-kron ds z = restricts-along (castZ ds z) (λ x → sym (unit-kron ds z x))

restricts-unit-kron⁻ : ∀ {m n} ds {fs} (z : Zip N._*_ (labels m ds) (labels n ds) fs) →
  Restricts (kron z (unit m ds) (unit n ds)) (unit (m N.* n) ds)
restricts-unit-kron⁻ ds z = restricts-along (castZ′ ds z) (unit-kron⁻ ds z)

------------------------------------------------------------------------
-- ⟨1⟩ and the all-zero entry of ⟨n+1⟩

diag-one : ∀ ds (i : Fin 1) is → value (diagonal ds i) is ≈ 1#
diag-one []       i    tt       = refl
diag-one (d ∷ ds) zero (zero , js) = trans (*-cong refl (diag-one ds zero js)) (*-identityˡ 1#)

unit-one : ∀ d ds x → unit 1 (d ∷ ds) x ≈ 1#
unit-one d ds (zero , is) = trans (unit-entry {1} {d} {ds} zero is) (diag-one ds zero is)

zeros : ∀ {n} ds → Index (labels (suc n) ds)
zeros []       = tt
zeros (d ∷ ds) = zero , zeros ds

diag-zeros : ∀ {n} ds → value (diagonal {suc n} ds zero) (zeros ds) ≈ 1#
diag-zeros []       = refl
diag-zeros (d ∷ ds) = trans (*-cong refl (diag-zeros ds)) (*-identityˡ 1#)

unit-zero : ∀ {n} d ds → unit (suc n) (d ∷ ds) (zero , zeros ds) ≈ 1#
unit-zero {n} d ds = trans (unit-entry {suc n} {d} {ds} zero (zeros ds)) (diag-zeros ds)

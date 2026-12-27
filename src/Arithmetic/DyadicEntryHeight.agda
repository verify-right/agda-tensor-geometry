{-# OPTIONS --safe --without-K #-}
-- Finitely many dyadic entries have a common height, and ⪯M is compatible with ⊕ on bounded dyadic tensors.
--
-- A rational q is dyadic when 2^d · q is an integer for some d (`Dyadic`).  Then q has height h = d + |2^d q|
-- (`dyadic-height`).  A tensor with dyadic entries has finitely many entries, so one height H serves all of them
-- (`finite-height`: take the sum of the entry heights over the enumeration `Tensor.IndexFin.enum`), and three
-- such tensors share one H (`common-three`).  Hence `Bounded H (H + H)` holds for each, the hypothesis of
-- `Arithmetic.DyadicApproxKPackage`.  Finiteness alone gives only a common denominator, which may be odd:
-- the entry 1/3 is not dyadic.
-- `dsum-⪯M` is the projection of `Package.dsum-⪯`: X ⪯M Y gives X ⊕ Z ⪯M Y ⊕ Z.
-- Source: "Arithmetic tensor geometry", Lemma 5.2 and Definition 5.1 (see `Arithmetic.DyadicApproxKPackage`).
module Arithmetic.DyadicEntryHeight where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (ℤ; ∣_∣)
open import Data.Rational.Base as ℚ using (ℚ)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.DyadicRestriction using (_⪯M_; _⪯[_]_; Linear; TwoPoints)
open import Arithmetic.DyadicRestrictionOtimes3 using (Bounded)
open import Arithmetic.DyadicApproxKPackage using (module Package)
open import Tensor.Finite CS
open import Tensor.Index using (Index)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (direct)

-- q = z / 2^d for an integer z.
Dyadic : ℚ → Set
Dyadic q = Σ ℕ λ d → Σ ℤ λ z → ι z ≡ P d ℚ.* q

EntryDyadic : ∀ {ds} → Tensor ds → Set
EntryDyadic T = ∀ i → Dyadic (T i)

private
  n≤2^n : ∀ n → n ≤ 2 ^ n
  n≤2^n zero    = z≤n
  n≤2^n (suc n) = NP.≤-trans (s≤s (n≤2^n n))
    (NP.≤-trans (NP.+-monoˡ-≤ (2 ^ n) (NP.m^n>0 2 n)) (NP.≤-reflexive (cong (2 ^ n +ₙ_) (sym (NP.+-identityʳ (2 ^ n))))))

  arith : ∀ m → m ×ₙ 2 ^ m ≤ 2 ^ (m +ₙ m)
  arith m = NP.≤-trans (NP.*-monoˡ-≤ (2 ^ m) (n≤2^n m)) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 m m)))

-- Height of one dyadic number: d + |z|.
dyadic-height : ∀ {q} → Dyadic q → Σ ℕ λ h → Ht h q
dyadic-height {q} (d , z , e) = (d +ₙ ∣ z ∣) , Dy-mono bnd (Dy-lift ∣ z ∣ (z , NP.≤-refl , e))
  where
  bnd : ∣ z ∣ ×ₙ 2 ^ ∣ z ∣ ≤ 2 ^ ((d +ₙ ∣ z ∣) +ₙ (d +ₙ ∣ z ∣))
  bnd = NP.≤-trans (arith ∣ z ∣) (NP.^-monoʳ-≤ 2 (NP.+-mono-≤ (NP.m≤n+m ∣ z ∣ d) (NP.m≤n+m ∣ z ∣ d)))

-- A bound for a function on Fin n.
fin-bound : ∀ n (f : Fin n → ℕ) → Σ ℕ λ H → ∀ k → f k ≤ H
fin-bound zero    f = 0 , λ ()
fin-bound (suc n) f with fin-bound n (λ k → f (Fin.suc k))
... | H , p = f Fin.zero +ₙ H , λ { Fin.zero → NP.m≤m+n _ H ; (Fin.suc k) → NP.≤-trans (p k) (NP.m≤n+m H (f Fin.zero)) }

-- One height for all entries.
finite-height : ∀ {ds} {T : Tensor ds} → EntryDyadic T → Σ ℕ λ H → ∀ i → Ht H (T i)
finite-height {ds} {T} dT with fin-bound (size ds) (λ k → proj₁ (dyadic-height (dT (enum ds k))))
... | H , p = H , λ i → ≡.subst (λ j → Ht H (T j)) (enum-ix ds i)
  (Ht-mono (p (ix ds i)) (proj₂ (dyadic-height (dT (enum ds (ix ds i))))))

-- From a common height to the hypothesis `Bounded`.
height-bounded : ∀ {ds} {T : Tensor ds} {H} → (∀ i → Ht H (T i)) → Bounded H (H +ₙ H) T
height-bounded h = h

Bounded-mono : ∀ {ds} {T : Tensor ds} {H H′} → H ≤ H′ → (∀ i → Ht H (T i)) → Bounded H′ (H′ +ₙ H′) T
Bounded-mono le h i = Ht-mono le (h i)

-- Three finite dyadic tensors, of arbitrary shapes, have one common bound.
common-three : ∀ {ds es fs} {X : Tensor ds} {Y : Tensor es} {Z : Tensor fs} → EntryDyadic X → EntryDyadic Y → EntryDyadic Z →
  Σ ℕ λ H → Bounded H (H +ₙ H) X × Bounded H (H +ₙ H) Y × Bounded H (H +ₙ H) Z
common-three dX dY dZ with finite-height dX | finite-height dY | finite-height dZ
... | hx , px | hy , py | hz , pz = H ,
  Bounded-mono (NP.≤-trans (NP.m≤m+n hx hy) (NP.m≤m+n (hx +ₙ hy) hz)) px ,
  Bounded-mono (NP.≤-trans (NP.m≤n+m hy hx) (NP.m≤m+n (hx +ₙ hy) hz)) py ,
  Bounded-mono (NP.m≤n+m hz (hx +ₙ hy)) pz
  where
  H : ℕ
  H = (hx +ₙ hy) +ₙ hz

-- Compatibility of ⪯M with ⊕ (Lemma 5.2).
dsum-⪯M : ∀ {d e ds es fs} (z : Zip _+ₙ_ (d ∷ ds) (e ∷ es) fs) {X Y : Tensor (d ∷ ds)} {Z : Tensor (e ∷ es)} →
  EntryDyadic X → EntryDyadic Y → EntryDyadic Z → X ⪯M Y → direct z X Z ⪯M direct z Y Z
dsum-⪯M {d} {e} {ds} {es} {fs} z {X} {Y} {Z} dX dY dZ (B , lin , hyp) with common-three dX dY dZ
... | H , bX , bY , bZ with Package.dsum-⪯ {d} {e} {ds} {es} {fs} z {X} {Y} {Z} {H} {H +ₙ H} bX bY bZ B hyp
...   | B′ , pres , r = B′ , pres lin , r

{-# OPTIONS --safe --without-K #-}
-- Discharges hypotheses of `Arithmetic.PreflatAdapters` / `PreflatTriangleWiring` (Eto v4, Defs 3.1, 3.2, Lemma A.5).
-- Source: https://hexagonmath.org/pdf/2612.04265v4 . No preflat is claimed to exist.
--
-- Hypothesis                      Status
-- ⊗-nz (Powers)                   proved in every TensorWorld: ⟨1⟩⊗⟨1⟩ ≲ s⊗t (`⊗-nz`)
-- Grouping A, A d = F⟨d+1⟩        proved from ⟨n+1⟩ ≲ ⟨a+1⟩⊗⟨b+1⟩ (`groupingA`); abstract laws suffice
-- Grouping L, L w = F(emb (triangle (w+1)))   proved (`Triangle.grouping`) from the concrete restriction
--                                 kron (triangle a) (triangle b) ≥ triangle n, n ≤ ab (`TriangleKronecker.kron-triangle`),
--                                 and the hypotheses `emb-kron` (emb (kron X Y) ≲ emb X ⊗ emb Y), `emb-nz`, `emb-restr`
-- Open: `emb-kron`, `emb-nz` for a concrete embedding; local-cost regrouping s′ ≲ push∗ h ⟨suc d⟩ ⊗ j.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Data.Nat.Base using (ℕ; suc; _≤_; s≤s) renaming (_*_ to _·_)
open import Relation.Nullary using (¬_)
open import Arithmetic.Preflat

module Arithmetic.PreflatGrouping
  (M : CommutativeMonoid _ _) (let open CommutativeMonoid M)
  (_≤v_ : Carrier → Carrier → Set)
  (isPO : IsPartialOrder _≈_ _≤v_)
  (∙-mono : ∀ {x y u v} → x ≤v y → u ≤v v → (x ∙ u) ≤v (y ∙ v))
  (cancelˡ : ∀ {x y z} → x ∙ y ≈ x ∙ z → y ≈ z)
  (W : TensorWorld) (let open TensorWorld W)
  (Place Hom Pt : Set)
  (_∘ʰ_ : Place → Hom → Place) (push∗ : Hom → T → T)
  (wirePlace : Pt → Pt → Place) (wireT : Pt → Pt → T)
  (len : Pt → Pt → Carrier)
  (P : Over.Preflat M _≤v_ isPO ∙-mono cancelˡ W Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len)
  (y : Place)
  {r s} (R : CommutativeSemiring r s)
  where

open IsPartialOrder isPO renaming (refl to ≤-refl; trans to ≤-trans; reflexive to ≤-reflexive)
open import Data.Fin.Base using (inject≤; toℕ)
open import Data.Fin.Properties using (toℕ-inject≤; toℕ-injective)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Legwise using (module Ops; Zip)
open Ops R using (kron)
open import Arithmetic.TriangleSelection R using (triangle; three)
open import Arithmetic.TriangleKronecker R using (zip3; kron-triangle)
import Arithmetic.LinearOverhead M _≤v_ ≤-reflexive ≤-trans ∙-mono as LO
open Over.Preflat P using (F; mul)

module Triangle
  (emb : ∀ {m} → Tensor (three m) → T)
  (emb-restr : ∀ {m n} {X : Tensor (three m)} {U : Tensor (three n)} → Restricts X U → emb U ≲ emb X)
  (emb-kron : ∀ a b (X : Tensor (three a)) (Y : Tensor (three b)) → emb (kron (zip3 a b) X Y) ≲ (emb X ⊗ emb Y))
  (emb-nz : ∀ w → ¬ IsZero (emb (triangle (suc w))))
  where

  L : ℕ → Carrier
  L w = F y (emb (triangle (suc w)))

  private
    inj : ∀ {n m} (le : n ≤ m) {p q} → inject≤ p le ≡ inject≤ q le → p ≡ q
    inj le {p} {q} e = toℕ-injective (E.trans (E.sym (toℕ-inject≤ p le)) (E.trans (E.cong toℕ e) (toℕ-inject≤ q le)))

  -- L n ≤ L a ∙ L b whenever n + 1 ≤ (a + 1)(b + 1).
  grouping : LO.Grouping L
  grouping {n} a b le = ≤-trans
    (Over.Preflat.mono P y (emb-nz n)
      (≲-trans (emb-restr (kron-triangle {suc a} {suc b} {suc n} (λ p → inject≤ p le) (inj le))) (emb-kron (suc a · suc a) (suc b · suc b) (triangle (suc a)) (triangle (suc b)))))
    (≤-reflexive (mul y (emb-nz a) (emb-nz b)))

-- Grouping A, A d = F y ⟨d+1⟩: needs only the abstract laws, via ⟨n+1⟩ ≲ ⟨(a+1)(b+1)⟩ ≲ ⟨a+1⟩ ⊗ ⟨b+1⟩.
A : ℕ → Carrier
A d = F y ⟨ suc d ⟩

groupingA : LO.Grouping A
groupingA {n} a b le = ≤-trans
  (Over.Preflat.mono P y (unit-nz n) (≲-trans (unit-mono le) (unit-mul⁻ (suc a) (suc b))))
  (≤-reflexive (mul y (unit-nz a) (unit-nz b)))

-- `PreflatAdapters.Powers.⊗-nz` holds in every tensor world: ⟨1⟩ ⊗ ⟨1⟩ ≲ s ⊗ t and ⟨1⟩ ⊗ ⟨1⟩ is nonzero.
⊗-nz : ∀ {s t} → ¬ IsZero s → ¬ IsZero t → ¬ IsZero (s ⊗ t)
⊗-nz ns nt = nz-≲ (⊗-mono (unit-below ns) (unit-below nt)) (nz-≲ (unit-mul⁻ 1 1) (unit-nz 0))

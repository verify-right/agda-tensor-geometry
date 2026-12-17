{-# OPTIONS --safe --without-K #-}
-- The reduced operator of a square-zero map relative to a coordinate split (atg_11 §7; Bravyi–Hastings Lemmas 7–9).
--
-- M = V ⊕ V> with additive maps W, W> such that x = W x + W> x (only this is used), d square-zero, and
-- S> = W d (W> M). Results, for any abelian group:
--   `in-S` / `wd-S`: W d maps S> into S>, so δ′ = W d is well defined on V / S>;
--   `wd²-S`: (W d)(W d x) ∈ S> for all x, so (δ′)² = 0 on V / S>;
--   `wd-injective`: if d is good (ker d ∩ V> = 0), W d is injective on V>, so S> has the size of V>.
-- Homology preservation H(δ′) ≅ H(δ) is not formalized here; it is block Gaussian elimination of V> against S>
-- (see ATG-BLOCKERS.md, atg_11 §7).
open import Algebra.Bundles using (AbelianGroup)
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; hom-ε)
module Algebra.ReducedOperator {a ℓ} {M : AbelianGroup a ℓ}
  (d W W> : AddMap M M)
  (split : ∀ x → AbelianGroup._≈_ M x (AbelianGroup._∙_ M (W ⟨$⟩ x) (W> ⟨$⟩ x)))
  (dd : ∀ x → AbelianGroup._≈_ M (d ⟨$⟩ (d ⟨$⟩ x)) (AbelianGroup.ε M)) where

open AbelianGroup M renaming (Carrier to C)
open import Data.Product.Base using (Σ-syntax; _,_)

private
  _$_ : AddMap M M → C → C
  f $ x = f ⟨$⟩ x
  infixr 20 _$_

  -- Additive maps commute with inverses.
  hom-⁻¹ : (f : AddMap M M) → ∀ x → f $ (x ⁻¹) ≈ (f $ x) ⁻¹
  hom-⁻¹ f x = Algebra.Properties.Group.inverseʳ-unique group (f $ x) (f $ (x ⁻¹))
    (trans (sym (AddMap.hom f x (x ⁻¹))) (trans (AddMap.cong f (inverseʳ x)) (hom-ε f)))
    where import Algebra.Properties.Group

-- Elements of S> = W d (V>), with V> = image of W>.
S> : C → Set _
S> y = Σ[ v ∈ C ] (y ≈ W $ d $ W> $ v)

-- d (W u) = (d (W> u))⁻¹ whenever d u = 0.
private
  d-W : ∀ u → d $ u ≈ ε → d $ W $ u ≈ (d $ W> $ u) ⁻¹
  d-W u du = Algebra.Properties.Group.inverseˡ-unique group (d $ W $ u) (d $ W> $ u)
    (trans (sym (AddMap.hom d (W $ u) (W> $ u))) (trans (AddMap.cong d (sym (split u))) du))
    where import Algebra.Properties.Group

-- (W d)(W d x) ∈ S> for every x: (δ′)² = 0 on V / S>.
wd²-S : ∀ x → S> (W $ d $ W $ d $ x)
wd²-S x = (d $ x) ⁻¹ , trans (AddMap.cong W (d-W (d $ x) (dd x)))
  (AddMap.cong W (trans (sym (hom-⁻¹ d (W> $ d $ x))) (AddMap.cong d (sym (hom-⁻¹ W> (d $ x))))))

-- W d maps S> into S>: δ′ is well defined on V / S>.
wd-S : ∀ y → S> y → S> (W $ d $ y)
wd-S y (v , e) = let (v′ , e′) = wd²-S (W> $ v) in v′ , trans (AddMap.cong W (AddMap.cong d e)) e′

-- Goodness makes W d injective on V> = {x | W x = 0}.
wd-injective : (∀ x → W $ x ≈ ε → d $ x ≈ ε → x ≈ ε) →
  ∀ x → W $ x ≈ ε → W $ d $ x ≈ ε → x ≈ ε
wd-injective good x Wx Wdx = good x Wx (good (d $ x) Wdx (dd x))

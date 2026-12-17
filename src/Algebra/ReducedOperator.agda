{-# OPTIONS --safe --without-K #-}
-- The reduced operator of a square-zero map relative to a coordinate split (atg_11 §7; Bravyi–Hastings Lemmas 7–9).
--
-- M = V ⊕ V> with additive maps W, W> such that x = W x + W> x (only this is used), d square-zero, and
-- S> = W d (W> M). Results, for any abelian group:
--   `in-S` / `wd-S`: W d maps S> into S>, so δ′ = W d is well defined on V / S>;
--   `wd²-S`: (W d)(W d x) ∈ S> for all x, so (δ′)² = 0 on V / S>;
--   `wd-injective`: if d is good (ker d ∩ V> = 0), W d is injective on V>, so S> has the size of V>.
-- Homology (Lemma 9): Φ x = W x maps cycles to δ′-cycles mod S> (`Φ-cycle`) and boundaries to boundaries
-- (`Φ-boundary`); under goodness it is injective on homology (`Φ-injective`), and with W W> = 0 surjective
-- (`Φ-surjective`), all with explicit witnesses. So H(δ′) ≅ H(δ) without quotient types.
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

------------------------------------------------------------------------
-- Homology: Φ x = W x induces H(d) ≅ H(δ′) on V / S> (Bravyi–Hastings Lemma 9), stated through explicit witnesses.

private
  ⁻¹-∙ : ∀ x y → (x ∙ y) ⁻¹ ≈ x ⁻¹ ∙ y ⁻¹
  ⁻¹-∙ x y = sym (Algebra.Properties.AbelianGroup.⁻¹-∙-comm M x y)
    where import Algebra.Properties.AbelianGroup

  -- (x ∙ y⁻¹) ≈ ε ⇒ x ≈ y.
  cancel : ∀ x y → x ∙ y ⁻¹ ≈ ε → x ≈ y
  cancel x y e = trans (sym (identityʳ x)) (trans (∙-congˡ (sym (inverseˡ y))) (trans (sym (assoc x (y ⁻¹) y))
    (trans (∙-congʳ e) (identityˡ y))))

  ε⁻¹ : ε ⁻¹ ≈ ε
  ε⁻¹ = Algebra.Properties.Group.ε⁻¹≈ε group
    where import Algebra.Properties.Group

  -- W (x ∙ y⁻¹), W d (x ∙ y) expansions.
  W-diff : ∀ (f : AddMap M M) x y → f $ (x ∙ y ⁻¹) ≈ (f $ x) ∙ (f $ y) ⁻¹
  W-diff f x y = trans (AddMap.hom f x (y ⁻¹)) (∙-congˡ (hom-⁻¹ f y))

  self-diff : ∀ {p q} → p ≈ q → p ∙ q ⁻¹ ≈ ε
  self-diff e = trans (∙-congʳ e) (inverseʳ _)

-- Cycles of d go to δ′-cycles modulo S>.
Φ-cycle : ∀ x → d $ x ≈ ε → W $ d $ W $ x ≈ W $ d $ W> $ (x ⁻¹)
Φ-cycle x cx = AddMap.cong W (trans (d-W x cx) (trans (sym (hom-⁻¹ d (W> $ x))) (AddMap.cong d (sym (hom-⁻¹ W> x)))))

-- Boundaries of d go to δ′-boundaries modulo S>.
Φ-boundary : ∀ x y → x ≈ d $ y → W $ x ≈ (W $ d $ W $ y) ∙ (W $ d $ W> $ y)
Φ-boundary x y e = trans (AddMap.cong W (trans e (AddMap.cong d (split y)))) (trans (AddMap.cong W (AddMap.hom d (W $ y) (W> $ y))) (AddMap.hom W _ _))

-- Injectivity on homology (goodness): if W x is a δ′-boundary modulo S>, x is a d-boundary.
Φ-injective : (∀ x → W $ x ≈ ε → d $ x ≈ ε → x ≈ ε) →
  ∀ x z v → d $ x ≈ ε → W $ x ≈ (W $ d $ z) ∙ (W $ d $ W> $ v) → x ≈ d $ (z ∙ W> $ v)
Φ-injective good x z v cx e = cancel x _ (good t Wt dt)
  where
  t = x ∙ (d $ (z ∙ W> $ v)) ⁻¹
  Wt : W $ t ≈ ε
  Wt = trans (W-diff W x (d $ (z ∙ W> $ v)))
    (self-diff (trans e (sym (trans (AddMap.cong W (AddMap.hom d z (W> $ v))) (AddMap.hom W _ _)))))
  dt : d $ t ≈ ε
  dt = trans (W-diff d x (d $ (z ∙ W> $ v))) (trans (∙-cong cx (trans (⁻¹-cong (dd _)) ε⁻¹)) (identityˡ ε))

-- Surjectivity on homology (goodness, W W> = 0): a δ′-cycle modulo S> lifts to a d-cycle with the same W-part.
Φ-surjective : (∀ x → W $ x ≈ ε → d $ x ≈ ε → x ≈ ε) → (∀ v → W $ W> $ v ≈ ε) →
  ∀ y v → W $ d $ y ≈ W $ d $ W> $ v → Σ[ x ∈ C ] ((d $ x ≈ ε) Data.Product.Base.× (W $ x ≈ W $ y))
Φ-surjective good WW> y v e = x , dx , Wx
  where
  import Data.Product.Base
  x = y ∙ (W> $ v) ⁻¹
  dx : d $ x ≈ ε
  dx = good (d $ x) (trans (W-diff (record { _⟨$⟩_ = λ u → W $ d $ u ; cong = λ q → AddMap.cong W (AddMap.cong d q)
                                            ; hom = λ p q → trans (AddMap.cong W (AddMap.hom d p q)) (AddMap.hom W _ _) }) y (W> $ v))
                             (self-diff e)) (dd x)
  Wx : W $ x ≈ W $ y
  Wx = trans (W-diff W y (W> $ v)) (trans (∙-congˡ (trans (⁻¹-cong (WW> v)) ε⁻¹)) (identityʳ _))

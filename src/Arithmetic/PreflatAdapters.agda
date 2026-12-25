{-# OPTIONS --safe --without-K #-}
-- Adapters from an abstract `Arithmetic.Preflat.Over.Preflat` (Eto v4, Defs 3.1, 3.2) to the hypotheses
-- of `CopyPrice` (Lemma A.3), `LinearOverhead` and `TrianglePrice` (Lemma A.5).
-- Source: https://hexagonmath.org/pdf/2612.04265v4 . Nothing here asserts that a preflat exists.
--
-- Field                       Exact type                                   Status
-- CopyPrice.restriction       u ≲ t → F u ≤ F t                            proved under `dec : IsZero t ⊎ ¬ IsZero t`
--                                                                          (without `dec`: only the guard ¬IsZero u)
-- CopyPrice.power-bound       k × F t ≤ F (t ⊗^ k)                         proved under `dec` alone, no guard on t
-- CopyPrice.global-cost       F (⟨suc d⟩ ⊗ t ⊗^ k) ≤ (k × F t) ∙ F⟨suc d⟩  proved for ¬IsZero t and a product-nonzero
--                                                                          hypothesis `⊗-nz` (the sum-free nonzero-divisor law);
--                                                                          unguarded form also needs ⟨_⟩⊗ zero ↦ zero, not given
-- CopyPrice.local-cost        F s′ ≤ F j ∙ F(y∘h)⟨suc d⟩                   proved from a regrouping hypothesis
--                                                                          s′ ≲ push∗ h ⟨suc d⟩ ⊗ j; the regrouping of slices is
--                                                                          concrete (Tensor.Legwise), not part of the abstract world
-- LinearOverhead.Archimedean  carrier fact of V, hypothesis `Arch`; it implies the form used by `Derived.unique`
-- Grouping A / Grouping L     not derivable abstractly: needs the multi-site diagonal identity; hypothesis
-- TrianglePrice.shared        t × F⟨2⟩ ≤ F (label (2^t))                   proved from ⟨m⟩ ≲ label m (hypothesis `label-⟨⟩`)
-- TrianglePrice.wires         F (triangle (suc w)) ≤ L w                   holds by `refl` for L w := F (triangle (suc w))
-- TrianglePrice.nonneg        ε ≤ L 0                                      proved under `dec`
--
-- The Behrend supply (`Combinatorics.BehrendCleared`) is not an input to these fields: `TrianglePrice` obtains
-- its packing from `Pack.Witness.packing` (explicit digit construction), and `shared` follows from (mul) and the
-- 0/1 restriction ⟨2⟩^⊗t ≲ ⟨2^t⟩. The Behrend bound would replace the packing in a sharper exponent, not here.
-- The wire law is not used by these fields.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (m^n>0)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Arithmetic.Preflat

module Arithmetic.PreflatAdapters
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
  where

open IsPartialOrder isPO renaming (refl to ≤-refl; trans to ≤-trans; antisym to ≤-antisym; reflexive to ≤-reflexive)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
import Arithmetic.BinarySqueeze as BS
import Arithmetic.LinearOverhead M _≤v_ ≤-reflexive ≤-trans ∙-mono as LO
open Over M _≤v_ isPO ∙-mono cancelˡ W Place Hom Pt _∘ʰ_ push∗ wirePlace wireT len using (module Derived)
open Over.Preflat P
open Derived P y
open BS.Tensors _≲_ ≲-refl ≲-trans ⟨_⟩ _⊗_ unit-mono unit-mul unit-mul⁻ ⊗-mono
  using (_⊗^_; power-unit; unit-power)

private
  f = F y
  Dec = ∀ t → IsZero t ⊎ ¬ IsZero t

  k×-cong : ∀ k {a b} → a ≈ b → (k × a) ≈ (k × b)
  k×-cong zero    _ = refl
  k×-cong (suc k) p = ∙-cong p (k×-cong k p)

  k×ε : ∀ k → (k × ε) ≈ ε
  k×ε zero    = refl
  k×ε (suc k) = trans (∙-cong refl (k×ε k)) (identityˡ ε)

------------------------------------------------------------------------
-- Nonnegativity and restriction (CopyPrice.restriction)

module _ (dec : Dec) where
  nonneg-all : ∀ t → ε ≤v f t
  nonneg-all t with dec t
  ... | inj₁ z  = ≤-reflexive (sym (F-zero y z))
  ... | inj₂ nz = nonneg nz

  -- Case split on IsZero u: a zero target costs ε ≤ F t.
  restriction : ∀ {t u} → u ≲ t → f u ≤v f t
  restriction {u = u} r with dec u
  ... | inj₁ z  = ≤-trans (≤-reflexive (F-zero y z)) (nonneg-all _)
  ... | inj₂ nz = mono y nz r

-- Guarded form, no decidability.
restriction-nz : ∀ {t u} → ¬ IsZero u → u ≲ t → f u ≤v f t
restriction-nz nz r = mono y nz r

------------------------------------------------------------------------
-- Powers (CopyPrice.power-bound, global-cost). `⊗-nz` says nonzero tensors have nonzero product.

module Powers (⊗-nz : ∀ {s t} → ¬ IsZero s → ¬ IsZero t → ¬ IsZero (s ⊗ t)) where
  powNZ : ∀ {t} k → ¬ IsZero t → ¬ IsZero (t ⊗^ k)
  powNZ zero    _  = unit-nz 0
  powNZ (suc k) nz = ⊗-nz nz (powNZ k nz)

  power-exact : ∀ {t} k → ¬ IsZero t → f (t ⊗^ k) ≈ (k × f t)
  power-exact zero    _  = F-one
  power-exact (suc k) nz = trans (mul y nz (powNZ k nz)) (∙-cong refl (power-exact k nz))

  power-bound : Dec → ∀ k t → (k × f t) ≤v f (t ⊗^ k)
  power-bound dec k t with dec t
  ... | inj₂ nz = ≤-reflexive (sym (power-exact k nz))
  ... | inj₁ z  = ≤-trans (≤-reflexive (trans (k×-cong k (F-zero y z)) (k×ε k))) (nonneg-all dec _)

  -- B d := F⟨suc d⟩ at the placement y.
  global-cost : ∀ k d {t} → ¬ IsZero t → f (⟨ suc d ⟩ ⊗ (t ⊗^ k)) ≤v ((k × f t) ∙ f ⟨ suc d ⟩)
  global-cost k d nz = ≤-reflexive
    (trans (mul y (unit-nz d) (powNZ k nz))
      (trans (∙-cong refl (power-exact k nz)) (comm _ _)))

  -- local-cost with A d := F(y ∘ h)⟨suc d⟩, from a regrouping s′ ≲ push∗ h ⟨suc d⟩ ⊗ j.
  local-cost : (push-nz : ∀ h {t} → ¬ IsZero t → ¬ IsZero (push∗ h t)) →
    ∀ h d {s′ j} → ¬ IsZero s′ → ¬ IsZero j →
    s′ ≲ (push∗ h ⟨ suc d ⟩ ⊗ j) → f s′ ≤v (f j ∙ F (y ∘ʰ h) ⟨ suc d ⟩)
  local-cost push-nz h d {s′} {j} nzs nzj reg = ≤-trans (mono y nzs reg)
    (≤-reflexive (trans (mul y nzp nzj) (trans (∙-cong (push y h (unit-nz d)) refl) (comm _ _))))
    where nzp = push-nz h (unit-nz d)

------------------------------------------------------------------------
-- Archimedean (LinearOverhead.Archimedean is a carrier fact).

arch-form : LO.Archimedean →
  ∀ x z → (∀ m → (m × x) ≤v (f ⟨ 2 ⟩ ∙ (m × z))) → x ≤v z
arch-form Arch x z h = Arch x z (f ⟨ 2 ⟩) (λ i → ≤-trans (h (suc i)) (≤-reflexive (comm _ _)))

------------------------------------------------------------------------
-- TrianglePrice.shared

module Shared (label : ℕ → T) (label-⟨⟩ : ∀ m → ⟨ m ⟩ ≲ label m) where
  shared : ∀ t → (t × f ⟨ 2 ⟩) ≤v f (label (2 ^ t))
  shared t = ≤-trans (≤-reflexive (sym (price-pow 2 t two)))
    (≤-trans (mono y (pow-nz 2 t two) (power-unit 2 t)) (mono y (pos⟨⟩ (2 ^ t) (m^n>0 2 t)) (label-⟨⟩ _)))
    where two = s≤s z≤n

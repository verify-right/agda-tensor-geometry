{-# OPTIONS --safe --without-K #-}
-- Preflat price (Eto, "The Integers We Thought We Knew", v4, Definitions 3.1 and 3.2): the laws
-- (zero), (mono), (mul), (push) and the all-pairs wire law, with no sum law.
-- Source: https://hexagonmath.org/pdf/2612.04265v4 (laws as audited; see Definitions 3.1, 3.2).
--
-- The tensor side is abstract (`TensorWorld`): a preorder of restriction, a zero predicate, diagonal
-- tensors ⟨n⟩ and a product ⊗ with the 0/1 diagonal restriction laws used by `Arithmetic.BinarySqueeze`.
-- Prices take values in a cancellative ordered commutative monoid `V` (the carrier of log prices).
-- Geometric lengths are kept separate: `len : Pt → Pt → V` is a parameter, not a field of `V`.
--
-- Proved from the laws (Eto, text of Definition 3.2): F⟨1⟩ = 0, (const) for one-site nonzero tensors,
-- scalar invariance, F ≥ 0 on nonzero tensors, F is monotone on ⟨n⟩ (`grows`), and
-- a·d ≤ m·F⟨q⟩ ≤ (a+1)·d with d = F⟨2⟩ whenever 2^a ≤ q^m < 2^(a+1); with `Arch`, F⟨q⟩ is the unique
-- value with these bounds (the binary form of F⟨q⟩ = δ·log q).
--
-- Not claimed: that a preflat exists, that the rank-product model is one, or any spectral statement.
-- `Arithmetic.BinarySqueeze.Prices` is NOT instantiated: its `F-mul⁻` is stated for all m n including
-- m = 0, where (mul) does not apply (F(0) = 0 ≠ F⟨n⟩). Here the same squeeze is proved for q ≥ 1 and the
-- tensor-level squeeze `BinarySqueeze.Tensors.squeeze` is reused.
--
-- Adapters to CopyPrice / LinearOverhead / TrianglePrice are not provided; the undischarged fields
-- (types as in reports/PF-A-preflat-audit.md §2) are:
--   LinearOverhead.Archimedean : ∀ a b d → (∀ i → suc i × a ≤ (suc i × b) ∙ d) → a ≤ b   (carrier fact of V)
--   Grouping A : n+1 ≤ (a+1)(b+1) → A n ≤ A a ∙ A b    (A d = F⟨d+1⟩ on I∪{z}; needs a multi-site diagonal identity)
--   CopyPrice.restriction : Restricts T U → F U ≤ F T   (unguarded; needs the case split IsZero U, undecidable here)
--   CopyPrice.local-cost / global-cost / power-bound    (need regrouping (push) instances and ¬IsZero guards)
--   TrianglePrice.shared : t × δ ≤ F (label (2^t))      (three-wire decomposition, not (mul) alone)
module Arithmetic.Preflat where

open import Algebra.Bundles using (CommutativeMonoid)
open import Relation.Binary.Structures using (IsPartialOrder)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (m^n>0)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _∧_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Arithmetic.BinarySqueeze using (floor2; Floor)
import Arithmetic.BinarySqueeze as BS

------------------------------------------------------------------------
-- Abstract tensors: restriction preorder, zero, diagonal tensors, product.

record TensorWorld : Set₁ where
  infix 4 _≲_
  infixr 7 _⊗_
  field
    T       : Set
    _≲_     : T → T → Set
    ≲-refl  : ∀ {x} → x ≲ x
    ≲-trans : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z
    IsZero  : T → Set
    ⟨_⟩     : ℕ → T
    _⊗_     : T → T → T
    -- 0/1 diagonal restriction laws
    unit-mono  : ∀ {m n} → m ≤ n → ⟨ m ⟩ ≲ ⟨ n ⟩
    unit-mul   : ∀ m n → (⟨ m ⟩ ⊗ ⟨ n ⟩) ≲ ⟨ m * n ⟩
    unit-mul⁻  : ∀ m n → ⟨ m * n ⟩ ≲ (⟨ m ⟩ ⊗ ⟨ n ⟩)
    ⊗-mono     : ∀ {x x′ y y′} → x ≲ x′ → y ≲ y′ → (x ⊗ y) ≲ (x′ ⊗ y′)
    -- zero and nonzero
    unit-nz    : ∀ n → ¬ IsZero ⟨ suc n ⟩
    unit-below : ∀ {x} → ¬ IsZero x → ⟨ 1 ⟩ ≲ x
    nz-≲       : ∀ {x y} → x ≲ y → ¬ IsZero x → ¬ IsZero y

------------------------------------------------------------------------
-- Preflat over a cancellative ordered commutative monoid V.

module Over (M : CommutativeMonoid _ _) (let open CommutativeMonoid M)
  (_≤v_ : Carrier → Carrier → Set)
  (isPO : IsPartialOrder _≈_ _≤v_)
  (∙-mono : ∀ {x y u v} → x ≤v y → u ≤v v → (x ∙ u) ≤v (y ∙ v))
  (cancelˡ : ∀ {x y z} → x ∙ y ≈ x ∙ z → y ≈ z)
  (W : TensorWorld) (let open TensorWorld W)
  (Place Hom Pt : Set)
  (_∘ʰ_ : Place → Hom → Place) (push∗ : Hom → T → T)
  (wirePlace : Pt → Pt → Place) (wireT : Pt → Pt → T)
  (len : Pt → Pt → Carrier)          -- geometric length, valued in V
  where

  open IsPartialOrder isPO renaming (refl to ≤-refl; trans to ≤-trans; antisym to ≤-antisym; reflexive to ≤-reflexive)
  open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)

  record Preflat : Set where
    field
      F    : Place → T → Carrier
      F-zero : ∀ y {t} → IsZero t → F y t ≈ ε
      mono : ∀ y {s t} → ¬ IsZero s → s ≲ t → F y s ≤v F y t
      mul  : ∀ y {s t} → ¬ IsZero s → ¬ IsZero t → F y (s ⊗ t) ≈ F y s ∙ F y t
      push : ∀ y {t} (h : Hom) → ¬ IsZero t → F y (push∗ h t) ≈ F (y ∘ʰ h) t
      wire : ∀ p q → F (wirePlace p q) (wireT p q) ≈ len p q

  module Derived (P : Preflat) (y : Place) where
    open Preflat P
    private
      f = F y
      one-nz : ¬ IsZero ⟨ 1 ⟩
      one-nz = unit-nz 0
      one⊗-nz : ¬ IsZero (⟨ 1 ⟩ ⊗ ⟨ 1 ⟩)
      one⊗-nz = nz-≲ (unit-mul⁻ 1 1) one-nz

    -- F⟨1⟩ = 0 by cancellation: F⟨1⟩ ∙ F⟨1⟩ = F(⟨1⟩⊗⟨1⟩) = F⟨1⟩ = F⟨1⟩ ∙ ε.
    F-one : f ⟨ 1 ⟩ ≈ ε
    F-one = cancelˡ {f ⟨ 1 ⟩} (trans (trans (sym (mul y one-nz one-nz)) step) (sym (identityʳ _)))
      where step : f (⟨ 1 ⟩ ⊗ ⟨ 1 ⟩) ≈ f ⟨ 1 ⟩
            step = ≤-antisym (mono y one⊗-nz (unit-mul 1 1)) (mono y one-nz (unit-mul⁻ 1 1))

    -- F ≥ 0 on nonzero tensors.
    nonneg : ∀ {t} → ¬ IsZero t → ε ≤v f t
    nonneg nz = ≤-trans (≤-reflexive (sym F-one)) (mono y one-nz (unit-below nz))

    -- (const): a nonzero tensor restriction-equivalent to ⟨1⟩ (one site, constant) has price 0.
    const : ∀ {t} → ¬ IsZero t → t ≲ ⟨ 1 ⟩ → f t ≈ ε
    const nz r = trans (≤-antisym (mono y nz r) (mono y one-nz (unit-below nz))) F-one

    -- Scalar invariance: restriction-equivalent nonzero tensors have equal price.
    invariant : ∀ {s t} → ¬ IsZero s → s ≲ t → t ≲ s → f s ≈ f t
    invariant nz r r′ = ≤-antisym (mono y nz r) (mono y (nz-≲ r nz) r′)

    -- 0/1 diagonal restriction: the price of ⟨n+1⟩ grows with n.
    grows : ∀ {m n} → m ≤ n → f ⟨ suc m ⟩ ≤v f ⟨ suc n ⟩
    grows m≤n = mono y (unit-nz _) (unit-mono (s≤s m≤n))

    ------------------------------------------------------------------
    -- Powers and the binary squeeze, for sizes q ≥ 1.
    open BS.Tensors _≲_ ≲-refl ≲-trans ⟨_⟩ _⊗_ unit-mono unit-mul unit-mul⁻ ⊗-mono
      using (_⊗^_; power-unit; unit-power; squeeze)

    pos⟨⟩ : ∀ n → 0 < n → ¬ IsZero ⟨ n ⟩
    pos⟨⟩ (suc k) _ = unit-nz k

    pow-nz : ∀ q m → 0 < q → ¬ IsZero (⟨ q ⟩ ⊗^ m)
    pow-nz q m 0<q = nz-≲ (unit-power q m) (pos⟨⟩ (q ^ m) (pos^ q m 0<q))
      where pos^ : ∀ q m → 0 < q → 0 < q ^ m
            pos^ (suc q) m _ = m^n>0 (suc q) m

    -- F(⟨q⟩^{⊗m}) = m·F⟨q⟩ from (mul).
    price-pow : ∀ q m → 0 < q → f (⟨ q ⟩ ⊗^ m) ≈ m × f ⟨ q ⟩
    price-pow q zero    _   = F-one
    price-pow q (suc m) 0<q =
      trans (mul y (pos⟨⟩ q 0<q) (pow-nz q m 0<q))
            (CommutativeMonoid.∙-cong M (CommutativeMonoid.refl M) (price-pow q m 0<q))

    -- a·d ≤ m·F⟨q⟩ ≤ (a+1)·d, d = F⟨2⟩, whenever 2^a ≤ q^m < 2^(a+1).
    price-squeeze : ∀ q m a → 0 < q → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a →
      (a × f ⟨ 2 ⟩) ≤v (m × f ⟨ q ⟩) ∧ (m × f ⟨ q ⟩) ≤v (suc a × f ⟨ 2 ⟩)
    price-squeeze q m a 0<q lo hi with squeeze q m a lo hi
    ... | lo′ , hi′ =
      ≤-trans (≤-reflexive (sym (price-pow 2 a two)))
        (≤-trans (mono y (pow-nz 2 a two) (≲-trans (power-unit 2 a) lo′)) (≤-reflexive (price-pow q m 0<q)))
      , ≤-trans (≤-reflexive (sym (price-pow q m 0<q)))
          (≤-trans (mono y (pow-nz q m 0<q) (≲-trans hi′ (unit-power 2 (suc a)))) (≤-reflexive (price-pow 2 (suc a) two)))
      where two : 0 < 2
            two = s≤s z≤n

    -- Uniqueness (binary form of F⟨q⟩ = δ·log q): with the Archimedean comparison `Arch`, any G
    -- with the same cleared bounds as F⟨q⟩ equals F⟨q⟩.
    unique : ∀ q → 0 < q → (G : Carrier)
      → (Arch : ∀ x z → (∀ m → (m × x) ≤v (f ⟨ 2 ⟩ ∙ (m × z))) → x ≤v z)
      → (∀ m a → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a → (a × f ⟨ 2 ⟩) ≤v (m × G))
      → (∀ m a → 2 ^ a ≤ q ^ m → q ^ m < 2 ^ suc a → (m × G) ≤v (suc a × f ⟨ 2 ⟩))
      → f ⟨ q ⟩ ≈ G
    unique q 0<q G Arch Glo Ghi = ≤-antisym (Arch _ _ λ m → up m (fl m)) (Arch _ _ λ m → dn m (fl m))
      where
      fl : ∀ m → Σ ℕ λ a → 2 ^ a ≤ q ^ m ∧ q ^ m < 2 ^ suc a
      fl m = go (q ^ m) (pos^ m)
        where
        pos^ : ∀ m → 0 < q ^ m
        pos^ m = pos^′ q m 0<q
          where pos^′ : ∀ q m → 0 < q → 0 < q ^ m
                pos^′ (suc q) m _ = m^n>0 (suc q) m
        go : ∀ n → 0 < n → Σ ℕ λ a → 2 ^ a ≤ n ∧ n < 2 ^ suc a
        go (suc n) _ with floor2 n
        ... | a , lo , hi = a , lo , hi
      up : ∀ m → (Σ ℕ λ a → 2 ^ a ≤ q ^ m ∧ q ^ m < 2 ^ suc a) → (m × f ⟨ q ⟩) ≤v (f ⟨ 2 ⟩ ∙ (m × G))
      up m (a , lo , hi) = ≤-trans (proj₂ (price-squeeze q m a 0<q lo hi)) (∙-mono ≤-refl (Glo m a lo hi))
      dn : ∀ m → (Σ ℕ λ a → 2 ^ a ≤ q ^ m ∧ q ^ m < 2 ^ suc a) → (m × G) ≤v (f ⟨ 2 ⟩ ∙ (m × f ⟨ q ⟩))
      dn m (a , lo , hi) = ≤-trans (Ghi m a lo hi) (∙-mono ≤-refl (proj₁ (price-squeeze q m a 0<q lo hi)))

{-# OPTIONS --safe --without-K #-}
-- An integral left inverse of the Gram pairing on the nonempty states of energy ≤ H.
--
-- `Arithmetic.FermionPascal.inverse` gives, for each fixed number d of fermions, a
-- kernel B_d on increasing words with Σ_{M, energy M ≤ H} B_d(I, M) · P_d(M, J) = δ(I, J)
-- for all words I, J of energy ≤ H. Here the d-blocks are assembled into one
-- left inverse on states x : State n (occupation vectors). The assembled
-- pairing is block diagonal: `blockwise K x z` is K_d(occupied x, occupied z)
-- when x and z have the same degree d, and 0 otherwise. Sums over states run over
-- the degrees d = 1, …, n and, inside each degree, over the increasing words of
-- energy ≤ H, transported to states by `FermionLabel.occupation`
-- (`FermionLabel.bounded↔label`).
--
-- `left-inverse-states` is the identity
--
--   Σ_{z, 0 < degree z, energy z ≤ H} B(x, z) · P(z, y) = blockwise δ x y
--
-- for states x, y of energy ≤ H with y nonempty, where `blockwise δ` is the
-- identity matrix of the states (`blockwise-δ-same`, `blockwise-δ-diff`,
-- `blockwise-δ-degree`). Nonemptiness is needed: the empty state is not in
-- the sum. The inverse is constructed on the truncation to energy ≤ H, as the
-- reviewed regression for n = 3, d = 2 shows: with states 01, 02, 12 of
-- energies 4, 6, 8 and cutoff 6, the truncated pairing is [[1,2],[2,5]],
-- its inverse is [[5,-2],[-2,1]], and the truncation of the inverse of the
-- full pairing, [[6,-3],[-3,2]], is not a left inverse.
--
-- Source: constructive counterpart of the assembly of the Pascal inverse over
-- the energy labels in `PascalInverse.pairing_left_inverse` and
-- `FermionFactor.exists_integral_factors` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalInverse.lean
-- and `FermionFactor.lean` in the same directory. The Lean proof obtains the
-- inverse non-constructively (`IsUnit.exists_left_inv`); here it is the explicit
-- kernel `FermionPascal.pairing⁻¹`.
module Arithmetic.FermionEnergyInverse where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Fin.Subset.Properties using (∣p∣≤n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (Bounded)
open import Arithmetic.FermionLabel
  using (occupied; occupation; degree-occupation; occupied-occupation; occupation-occupied; bounded-label)
import Arithmetic.FermionPascal as Pascal
open import Matrix.Compound ℤP.+-*-commutativeRing using (Word; Kernel; δ; Σinc; Σinc-cong)
open import Matrix.Determinant ℤP.+-*-commutativeRing using (box; box-cong; box-const-zero)
open import Matrix.CauchyBinet ℤP.+-*-commutativeRing using (term-units-same; term-units-diff; increasing-weight)
open import Arithmetic.CompoundTriangular ℤP.+-*-commutativeRing using (module Downset)

------------------------------------------------------------------------
-- Sums over degrees 1, …, m

degreeSum : ℕ → (ℕ → ℤ) → ℤ
degreeSum zero    g = 0ℤ
degreeSum (suc m) g = degreeSum m g + g (suc m)

degreeSum-zero : ∀ m g → (∀ d → d ≤ m → g d ≡ 0ℤ) → degreeSum m g ≡ 0ℤ
degreeSum-zero zero    g h = refl
degreeSum-zero (suc m) g h = trans
  (cong₂ _+_ (degreeSum-zero m g (λ d d≤m → h d (ℕP.≤-trans d≤m (ℕP.n≤1+n m)))) (h (suc m) ℕP.≤-refl))
  refl

-- A sum with a single nonzero term, at 1 ≤ d₀ ≤ m.
degreeSum-single : ∀ m d₀ g v → 0 < d₀ → d₀ ≤ m → (∀ d → d ≢ d₀ → g d ≡ 0ℤ) → g d₀ ≡ v → degreeSum m g ≡ v
degreeSum-single zero    (suc d₀) g v _ () h e
degreeSum-single (suc m) d₀ g v pos le h e with ℕP.m≤n⇒m<n∨m≡n le
... | inj₁ d₀<sm = trans
  (cong₂ _+_ (degreeSum-single m d₀ g v pos (ℕP.≤-pred d₀<sm) h e)
             (h (suc m) (λ sm≡d₀ → ℕP.<⇒≢ d₀<sm (sym sm≡d₀))))
  (ℤP.+-identityʳ v)
... | inj₂ refl = trans
  (cong₂ _+_ (degreeSum-zero m g (λ d d≤m → h d (λ d≡sm → ℕP.1+n≰n (subst-≤ d≡sm d≤m)))) e)
  (ℤP.+-identityˡ v)
  where subst-≤ : ∀ {a b c} → a ≡ b → a ≤ c → b ≤ c
        subst-≤ refl x = x

------------------------------------------------------------------------
-- Block-diagonal extension of a family of kernels

module _ {n : ℕ} where

  private
    cases : (∀ d → Kernel n n d) → (x z : State n) → Dec (degree x ≡ degree z) → ℤ
    cases K x z (yes e) = K (degree x) (occupied x refl) (occupied z (sym e))
    cases K x z (no _)  = 0ℤ

  -- K_d(x, z) for states of equal degree d, and 0 for states of different degree.
  blockwise : (∀ d → Kernel n n d) → State n → State n → ℤ
  blockwise K x z = cases K x z (degree x ℕP.≟ degree z)

  blockwise-at : ∀ K (x z : State n) d (ex : degree x ≡ d) (ez : degree z ≡ d) →
    blockwise K x z ≡ K d (occupied x ex) (occupied z ez)
  blockwise-at K x z d refl ez = at (degree x ℕP.≟ degree z)
    where
    at : ∀ dd → cases K x z dd ≡ K (degree x) (occupied x refl) (occupied z ez)
    at (yes e) = cong (λ p → K (degree x) (occupied x refl) (occupied z p)) (ℕP.≡-irrelevant (sym e) ez)
    at (no ne) = ⊥-elim (ne (sym ez))

  blockwise-off : ∀ K (x z : State n) → degree x ≢ degree z → blockwise K x z ≡ 0ℤ
  blockwise-off K x z ne = off (degree x ℕP.≟ degree z)
    where
    off : ∀ dd → cases K x z dd ≡ 0ℤ
    off (yes e) = ⊥-elim (ne e)
    off (no _)  = refl

  -- blockwise δ is the identity matrix on states.
  blockwise-δ-same : ∀ (x : State n) → blockwise (λ d → δ {n} {d}) x x ≡ 1ℤ
  blockwise-δ-same x = trans (blockwise-at (λ d → δ) x x (degree x) refl refl)
    (term-units-same (occupied x refl))

  blockwise-δ-diff : ∀ (x y : State n) → x ≢ y → blockwise (λ d → δ {n} {d}) x y ≡ 0ℤ
  blockwise-δ-diff x y ne = go (degree x ℕP.≟ degree y)
    where
    go : Dec (degree x ≡ degree y) → blockwise (λ d → δ {n} {d}) x y ≡ 0ℤ
    go (no nd) = blockwise-off (λ d → δ) x y nd
    go (yes e) = trans (blockwise-at (λ d → δ) x y (degree x) refl (sym e))
      (term-units-diff (occupied x refl) (occupied y (sym e))
        (λ eq → ne (trans (sym (occupation-occupied x refl)) (trans (cong occupation eq) (occupation-occupied y (sym e))))))

  blockwise-δ-degree : ∀ (x y : State n) → degree x ≢ degree y → blockwise (λ d → δ {n} {d}) x y ≡ 0ℤ
  blockwise-δ-degree x y = blockwise-off (λ d → δ) x y

------------------------------------------------------------------------
-- Assembly over the energy labels

module _ {n : ℕ} (H : ℕ) where

  -- Σ over the nonempty states of energy ≤ H: degrees 1, …, n, and the labels of each degree.
  stateSum : (State n → ℤ) → ℤ
  stateSum f = degreeSum n (λ d → Pascal.Σ≤ {n} {d} H (λ M → f (occupation M)))

  -- The assembled pairing and its inverse on states.
  pairing-states pairing⁻¹-states : State n → State n → ℤ
  pairing-states    = blockwise (λ d → Pascal.pairing {n} {d})
  pairing⁻¹-states  = blockwise (λ d → Pascal.pairing⁻¹ {n} {d} H)

  private
    -- The summand of the product, at fixed x, y.
    prod : State n → State n → State n → ℤ
    prod x y z = pairing⁻¹-states x z * pairing-states z y

    block : State n → State n → ℕ → ℤ
    block x y d = Pascal.Σ≤ {n} {d} H (λ M → prod x y (occupation M))

    -- Σ≤ of a function vanishing on the labels is zero.
    Σ≤-zero : ∀ d (F : Word n d → ℤ) → (∀ M → Pascal.Label H M → F M ≡ 0ℤ) → Pascal.Σ≤ {n} {d} H F ≡ 0ℤ
    Σ≤-zero d F h = trans (D.Σ≤-cong {F = F} {G = λ _ → 0ℤ} h)
      (trans (box-cong {m = n} {d = d} {G = λ _ → 0ℤ}
               (λ S → trans (cong (increasing-weight S *_) (ℤP.*-zeroʳ (D.χ S))) (ℤP.*-zeroʳ (increasing-weight S))))
             (box-const-zero {m = n} {d = d}))
      where module D = Downset {n} {d} Pascal.energy H

    block-zero : ∀ x y d → degree x ≢ d ⊎ degree y ≢ d → block x y d ≡ 0ℤ
    block-zero x y d (inj₁ nx) = Σ≤-zero d (λ M → prod x y (occupation M)) λ M lab →
      trans (cong (λ u → u * pairing-states (occupation M) y)
             (blockwise-off (λ e → Pascal.pairing⁻¹ H) x (occupation M)
               (λ e → nx (trans e (degree-occupation M (proj₁ lab)))))) (ℤP.*-zeroˡ (pairing-states (occupation M) y))
    block-zero x y d (inj₂ ny) = Σ≤-zero d (λ M → prod x y (occupation M)) λ M lab →
      trans (cong (λ u → pairing⁻¹-states x (occupation M) * u)
             (blockwise-off (λ e → Pascal.pairing) (occupation M) y
               (λ e → ny (trans (sym e) (degree-occupation M (proj₁ lab)))))) (ℤP.*-zeroʳ (pairing⁻¹-states x (occupation M)))

    -- In the common degree d the block is the Pascal left inverse.
    block-diag : ∀ x y d (ex : degree x ≡ d) (ey : degree y ≡ d) → Bounded H x → Bounded H y →
      block x y d ≡ δ (occupied x ex) (occupied y ey)
    block-diag x y d ex ey bx by = trans (D.Σ≤-cong step)
      (Pascal.left-inverse {n} {d} H (occupied x ex) (occupied y ey) (bounded-label H x ex bx) (bounded-label H y ey by))
      where
      module D = Downset {n} {d} Pascal.energy H
      step : ∀ M → Pascal.Label H M →
        prod x y (occupation M) ≡ Pascal.pairing⁻¹ H (occupied x ex) M * Pascal.pairing M (occupied y ey)
      step M lab = cong₂ _*_
        (trans (blockwise-at (λ e → Pascal.pairing⁻¹ H) x (occupation M) d ex ez) (cong (Pascal.pairing⁻¹ H (occupied x ex)) oc))
        (trans (blockwise-at (λ e → Pascal.pairing) (occupation M) y d ez ey) (cong (λ K → Pascal.pairing K (occupied y ey)) oc))
        where
        ez = degree-occupation M (proj₁ lab)
        oc = occupied-occupation M (proj₁ lab) ez

  -- The assembled inverse is a left inverse on the nonempty states of energy ≤ H.
  left-inverse-states : ∀ (x y : State n) → Bounded H x → Bounded H y → 0 < degree y →
    stateSum (λ z → pairing⁻¹-states x z * pairing-states z y) ≡ blockwise (λ d → δ {n} {d}) x y
  left-inverse-states x y bx by pos = go (degree x ℕP.≟ degree y)
    where
    go : Dec (degree x ≡ degree y) →
      stateSum (λ z → pairing⁻¹-states x z * pairing-states z y) ≡ blockwise (λ d → δ {n} {d}) x y
    go (yes e) = degreeSum-single n (degree y) (block x y) _ pos (∣p∣≤n y)
      (λ d d≢ → block-zero x y d (inj₂ (λ ey → d≢ (sym ey))))
      (trans (block-diag x y (degree y) e refl bx by) (sym (blockwise-at (λ d → δ) x y (degree y) e refl)))
    go (no ne) = trans
      (degreeSum-zero n (block x y) (λ d _ → block-zero x y d (split ne d (degree x ℕP.≟ d))))
      (sym (blockwise-off (λ d → δ) x y ne))
      where
      split : degree x ≢ degree y → ∀ d → Dec (degree x ≡ d) → degree x ≢ d ⊎ degree y ≢ d
      split ne d (yes ex) = inj₂ (λ ey → ne (trans ex (sym ey)))
      split ne d (no nx)  = inj₁ nx

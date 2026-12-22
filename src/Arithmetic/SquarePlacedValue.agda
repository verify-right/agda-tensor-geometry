{-# OPTIONS --safe --without-K #-}
-- price (square C) = W q at the four vertex sites, for a price that is placed at every leg count.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"), proof,
-- pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 , from the laws of a preflat,
-- Definition 3.2 (zero, mono, mul, push, wire law d(p,q) = |p − q|),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 .
--
-- `Arithmetic.SquareValuePlaced` takes one unplaced price per leg count.  That interface cannot be
-- met by a price obeying the wire law (`Arithmetic.SquarePriceTransport`): the tensor
-- EPR_r on legs 0, 1 of shape (r, r, 1, 1, 1) is a spoke O–a of length 1 in the centre-first star
-- (`bound4`) and a diagonal a–a′ of length 2 in the centre-last pair (`diagonal-law`, `wire-bound`).
-- Here the price takes the placement, and every statement names it:
--
--   y4      the sites (a, a′, b, b′) of the four vertex legs;
--   last5   (a, a′, b, b′, O)  centre last: the source, the pairs and their wires;
--   first5  (O, a, a′, b, b′)  centre first: the radial star and its wires.
--
-- Placements.  A placement family `fam y : ∀ n → Fin n → Site` puts y at five legs, y4 at four legs
-- and the site o elsewhere.  The family price `PL pl T = F (pl (length ds)) T` is an unplaced price
-- for `Arithmetic.SquareAlphabetLift`; restriction, powers and the copy law keep the leg count, so
-- the laws of that interface are the placed laws `Laws`, asked at every family.
--
-- Derived here, from `Arithmetic.SquareAlphabetLift` (lower bound, at last5) and
-- `Arithmetic.SquareRadialPrice.radial-price-at` (upper bound, at first5):
--   upper-bound   F y4 (square C) ≤ W q,
--   lower-bound   W q ≤ F y4 (square C),
--   value         F y4 (square C) ≈ W q.
-- Interface fields and the preflat law each reads:
--   laws          (mono) at one placement, (mul) on powers, mean-width law Thm 3.4 (`shared`);
--   merge-*       (mul) at five legs, one placement, nonzero factors (false for a zero factor);
--   end4, front4  (push) at the end and at the front, with y4 = last5 ∘ skip = first5 ∘ suc;
--   bound4        the four spokes of the star at first5 (wire law, Thm 7.6 (T3));
--   wire-bound    the four unit wires of the source at last5 (wire law);
--   diagonal-law  W(q²) ≤ F pairₐ + F pairᵦ at last5 (wire law, T3);
--   W, split, wgroup, mono, cancel   the wire values, W m = F (X_m), Thm 7.6;
--   as, sep, len, split-zero         properties of the ring R.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquarePlacedValue {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (R : CommutativeRing r ℓ)
  (one≉zero : let open CommutativeRing R using (1#; 0#) renaming (_≈_ to _≈ᴿ_)
              in ¬ (1# ≈ᴿ 0#))
  (antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; length; _∷_; [])
open import Data.Nat.Base using (ℕ; suc; _*_; _∸_; _^_; s≤s; z≤n) renaming (_≤_ to _≤ⁿ_)
open import Level using (_⊔_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Tensor; _≈ᵗ_; Index)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (power; kron)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using (Restricts)
open import Tensor.Zero (CommutativeRing.commutativeSemiring R) using (IsZero)
open import Arithmetic.StarRestriction (CommutativeRing.commutativeSemiring R) using (star; extend; prepare)
open import Arithmetic.CopyRestriction (CommutativeRing.commutativeSemiring R) using (⟨_⟩⊗_)
open import Arithmetic.SquareAlphabet (CommutativeRing.commutativeSemiring R) using (square)
open import Arithmetic.SquareStar (CommutativeRing.semiring R) using (I-diag)
open import Arithmetic.SquareDiagonalPairs (CommutativeRing.commutativeSemiring R)
  using (pairₐ; pairᵦ)
open import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero
  using (shape5; zip5)
import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero as Radial
import Arithmetic.SquareRadialStar (CommutativeRing.commutativeSemiring R) as RadialStar
import Arithmetic.SquareSourcePrice (CommutativeRing.commutativeSemiring R) one≉zero as Source
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring R)
  using (splice; module Placed)
open import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring R) using (Site)
open import Arithmetic.SquareSitePlacement (CommutativeRing.commutativeSemiring R) using (module Placement)
import Arithmetic.SquareValue M _≤_ ≤-reflexive ≤-trans ∙-mono as V
import Arithmetic.SquareAlphabetLift M _≤_ ≤-reflexive ≤-trans ∙-mono R one≉zero as Lift

private
  module K = CommutativeRing R

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (F : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → Carrier)
  (y4 : Fin 4 → Site) (oc : Site)
  where

  open Placement y4 oc using (last5; first5; fam)

  -- The unplaced price of a placement family.
  PL : (∀ n → Fin n → Site) → ∀ {ds} → Tensor ds → Carrier
  PL pl {ds} T = F (pl (length ds)) T

  -- The price laws of `Arithmetic.SquareAlphabetLift.Prices`, for one family.
  record Laws (price : ∀ {ds} → Tensor ds → Carrier) : Set (c ⊔ e ⊔ o ⊔ r ⊔ ℓ) where
    field
      kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
        Restricts S T → ¬ IsZero T → price T ≤ price S
      lower : ∀ {ds} (T : Tensor ds) k → ¬ IsZero (power T (suc k)) →
        (suc k × price T) ≤ price (power T (suc k))
      upper : ∀ {ds} (T : Tensor ds) k →
        price (power T (suc k)) ≤ (suc k × price T)
      shared : ∀ {e es} (T : Tensor (e ∷ es)) n →
        price (⟨ (suc n) ^ length es ⟩⊗ T) ≤ (price T ∙ charge (B (length es) n))
      respect : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → price S ≤ price T

  module At
    -- Placed laws, at every family of placements.
    (laws : ∀ pl → Laws (PL pl))
    -- (mul) at five legs, one placement, factors with a nonzero entry.
    (merge-lower : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y → (F y S ∙ F y T) ≤ F y (kron zip5 S T))
    (merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y → F y (kron zip5 S T) ≤ (F y S ∙ F y T))
    -- (push): adjoining a leg of dimension 1 at the end (centre last) ...
    (end4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) i → ¬ (T i K.≈ K.0#) →
      F last5 (splice (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T) ≤ F y4 T)
    -- ... and in front (centre first).
    (front4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) i → ¬ (T i K.≈ K.0#) →
      F y4 T ≤ F first5 (extend T))
    (W : ℕ → Carrier)
    (split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (W m ∙ W n) ≤ W (m * n))
    (diagonal-law : ∀ q → Fin q →
      W (q * q) ≤ (F last5 (pairₐ q) ∙ F last5 (pairᵦ q)))
    (as : ℕ → List K.Carrier) (sep : ∀ n → Sep (as n))
    (len : ∀ n → length (as n) ≡ 4 * suc n ∸ 3)
    (split-zero : ∀ x y → x K.* y K.≈ K.0# → (x K.≈ K.0#) ⊎ (y K.≈ K.0#))
    where

    private
      ≤-refl : ∀ {x} → x ≤ x
      ≤-refl = ≤-reflexive refl

      module L = Laws (laws (fam last5))
      module U = Laws (laws (fam first5))

      module PL5 = Lift.Prices arch charge group floor (PL (fam last5))
        L.kept L.lower L.upper L.shared L.respect

      module LA = PL5.At (λ S T is js nzS nzT y → merge-lower S T is js nzS nzT last5)
        (λ S T is js nzS nzT y → merge-upper S T is js nzS nzT last5)
        (record { at-end-4 = λ T i nz y → end4 T i nz })
        W split diagonal-law as sep len split-zero

      -- Unplaced five-leg laws at an arbitrary placement.
      kept5 : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
        {S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)} {T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)} →
        Restricts S T → ¬ IsZero T → ∀ y → F y T ≤ F y S
      kept5 rs nz y = Laws.kept (laws (fam y)) rs nz

    -- The four unit wires of the source at (a, a′, b, b′, O).
    module Wires
      (wire-bound : ∀ n →
        (F last5 (Source.At.wire₁ (suc n) (length (as n))) ∙
         (F last5 (Source.At.wire₂ (suc n) (length (as n))) ∙
          (F last5 (Source.At.wire₃ (suc n) (length (as n))) ∙
           F last5 (Source.At.wire₄ (suc n) (length (as n)))))) ≤ W (length (as n)))
      (bound4 : ∀ q → 1 ≤ⁿ q →
        (F first5 (Radial.At.wire₁ q) ∙ (F first5 (Radial.At.wire₂ q) ∙
         (F first5 (Radial.At.wire₃ q) ∙ F first5 (Radial.At.wire₄ q)))) ≤ W q)
      (wgroup : Grouping (λ k → W (suc k)))
      (mono : ∀ {i j} → i ≤ⁿ j → W (suc i) ≤ W (suc j))
      (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b)
      where

      private
        module LF = LA.Compare wire-bound
        module LL = LF.Lifted wgroup mono cancel
        module Val = V.Value (λ k → W (suc k)) wgroup mono arch cancel
          (CommutativeRing.commutativeSemiring R)

        inhabited : ∀ {q} → 1 ≤ⁿ q → Fin q
        inhabited (s≤s _) = zero

      -- A nonzero entry of square C.
      entry-nonzero : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) →
        ¬ (square C (zero , zero , zero , zero , tt) K.≈ K.0#)
      entry-nonzero n C D inv e = one≉zero
        (K.trans (K.sym (inv zero zero)) (K.trans (K.*-cong cz K.refl) (K.zeroˡ _)))
        where
        cz : C zero zero K.≈ K.0#
        cz = K.trans (K.sym (K.trans (K.*-cong (I-diag {suc n} zero)
          (K.trans (K.*-cong (I-diag {suc n} zero) K.refl) (K.*-identityˡ _)))
          (K.*-identityˡ _))) e

      -- F y4 (square C) ≤ W q.
      upper-bound : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) → F y4 (square C) ≤ W (suc n)
      upper-bound n C D inv = ≤-trans
        (front4 (square C) i nz)
        (≤-trans
          (U.kept (prepare (square C)) (λ z → nz (z (zero , i))))
          (Radial.At.Prices.radial-budget-at (suc n) M _≤_ ≤-refl ≤-trans ∙-mono F
            kept5 merge-upper first5 (inhabited (s≤s z≤n)) (bound4 (suc n) (s≤s z≤n))))
        where
        i = zero , zero , zero , zero , tt
        nz = entry-nonzero n C D inv

      -- W q ≤ F y4 (square C).
      lower-bound : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) → W (suc n) ≤ F y4 (square C)
      lower-bound = LL.lifted

      -- The value of the square tensor at the four vertex sites.
      value : ∀ n (C D : Matrix (suc n) (suc n)) →
        (∀ i j → C i j K.* D i j K.≈ K.1#) → F y4 (square C) ≈ W (suc n)
      value n C D inv = antisym (upper-bound n C D inv) (lower-bound n C D inv)

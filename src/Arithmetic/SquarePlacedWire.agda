{-# OPTIONS --safe --without-K #-}
-- price (square C) = 4 · unit q: the wire values of `Arithmetic.SquarePlacedValue` from the wire law.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (wire law F(EPR_r; y) = d(y_i, y_j) log r),
-- Theorem 3.12, Theorem 7.6 (T3) and Theorem 7.8, https://hexagonmath.org/pdf/2612.04265v1#page=34 .
--
-- Let `unit r` be the price of one EPR pair of alphabet r at distance 1 (log r in Eto).  The wire value
-- is W q = 4 · unit q.  Four wire-law inequalities, each in the direction used, replace the fields
-- `diagonal-law`, `wire-bound`, `bound4`:
--
--   spoke    F first5 (wire_i) ≤ unit L   star spokes O–v have length 1;
--   leg      F last5 (source wire_i) ≤ unit L   source wires v–O have length 1;
--   pair     2 · unit (q·q) ≤ F last5 (pair_a), F last5 (pair_b)   diagonals a–a′, b–b′ have length 2.
--
-- The laws of `unit` give `split` (W m + W n ≤ W (mn), from (mul) and the reshape Fin m × Fin n ≅ Fin mn,
-- Thm 7.6), `wgroup` and `mono`.  What remains of the interface of `SquarePlacedValue` is the placed
-- price laws, (push), (mul) at five legs, the alphabet of R, the unit laws and the wire-law inequalities.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquarePlacedWire {c e o} (M : CommutativeMonoid c e)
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

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; length; _∷_; [])
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _∸_) renaming (_≤_ to _≤ⁿ_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_; ×-distrib-+; ×-homo-+; ×-homo-1)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Tensor)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (kron)
open import Arithmetic.StarRestriction (CommutativeRing.commutativeSemiring R) using (extend)
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring R) using (splice)
open import Arithmetic.SquareDiagonalPairs (CommutativeRing.commutativeSemiring R)
  using (pairₐ; pairᵦ)
open import Arithmetic.SquareAlphabet (CommutativeRing.commutativeSemiring R) using (square)
import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero as Radial
import Arithmetic.SquareSourcePrice (CommutativeRing.commutativeSemiring R) one≉zero as Source
open import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring R) using (Site)
open import Arithmetic.SquareSitePlacement (CommutativeRing.commutativeSemiring R)
  using (module Placement)
import Arithmetic.SquarePlacedValue M _≤_ ≤-reflexive ≤-trans ∙-mono R one≉zero antisym as PV

private
  module K = CommutativeRing R
  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = ≤-reflexive refl

-- Multiples are monotone.
×-mono : ∀ n {x y} → x ≤ y → (n × x) ≤ (n × y)
×-mono zero p = ≤-refl
×-mono (suc n) p = ∙-mono p (×-mono n p)

-- Four equal summands are four times one.
four : ∀ u → (u ∙ (u ∙ (u ∙ u))) ≈ (4 × u)
four u = sym (trans (∙-cong refl (∙-cong refl (∙-cong refl (identityʳ u)))) refl)

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (F : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → Carrier)
  (y4 : Fin 4 → Site) (oc : Site)
  (unit : ℕ → Carrier)
  -- unit is log: (mul) and the reshape Fin m × Fin n ≅ Fin mn, monotone and subadditive.
  (unit-split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (unit m ∙ unit n) ≤ unit (m * n))
  (unit-group : Grouping (λ k → unit (suc k)))
  (unit-mono : ∀ {i j} → i ≤ⁿ j → unit (suc i) ≤ unit (suc j))
  where

  open Placement y4 oc using (last5; first5)
  module PP = PV.Prices arch charge group floor F y4 oc

  W : ℕ → Carrier
  W q = 4 × unit q

  split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (W m ∙ W n) ≤ W (m * n)
  split m n pm pn = ≤-trans
    (≤-reflexive (sym (×-distrib-+ (unit m) (unit n) 4)))
    (×-mono 4 (unit-split m n pm pn))

  wgroup : Grouping (λ k → W (suc k))
  wgroup a b p = ≤-trans (×-mono 4 (unit-group a b p))
    (≤-reflexive (×-distrib-+ (unit (suc a)) (unit (suc b)) 4))

  mono : ∀ {i j} → i ≤ⁿ j → W (suc i) ≤ W (suc j)
  mono p = ×-mono 4 (unit-mono p)

  module At
    (laws : ∀ pl → PP.Laws (PP.PL pl))
    (merge-lower : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (Radial.shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (Radial.shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y →
      (F y S ∙ F y T) ≤ F y (kron Radial.zip5 S T))
    (merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (Radial.shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (Radial.shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y →
      F y (kron Radial.zip5 S T) ≤ (F y S ∙ F y T))
    (end4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) i → ¬ (T i K.≈ K.0#) →
      F last5 (splice (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T) ≤ F y4 T)
    (front4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) i → ¬ (T i K.≈ K.0#) →
      F y4 T ≤ F first5 (extend T))
    (as : ℕ → List K.Carrier) (sep : ∀ n → Sep (as n))
    (len : ∀ n → length (as n) ≡ 4 * suc n ∸ 3)
    (split-zero : ∀ x y → x K.* y K.≈ K.0# → (x K.≈ K.0#) ⊎ (y K.≈ K.0#))
    -- The wire law, in the direction used.
    (spoke₁ : ∀ q → F first5 (Radial.At.wire₁ q) ≤ unit q)
    (spoke₂ : ∀ q → F first5 (Radial.At.wire₂ q) ≤ unit q)
    (spoke₃ : ∀ q → F first5 (Radial.At.wire₃ q) ≤ unit q)
    (spoke₄ : ∀ q → F first5 (Radial.At.wire₄ q) ≤ unit q)
    (leg₁ : ∀ q L → F last5 (Source.At.wire₁ q L) ≤ unit L)
    (leg₂ : ∀ q L → F last5 (Source.At.wire₂ q L) ≤ unit L)
    (leg₃ : ∀ q L → F last5 (Source.At.wire₃ q L) ≤ unit L)
    (leg₄ : ∀ q L → F last5 (Source.At.wire₄ q L) ≤ unit L)
    (pair-a : ∀ q → (2 × unit (q * q)) ≤ F last5 (pairₐ q))
    (pair-b : ∀ q → (2 × unit (q * q)) ≤ F last5 (pairᵦ q))
    (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b)
    where

    diagonal-law : ∀ q → Fin q → W (q * q) ≤ (F last5 (pairₐ q) ∙ F last5 (pairᵦ q))
    diagonal-law q _ = ≤-trans
      (≤-reflexive (×-homo-+ (unit (q * q)) 2 2))
      (∙-mono (pair-a q) (pair-b q))

    four-wires : ∀ {a b c d} u → a ≤ u → b ≤ u → c ≤ u → d ≤ u → (a ∙ (b ∙ (c ∙ d))) ≤ (4 × u)
    four-wires u pa pb pc pd = ≤-trans
      (∙-mono pa (∙-mono pb (∙-mono pc pd)))
      (≤-reflexive (four u))

    module Value = PP.At laws merge-lower merge-upper end4 front4 W split diagonal-law as sep len split-zero

    -- price (square C) = 4 · unit q at the four vertex sites.
    value : ∀ n (C D : Matrix (suc n) (suc n)) →
      (∀ i j → C i j K.* D i j K.≈ K.1#) → F y4 (square C) ≈ (4 × unit (suc n))
    value = Value.Wires.value
      (λ n → four-wires (unit (length (as n)))
        (leg₁ (suc n) (length (as n))) (leg₂ (suc n) (length (as n)))
        (leg₃ (suc n) (length (as n))) (leg₄ (suc n) (length (as n))))
      (λ q _ → four-wires (unit q) (spoke₁ q) (spoke₂ q) (spoke₃ q) (spoke₄ q))
      wgroup mono cancel

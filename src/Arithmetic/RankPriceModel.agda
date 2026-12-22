{-# OPTIONS --safe --without-K #-}
-- A model of the placed price interface by flattening ranks over ℚ.
--
--   price y T = ι r_a ∙ ι r_a′ ∙ ι r_b ∙ ι r_b′,   r_s = rank of the flattening of T along the legs placed at s,
--
-- valued in the positive naturals (`Arithmetic.ProductCarrier`).  Instantiating
-- `Arithmetic.SquarePlacedWire.Prices.At` with this price gives, for every n and every n+1 × n+1 rational
-- matrix C with entrywise inverse D,
--
--   price (a, a′, b, b′) (square C) = 4 × ι (n+1) = ι ((n+1)^4),                  (`price-square`)
--
-- the product of the four site ranks, each n+1.  Proved here for the model:
--   kept     rk monotone under the legwise action                       `Arithmetic.TensorFlatteningMono`
--   lower, upper  rk (T^{⊗k}) = rk T ^ k                                 `Arithmetic.RankPriceKron.power-price`
--   merge    rk (S ⊗ T) = rk S · rk T                                    `Arithmetic.TensorFlatteningKron.rank-kron`
--   shared   rk (⟨m⟩ ⊗ T) ≤ m · rk T per site, charge 4 (B s n)          `Arithmetic.RankPriceCopy.copy-price`
--   end4, front4  a singleton column leg leaves every rk unchanged       `Arithmetic.RankPricePush`
--   spokes, source wires, pairs  the wire law                            `Arithmetic.RankPriceWire`
-- Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (preflat), Theorem 7.8,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
module Arithmetic.RankPriceModel where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; _^_; _∸_) renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; m^n>0)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Fin.Base using (Fin; zero; suc; cast)
open import Data.Fin.Properties using (cast-is-id)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Arithmetic.ProductCarrier using (M; _∙_; ι; ι-mono; ∙-mono; ∙-comm; antisym; cancel; arch; charge; charge-group; unit-group)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.TensorFlattening using (QS; QR)
open import Arithmetic.RationalRankKronecker using (*-nonzero)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.SquareSitePlacement QS using (module Placement)
open import Arithmetic.RankPricePlacement
open import Arithmetic.RankPrice
open import Arithmetic.RankPriceKron
open import Arithmetic.RankPriceCopy
open import Arithmetic.RankPricePush using (yv; end4; front4)
import Arithmetic.RankPriceWire as Wires
open import Arithmetic.RationalNodes using (nodes; length-nodes; sep-nodes)
open import Arithmetic.SquareRadialPrice QS (λ ()) using (shape5; zip5)
open import Tensor.Finite QS using (Tensor)
open import Tensor.Index using (Index)
import Tensor.Legwise
open Tensor.Legwise.Ops QS using (power; kron)
open import Tensor.Restriction QS using (Restricts)
open import Tensor.Zero QS using (IsZero)
import Arithmetic.SquarePlacedWire M _≤_ ≤-reflexive ≤-trans ∙-mono QR (λ ()) antisym as Wire

open Placement yv O using (last5; first5)

unit-split : ∀ m n → 1 ≤ m → 1 ≤ n → (ι m ∙ ι n) ≤ ι (m ×ₙ n)
unit-split m n pm pn = ≤-reflexive (ι-mul m n pm pn)

unit-mono : ∀ {i j} → i ≤ j → ι (suc i) ≤ ι (suc j)
unit-mono p = p

module Value = Wire.Prices arch (charge 4) (charge-group 4) z≤n price yv O ι unit-split unit-group unit-mono

-- The placed laws at every family of placements.
laws : ∀ pl → Value.PP.Laws (Value.PP.PL pl)
laws pl = record
  { kept = λ {ds} {es} {S} {T} r _ → kept r (pl (length ds)) (pl (length es))
      (castPl (lenM (Restricts.maps r)) pl)
  ; lower = λ T k nz → ≤-reflexive (power-lower pl T k (entry-of (power T (suc k)) nz))
  ; upper = λ T k → power-upper pl T k
  ; shared = λ {e} {es} T n → ≤-trans
      (copy-price (suc n ^ length es) (e ∷ es) T (pl (length (e ∷ es)))
        (pl (length (map (_×ₙ_ (suc n ^ length es)) (e ∷ es))))
        (castPl (length-map _ (e ∷ es)) pl) (m^n>0 (suc n) (length es)))
      (≤-reflexive (trans (cong (_∙ price (pl (length (e ∷ es))) T) (four-charge (length es) n)) (∙-comm (charge 4 (B (length es) n)) (price (pl (length (e ∷ es))) T))))
  ; respect = λ e → ≤-reflexive (price-cong _ e)
  }
  where
  open import Data.List.Properties using (length-map)

-- (mul) at five legs, one placement, factors with a nonzero entry.
private
  same : ∀ {n} (y : Fin n → Site) (e : n ≡ n) → ∀ k → y k ≡ y (cast e k)
  same y e k = cong y (sym (cast-is-id e k))

merge-lower : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
  (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄))
  (is : Index (shape5 d₀ d₁ d₂ d₃ d₄)) (js : Index (shape5 e₀ e₁ e₂ e₃ e₄)) →
  ¬ (S is ≡ 0ℚ) → ¬ (T js ≡ 0ℚ) → ∀ y → (price y S ∙ price y T) ≤ price y (Tensor.Legwise.Ops.kron QS zip5 S T)
merge-lower {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄} S T is js nzS nzT y = ≤-reflexive (sym (kron-price (zip5 {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄}) S T y y y
  (same y (lenZ₂ (zip5 {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄}))) (same y (lenZ₃ (zip5 {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄}))) (is , nzS) (js , nzT)))

merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
  (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄))
  (is : Index (shape5 d₀ d₁ d₂ d₃ d₄)) (js : Index (shape5 e₀ e₁ e₂ e₃ e₄)) →
  ¬ (S is ≡ 0ℚ) → ¬ (T js ≡ 0ℚ) → ∀ y → price y (Tensor.Legwise.Ops.kron QS zip5 S T) ≤ (price y S ∙ price y T)
merge-upper {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄} S T is js nzS nzT y = ≤-reflexive (kron-price (zip5 {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄}) S T y y y
  (same y (lenZ₂ (zip5 {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄}))) (same y (lenZ₃ (zip5 {d₀} {d₁} {d₂} {d₃} {d₄} {e₀} {e₁} {e₂} {e₃} {e₄}))) (is , nzS) (js , nzT))

-- The alphabet of ℚ: 4(n+1) − 3 integer nodes with unit differences.
as : ℕ → List ℚ
as n = nodes 0 (4 ×ₙ suc n ∸ 3)

split-zero : ∀ x y → x * y ≡ 0ℚ → (x ≡ 0ℚ) ⊎ (y ≡ 0ℚ)
split-zero x y e with x Q.≟ 0ℚ | y Q.≟ 0ℚ
... | yes p | _ = inj₁ p
... | no _ | yes q = inj₂ q
... | no nx | no ny = ⊥-elim (*-nonzero nx ny e)

module Wired = Value.At laws merge-lower merge-upper (λ T _ _ → end4 T) (λ T _ _ → front4 T)
  as (λ n → sep-nodes 0 (4 ×ₙ suc n ∸ 3)) (λ n → length-nodes 0 (4 ×ₙ suc n ∸ 3)) split-zero
  Wires.spoke₁ Wires.spoke₂ Wires.spoke₃ Wires.spoke₄ Wires.leg₁ Wires.leg₂ Wires.leg₃ Wires.leg₄
  Wires.pair-a Wires.pair-b cancel

-- price (square C) = 4 × ι (n+1) at the four vertex sites.
price-square = Wired.value

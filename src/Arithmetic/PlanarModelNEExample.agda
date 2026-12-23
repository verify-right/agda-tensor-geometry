{-# OPTIONS --safe --without-K #-}
-- Arithmetic.PlanarModelNE on the unit square with its centre as a fifth site.
--
-- Sites 0..3 are the corners, site 4 is the centre (1/2, 1/2). With the ℓ¹ length
-- the width of the corners is half the taxicab perimeter, 2. The centre lies in the
-- hull of the corners, so `hull-w-planar-NE` gives w (corners ∪ {centre}) ≡ w corners;
-- both widths are also computed by `refl`.
-- The empty mask is the obstruction of the old model: `PlanarModel→⊥`.
module Arithmetic.PlanarModelNEExample where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.L1Length
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.PlanarModelNE
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; outside; _∪_; _∈_; ⁅_⁆; Nonempty)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; ∣_∣; _+_)
open import Data.Vec.Base using (_∷_; []; here; there)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (toWitness)
import Data.Rational.Properties as Q
open import Data.Rational.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open Calc QPlane using (Conv; gen; conv-mix)

private
  ½ : ℚ
  ½ = (+ 1) / 2

  ℓ : ℚ × ℚ → ℚ
  ℓ (x , y) = ∣ x ∣ + ∣ y ∣

pts : Fin 5 → Point
pts zero = 0ℚ , 0ℚ
pts (suc zero) = 1ℚ , 0ℚ
pts (suc (suc zero)) = 1ℚ , 1ℚ
pts (suc (suc (suc zero))) = 0ℚ , 1ℚ
pts (suc (suc (suc (suc zero)))) = ½ , ½

corners : Subset 5
corners = inside ∷ inside ∷ inside ∷ inside ∷ outside ∷ []

centre : Subset 5
centre = outside ∷ outside ∷ outside ∷ outside ∷ inside ∷ []

M : PlanarModelNE pts
M = hullModel pts

private
  W : Subset 5 → ℚ
  W = w M ℚ-group ℓ¹ ℚ-scaling ℚ-distrib ℓ¹-homogeneous ℓ (λ e → refl) ℓ¹-total

-- The width of the corners is 2 and adding the centre does not change it.
corners-width : W corners ≡ 1ℚ + 1ℚ
corners-width = refl

all-width : W (corners ∪ centre) ≡ 1ℚ + 1ℚ
all-width = refl

-- The centre is the midpoint of the corners (0,0) and (1,1).
private
  nn : 0ℚ ≤ ½
  nn = toWitness {a? = 0ℚ Q.≤? ½} tt

  mid : Conv (sites pts corners) (pts (suc (suc (suc (suc zero)))))
  mid = conv-mix {W = sites pts corners} {x = pts zero} {y = pts (suc (suc zero))} ½ ½ nn nn refl
    (gen (zero , here , refl))
    (gen (suc (suc zero) , there (there here) , refl))

  inside-corners : ∀ {z} → z ∈ centre → Conv (sites pts corners) (pts z)
  inside-corners {zero} ()
  inside-corners {suc zero} (there ())
  inside-corners {suc (suc zero)} (there (there ()))
  inside-corners {suc (suc (suc zero))} (there (there (there ())))
  inside-corners {suc (suc (suc (suc zero)))} _ = mid

-- Theorem hull-w-planar-NE, with the nonempty mask `corners`.
centre-width : W (corners ∪ centre) ≡ W corners
centre-width = hull-w-planar-NE M ℚ-group ℓ¹ ℚ-scaling ℚ-distrib ℓ¹-homogeneous ℓ (λ e → refl) ℓ¹-total
  corners centre (zero , here) inside-corners

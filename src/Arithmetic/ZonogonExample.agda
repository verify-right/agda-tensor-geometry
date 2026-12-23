{-# OPTIONS --safe --without-K #-}
-- Arithmetic.Zonogon on the unit square.  The (⇐) direction is unconditional;
-- the (⇒) direction takes a PlanarSeparation as parameter.
module Arithmetic.ZonogonExample where

open import Arithmetic.ConvexMinkowski using (module Mink)
open import Arithmetic.ProjectionChainExample using (square)
open import Arithmetic.ProjectionChain using (Polygon; edges; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon
open import Data.Product.Base using (Σ; _,_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ)

open Mink QPlane using (Zono)
open import Arithmetic.ConvexClipTransport using (QModule)
open QModule QPlane using (𝟎)

-- With separation available, the zonogon of the square's edges is K − K.
square-zonogon : PlanarSeparation → ∀ {z} → Zono (edges square) z →
  Σ _ λ x → Σ _ λ y → _
square-zonogon S zz = zonogon-set S square (0ℚ , 0ℚ) zz

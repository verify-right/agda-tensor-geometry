{-# OPTIONS --safe --without-K #-}
-- Example: the zonogon identity for a closed polygon, with no hypotheses.
module Arithmetic.PlanarSeparationInstanceExample where

open import Arithmetic.PlanarSeparationInstance
open import Arithmetic.Zonogon using (PlanarSeparation)

-- The interface record is inhabited.
instance-exists : PlanarSeparation
instance-exists = planarSeparation

-- Zonogon identity, applied to any polygon P with base point p.
zonogon : _
zonogon = zonogon-identity

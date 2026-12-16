{-# OPTIONS --safe --without-K #-}
-- The multilinear coefficient→evaluation matrix Z = [[1,0],[1,1]] is the Vandermonde matrix at the nodes {0, 1}
-- (`Arithmetic.VandermondeInverse`), and its inverse is the Möbius matrix M = [[1,0],[−1,1]]. So the multilinear transforms
-- of `Arithmetic.MultilinearAct` are the multiplicity-one, two-node case of `VandermondeInverse.grid-iso`; larger node sets
-- and (later) Hermite multiplicities generalise them through the same `Arithmetic.TensorInterpolation.act-iso`.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MultilinearVandermonde {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; 0#; 1#; _+_; _*_; -_; _≈_; refl; sym; trans; semiring)
  renaming (+-identityʳ to +ᴿ-identityʳ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Polynomial.UnitNodeVanishing R using (Sep; sep-nil; sep-cons)
open import Arithmetic.MultilinearAct R using (Z; M; ZM; MZ)
open import Arithmetic.VandermondeInverse R using (V; N; VN; NV)
open import Matrix.Base semiring using (_·_; _≋_; I; ·-assoc; ·-cong; ·-identityˡ; ·-identityʳ)

-- The nodes 0 and 1: 1 − 0 is a unit.
nodes₀₁ : List Carrier
nodes₀₁ = 0# ∷ 1# ∷ []

sep₀₁ : Sep nodes₀₁
sep₀₁ = sep-cons ((1# , trans (CommutativeRing.*-identityʳ R _) (trans (CommutativeRing.+-cong R refl (trans (sym (CommutativeRing.+-identityˡ R _)) (CommutativeRing.-‿inverseʳ R 0#))) (+ᴿ-identityʳ 1#))) ∷ []) (sep-cons [] sep-nil)

V≋Z : V nodes₀₁ sep₀₁ ≋ Z
V≋Z fz fz = refl
V≋Z fz (fs fz) = CommutativeRing.zeroˡ R _
V≋Z (fs fz) fz = refl
V≋Z (fs fz) (fs fz) = CommutativeRing.*-identityʳ R 1#

-- The interpolation inverse N is the Möbius matrix: N = (M·Z)·N = M·(Z·N) = M·(V·N) = M.
N≋M : N nodes₀₁ sep₀₁ ≋ M
N≋M i j = trans (sym (·-identityˡ Nm i j)) (trans (·-cong {A = I} {A′ = M · Z} {B = Nm} {B′ = Nm} (λ a b → sym (MZ a b)) (λ _ _ → refl) i j)
  (trans (·-assoc M Z Nm i j) (trans (·-cong {A = M} {A′ = M} {B = Z · Nm} {B′ = I} (λ _ _ → refl) ZN i j) (·-identityʳ M i j))))
  where
  Nm = N nodes₀₁ sep₀₁
  ZN : Z · Nm ≋ I
  ZN a b = trans (·-cong {A = Z} {A′ = V nodes₀₁ sep₀₁} {B = Nm} {B′ = Nm} (λ x y → sym (V≋Z x y)) (λ _ _ → refl) a b) (VN nodes₀₁ sep₀₁ a b)

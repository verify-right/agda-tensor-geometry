{-# OPTIONS --safe --without-K #-}
-- The coordinate hyperplanes Hᵢ = {v : vᵢ = 0} of Rᵈ, d ≥ 2, over any commutative ring, are acyclic in all degrees.
--
-- Rᵈ is the pointwise group Fin d → R (`Algebra.Construct.Pointwise`). Pᵢ zeroes coordinate i: it is additive,
-- lands in Hᵢ, fixes Hᵢ and preserves every Hⱼ, so `Algebra.ProjectiveDist` gives the distributivity witness.
-- Spanning (d ≥ 2): v = P₀ v + v₀e₀ with P₀ v ∈ H₀ and v₀e₀ ∈ H₁. `coordinate-acyclic` then follows from
-- `Algebra.FullAcyclic.full-acyclic`. This is the acyclic deletion part in the height tower
-- (normals e₁,…,e_d,(1,…,1)), combined with `Algebra.ConeTransfer`.
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Data.Nat.Base using (ℕ; zero; suc)
module Algebra.CoordinateHyperplanes {c ℓ} (R : CommutativeRing c ℓ) (k : ℕ) where

open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Relation.Nullary using (yes; no; ¬_)
import Relation.Binary.PropositionalEquality as P
import Algebra.Construct.Pointwise as PW
open import Level using (_⊔_)

private
  module K = CommutativeRing R
  d = suc (suc k)

Kd : AbelianGroup (c ⊔ Level.zero) (ℓ ⊔ Level.zero)
Kd = PW.abelianGroup (Fin d) K.+-abelianGroup

open AbelianGroup Kd using () renaming (Carrier to V)
open import Algebra.DeletionComplex Kd using (Subgroup; Σ)
open import Algebra.ProjectiveDist Kd using (Proj; proj-dist)
open import Algebra.FullAcyclic Kd using (Spanning; full-acyclic)
open import Algebra.ConeTransfer Kd using (Acyclic)

whole : Subgroup ℓ
whole = record { member = λ _ → ⊤ {ℓ} ; ε-closed = tt ; ∙-closed = λ _ _ → tt
               ; ⁻¹-closed = λ _ → tt ; resp = λ _ _ → tt }

H : Fin d → Subgroup ℓ
H i = record
  { member = λ v → v i K.≈ K.0#
  ; ε-closed = K.refl
  ; ∙-closed = λ a b → K.trans (K.+-cong a b) (K.+-identityʳ K.0#)
  ; ⁻¹-closed = λ a → K.trans (K.-‿cong a) (K.trans (K.sym (K.+-identityˡ (K.- K.0#))) (K.-‿inverseʳ K.0#))
  ; resp = λ e a → K.trans (K.sym (e i)) a }

-- Zero the i-th coordinate.
zeroAt : Fin d → V → V
zeroAt i v j with j ≟ i
... | yes _ = K.0#
... | no _ = v j

-- v₀ e₀
head : V → V
head v j with j ≟ fz
... | yes _ = v fz
... | no _ = K.0#

private
  module G = AbelianGroup Kd
  open import Data.Empty using (⊥-elim)

  zeroAt-in : ∀ i v → zeroAt i v i K.≈ K.0#
  zeroAt-in i v with i ≟ i
  ... | yes _ = K.refl
  ... | no ne = ⊥-elim (ne P.refl)

  zeroAt-fix : ∀ i v → v i K.≈ K.0# → ∀ j → zeroAt i v j K.≈ v j
  zeroAt-fix i v z j with j ≟ i
  ... | yes P.refl = K.sym z
  ... | no _ = K.refl

  zeroAt-pres : ∀ i j v → v j K.≈ K.0# → zeroAt i v j K.≈ K.0#
  zeroAt-pres i j v z with j ≟ i
  ... | yes _ = K.refl
  ... | no _ = z

  zeroAt-cong : ∀ i {v w} → (∀ j → v j K.≈ w j) → ∀ j → zeroAt i v j K.≈ zeroAt i w j
  zeroAt-cong i e j with j ≟ i
  ... | yes _ = K.refl
  ... | no _ = e j

  zeroAt-ε : ∀ i j → zeroAt i (λ _ → K.0#) j K.≈ K.0#
  zeroAt-ε i j with j ≟ i
  ... | yes _ = K.refl
  ... | no _ = K.refl

  zeroAt-∙ : ∀ i v w j → zeroAt i (λ t → v t K.+ w t) j K.≈ (zeroAt i v j K.+ zeroAt i w j)
  zeroAt-∙ i v w j with j ≟ i
  ... | yes _ = K.sym (K.+-identityʳ K.0#)
  ... | no _ = K.refl

  head-in : ∀ v → head v (fs fz) K.≈ K.0#
  head-in v with fs {suc k} fz ≟ fz
  ... | yes ()
  ... | no _ = K.refl

  Σ-zero : ∀ {m} → Σ {m} (λ _ → G.ε) G.≈ G.ε
  Σ-zero {zero} = G.refl
  Σ-zero {suc m} = G.trans (G.∙-congˡ (Σ-zero {m})) (G.identityˡ G.ε)

  split : ∀ v j → v j K.≈ (zeroAt fz v j K.+ head v j)
  split v j with j ≟ fz
  ... | yes P.refl = K.sym (K.+-identityˡ (v fz))
  ... | no _ = K.sym (K.+-identityʳ (v j))

proj : Proj whole H
proj = record
  { P = zeroAt
  ; P-cong = λ i e → zeroAt-cong i e
  ; P-ε = λ i j → zeroAt-ε i j
  ; P-∙ = λ i v w j → zeroAt-∙ i v w j
  ; into = zeroAt-in
  ; fix = λ i {v} z j → zeroAt-fix i v z j
  ; pres-X = λ i _ → tt
  ; pres-A = λ i j {v} z → zeroAt-pres i j v z }

spanning : Spanning whole H
spanning v _ = a , (λ i → tt , a-in i) , eq
  where
  a : Fin d → V
  a fz = zeroAt fz v
  a (fs fz) = head v
  a (fs (fs i)) = λ _ → K.0#
  a-in : ∀ i → a i i K.≈ K.0#
  a-in fz = zeroAt-in fz v
  a-in (fs fz) = head-in v
  a-in (fs (fs i)) = K.refl
  eq : v G.≈ Σ a
  eq j = K.trans (split v j) (K.+-cong K.refl (K.trans (K.sym (K.+-identityʳ (head v j))) (K.+-cong K.refl (K.sym (Σ-zero {k} j)))))

coordinate-acyclic : Acyclic whole H
coordinate-acyclic = full-acyclic whole H (proj-dist whole H proj) spanning

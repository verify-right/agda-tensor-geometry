{-# OPTIONS --safe --without-K #-}
-- Tensor restriction is compatible with partywise products and powers.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.RestrictionPower {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_*_ to _×ₙ_)
open import Data.List.Base using ([]; _∷_; map)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
import Relation.Binary.PropositionalEquality
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; end; leg; power-step; unpair; module Ops)
open Ops R using (kron; power)
open import Tensor.Restriction R using (Restricts)
open import Tensor.RestrictionCategory R using (restricts-map)
open import Matrix.Kronecker R using (sum-combine; sum-product)

private variable ds es fs xs ys zs : Shape

product-maps : Zip _×ₙ_ ds es fs → Zip _×ₙ_ xs ys zs →
  Maps xs ds → Maps ys es → Maps zs fs
product-maps end end [] [] = []
product-maps (leg {d} {e} z) (leg {x} {y} w) (A ∷ As) (B ∷ Bs) =
  (λ a b → A (proj₁ (remQuot {x} y a)) (proj₁ (remQuot {d} e b)) *
           B (proj₂ (remQuot {x} y a)) (proj₂ (remQuot {d} e b))) ∷ product-maps z w As Bs

act-product : (z : Zip _×ₙ_ ds es fs) (w : Zip _×ₙ_ xs ys zs)
  (As : Maps xs ds) (Bs : Maps ys es) (T : Tensor ds) (U : Tensor es) →
  act (product-maps z w As Bs) (kron z T U) ≈ᵗ kron w (act As T) (act Bs U)
act-product end end [] [] T U tt = refl
act-product (leg {d} {e} z) (leg {x} {y} w) (A ∷ As) (B ∷ Bs) T U (a , is) =
  trans (sum-combine d {e} term)
    (trans (sum-cong-≋ {d} (λ i → sum-cong-≋ {e} (step i))) (sym (sum-product f g)))
  where
  x₁ = proj₁ (remQuot {x} y a)
  x₂ = proj₂ (remQuot {x} y a)
  f : Fin d → Carrier
  f i = A x₁ i * act As (tail-at T i) (proj₁ (unpair w is))
  g : Fin e → Carrier
  g j = B x₂ j * act Bs (tail-at U j) (proj₂ (unpair w is))
  term : Fin (d ×ₙ e) → Carrier
  term b = let i , j = remQuot {d} e b in (A x₁ i * B x₂ j) *
    act (product-maps z w As Bs) (kron z (tail-at T i) (tail-at U j)) is
  step : ∀ i j → term (combine i j) ≈ f i * g j
  step i j = trans (reflexive (Relation.Binary.PropositionalEquality.cong
    (λ p → (A x₁ (proj₁ p) * B x₂ (proj₂ p)) * act (product-maps z w As Bs)
      (kron z (tail-at T (proj₁ p)) (tail-at U (proj₂ p))) is) (remQuot-combine i j)))
    (trans (*-cong refl (act-product z w As Bs (tail-at T i) (tail-at U j) is))
      (medial _ _ _ _))

private
  units : Maps es ds → Maps (map (_^ 0) es) (map (_^ 0) ds)
  units [] = []
  units (_ ∷ As) = (λ _ _ → 1#) ∷ units As

  units-law : (As : Maps es ds) → act (units As) (λ _ → 1#) ≈ᵗ (λ _ → 1#)
  units-law [] tt = refl
  units-law (_ ∷ As) (_ , is) =
    trans (+-identityʳ _) (trans (*-identityˡ _) (units-law As is))

power-maps : Maps es ds → (k : ℕ) → Maps (map (_^ k) es) (map (_^ k) ds)
power-maps As zero = units As
power-maps {es} {ds} As (suc k) =
  product-maps (power-step ds k) (power-step es k) As (power-maps As k)

act-power : (As : Maps es ds) (T : Tensor ds) (k : ℕ) →
  act (power-maps As k) (power T k) ≈ᵗ power (act As T) k
act-power As T zero = units-law As
act-power {es} {ds} As T (suc k) i = trans
  (act-product (power-step ds k) (power-step es k) As (power-maps As k) T (power T k) i)
  (*-cong refl (act-power As T k (proj₂ (unpair (power-step es k) i))))

power-cong : {T U : Tensor ds} → T ≈ᵗ U → ∀ k → power T k ≈ᵗ power U k
power-cong e zero i = refl
power-cong {ds} e (suc k) i = *-cong (e (proj₁ p)) (power-cong e k (proj₂ p))
  where p = unpair (power-step ds k) i

restricts-power : {T : Tensor ds} {U : Tensor es} → Restricts T U →
  ∀ k → Restricts (power T k) (power U k)
restricts-power r k = restricts-map (λ As → power-maps As k) (λ T → power T k) (λ T → power T k)
  (λ e → power-cong e k) (λ As T → act-power As T k) r

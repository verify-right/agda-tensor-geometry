{-# OPTIONS --safe --without-K #-}
-- The local action is multiplicative for the legwise Kronecker product:
--   act (A ⊠ B) (kron X Y) ≈ kron (act A X) (act B Y),
-- where (A ⊠ B)((j,j′),(i,i′)) = A j i · B j′ i′ on each leg. Hence restrictions of
-- legwise Kronecker products multiply (`restricts-kron`).
-- This is `Restricts.kron_congr` of asymptotic-tensor-rank-semicontinuity for the
-- product-shape Kronecker product `Tensor.Legwise.Ops.kron`; `Tensor.Product.restricts-⊗`
-- is the same statement for the concatenated shape.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.KroneckerMaps {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair)
open Tensor.Legwise.Ops R using (kron)
open import Matrix.Kronecker R using (sum-combine; sum-product)

-- Legwise Kronecker product of matrix families.
kronMaps : ∀ {es es′ fs ds ds′ gs} → Zip N._*_ es es′ fs → Zip N._*_ ds ds′ gs →
  Maps es ds → Maps es′ ds′ → Maps fs gs
kronMaps end end [] [] = []
kronMaps (leg {d = e} {e = e′} ze) (leg {d = d} {e = d′} zd) (A ∷ As) (B ∷ Bs) =
  (λ j i → A (proj₁ (remQuot {e} e′ j)) (proj₁ (remQuot {d} d′ i))
         * B (proj₂ (remQuot {e} e′ j)) (proj₂ (remQuot {d} d′ i))) ∷ kronMaps ze zd As Bs

act-kron : ∀ {es es′ fs ds ds′ gs} (ze : Zip N._*_ es es′ fs) (zd : Zip N._*_ ds ds′ gs)
  (As : Maps es ds) (Bs : Maps es′ ds′) (X : Tensor ds) (Y : Tensor ds′) →
  act (kronMaps ze zd As Bs) (kron zd X Y) ≈ᵗ kron ze (act As X) (act Bs Y)
act-kron end end [] [] X Y tt = refl
act-kron (leg {d = e} {e = e′} ze) (leg {d = d} {e = d′} zd) (A ∷ As) (B ∷ Bs) X Y (j , js) = begin
  sum {d N.* d′} (λ i → K i * act (kronMaps ze zd As Bs) (tail-at (kron (leg zd) X Y) i) js)
    ≈⟨ sum-combine d {d′} _ ⟩
  sum {d} (λ a → sum {d′} (λ b →
      K (combine a b) * act (kronMaps ze zd As Bs) (tail-at (kron (leg zd) X Y) (combine a b)) js))
    ≈⟨ sum-cong-≋ {d} (λ a → sum-cong-≋ {d′} (λ b → term a b)) ⟩
  sum {d} (λ a → sum {d′} (λ b → (A j₁ a * act As (tail-at X a) js₁) * (B j₂ b * act Bs (tail-at Y b) js₂)))
    ≈⟨ sym (sum-product {d} {d′} (λ a → A j₁ a * act As (tail-at X a) js₁)
                                 (λ b → B j₂ b * act Bs (tail-at Y b) js₂)) ⟩
  sum {d} (λ a → A j₁ a * act As (tail-at X a) js₁) * sum {d′} (λ b → B j₂ b * act Bs (tail-at Y b) js₂) ∎
  where
  j₁ = proj₁ (remQuot {e} e′ j)
  j₂ = proj₂ (remQuot {e} e′ j)
  js₁ = proj₁ (unpair ze js)
  js₂ = proj₂ (unpair ze js)
  K : Fin (d N.* d′) → Carrier
  K i = A j₁ (proj₁ (remQuot {d} d′ i)) * B j₂ (proj₂ (remQuot {d} d′ i))
  medial′ : ∀ a b c e → (a * b) * (c * e) ≈ (a * c) * (b * e)
  medial′ a b c e = trans (*-assoc a b (c * e)) (trans (*-cong refl (trans (sym (*-assoc b c e)) (trans (*-cong (*-comm b c) refl) (*-assoc c b e)))) (sym (*-assoc a c (b * e))))
  term : ∀ a b → K (combine a b) * act (kronMaps ze zd As Bs) (tail-at (kron (leg zd) X Y) (combine a b)) js
       ≈ (A j₁ a * act As (tail-at X a) js₁) * (B j₂ b * act Bs (tail-at Y b) js₂)
  term a b = trans (*-cong (reflexive (E.cong (λ p → A j₁ (proj₁ p) * B j₂ (proj₂ p)) (remQuot-combine {k = d′} a b)))
                           (trans (act-cong {As = kronMaps ze zd As Bs} ≋ᵐ-refl
                                    (λ is → reflexive (E.cong (λ p → X (proj₁ p , proj₁ (unpair zd is)) * Y (proj₂ p , proj₂ (unpair zd is))) (remQuot-combine {k = d′} a b))) js)
                                  (act-kron ze zd As Bs (tail-at X a) (tail-at Y b) js)))
                   (medial′ (A j₁ a) (B j₂ b) _ _ )

restricts-kron : ∀ {ds ds′ gs es es′ fs} (zd : Zip N._*_ ds ds′ gs) (ze : Zip N._*_ es es′ fs)
  {X : Tensor ds} {Y : Tensor ds′} {U : Tensor es} {V : Tensor es′} →
  Restricts X U → Restricts Y V → Restricts (kron zd X Y) (kron ze U V)
restricts-kron zd ze {X} {Y} (restricts As p) (restricts Bs q) =
  restricts (kronMaps ze zd As Bs) λ k →
    trans (act-kron ze zd As Bs X Y k) (kron-cong ze p q k)
  where
  kron-cong : ∀ {es es′ fs} (z : Zip N._*_ es es′ fs) {U U′ : Tensor es} {V V′ : Tensor es′} →
    U ≈ᵗ U′ → V ≈ᵗ V′ → kron z U V ≈ᵗ kron z U′ V′
  kron-cong z p q k = *-cong (p (proj₁ (unpair z k))) (q (proj₂ (unpair z k)))

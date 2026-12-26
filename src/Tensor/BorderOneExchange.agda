{-# OPTIONS --safe --without-K #-}
import Data.Product.Base
open import Algebra.Bundles using (CommutativeRing)
import Tensor.Coefficients
open import Relation.Nullary using (¬_)
module Tensor.BorderOneExchange {c ℓ} (R P : CommutativeRing c ℓ)
  (L : Tensor.Coefficients.Laws (CommutativeRing.commutativeSemiring R) (CommutativeRing.commutativeSemiring P))
  (inv : ∀ x → ¬ CommutativeRing._≈_ R x (CommutativeRing.0# R) →
    Data.Product.Base.∃ λ y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.1# R)) where

open CommutativeRing R hiding (zero)
private
  module S = CommutativeRing P
open import Tensor.RankOne R inv using (Pos; here; there; put; get; Exchange; Tensor)
open import Tensor.Degeneration commutativeSemiring S.commutativeSemiring L using (Approx; approx; embed)
open Tensor.Coefficients.Leading commutativeSemiring S.commutativeSemiring L using (Lead; times; change)
open Tensor.Coefficients.Laws L using (respect)
import Tensor.Decomposition S.commutativeSemiring as D
open import Data.Product.Base using (_,_; proj₂)
open import Data.Fin.Base using (zero)
open import Algebra.Properties.CommutativeSemigroup S.*-commutativeSemigroup using (medial)

-- Exchange the two head factors or recurse on the tails.
value-exchange : ∀ {ds} (p : D.Pure ds) (q : Pos ds) x y →
  D.value p x S.* D.value p y S.≈
  D.value p (put q (get q y) x) S.* D.value p (put q (get q x) y)
value-exchange D.[] () x y
value-exchange (u D.∷ p) here (i , x) (j , y) =
  S.trans (medial _ _ _ _) (S.trans (S.*-cong (S.*-comm _ _) S.refl) (medial _ _ _ _))
value-exchange (u D.∷ p) (there q) (i , x) (j , y) =
  S.trans (medial _ _ _ _) (S.trans (S.*-cong S.refl (value-exchange p q x y)) (medial _ _ _ _))

border-one-exchange : ∀ {ds h} {T : Tensor ds} → Approx T h 1 → Exchange T
border-one-exchange {h = h} {T} (approx f sound) q x y =
  trans (sym (proj₂ (times (lead x) (lead y))))
    (trans (respect (value-exchange (f zero) q x y) _) (proj₂ (times (lead _) (lead _))))
  where
  lead : ∀ z → Lead h (D.value (f zero) z) (T z)
  lead z = change (S.sym (S.+-identityʳ _)) refl (sound z)

import Tensor.Decomposition commutativeSemiring as E
open import Tensor.RankOne R inv using (Factors; pure; recognize)
open import Data.List.Base using ([]; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- A nonempty shape has a leg into which we can absorb the scalar.
private
  factors : ∀ ds → Factors ds → E.Pure ds
  factors [] _ = E.[]
  factors (d ∷ ds) (u , us) = u E.∷ factors ds us

  scalar : ∀ ds s us x → s * E.value (factors ds us) x ≈ pure ds s us x
  scalar [] s _ _ = *-identityʳ s
  scalar (d ∷ ds) s (u , us) (i , x) =
    trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ _) refl)
      (trans (*-assoc _ _ _) (*-cong refl (scalar ds s us x))))

  zeros : ∀ ds → E.Pure ds
  zeros [] = E.[]
  zeros (d ∷ ds) = (λ _ → 0#) E.∷ zeros ds

exchange-border-one : (zero? : ∀ x → x ≈ 0# ⊎ ¬ x ≈ 0#) →
  ∀ {d ds} {T : Tensor (d ∷ ds)} → Exchange T → Approx T 0 1
exchange-border-one zero? {d} {ds} {T} ex with recognize zero? (d ∷ ds) T ex
... | inj₁ z = embed (E.exact (λ _ → zeros (d ∷ ds)) λ { (i , x) →
  trans (+-identityʳ _) (trans (zeroˡ _) (sym (z (i , x)))) })
... | inj₂ (s , (u , us) , eq) = embed (E.exact (λ _ → (λ i → u i * s) E.∷ factors ds us)
  λ { (i , x) → trans (+-identityʳ _) (trans (*-assoc _ _ _)
    (trans (*-cong refl (scalar ds s us x)) (sym (eq (i , x))))) })

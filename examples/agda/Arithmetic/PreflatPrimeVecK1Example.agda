{-# OPTIONS --safe --without-K #-}
-- A restricted regression instance of `Arithmetic.Preflat.Over.Preflat`.  It is NOT a general
-- existence result for preflat prices.
--
--   legs      k = 1 (two legs); tensors of `Arithmetic.PreflatWorld` over ℚ, ordered by restriction.
--   Place     a positive length c : Carrier of G (a pair with P c).
--   Hom       ⊤ (push∗ = id, y ∘ʰ tt = y), so (push) is trivial.
--   carrier   `Arithmetic.PrimeVecCarrier`: prime-exponent vectors over G, log-cone order.
--   price     F (c , _) t = lam c (rankᵒ 0 t), the rank of the flattening separating leg 0 from leg 1.
--   wire      wirePlace p q = p, wireT = ⟨2⟩, len p q = lam c_p 2.  This `len` is a stand-in, not a
--             geometric length: no site geometry enters.
--
-- Laws and their sources:
--   (zero)  `Arithmetic.RankPriceKron.rk-zero` and `lam-0`.
--   (mono)  `PreflatRank.rank-restrict-mono`, `rk-positive`, `PrimeVecCarrier.lam-mono`.
--   (mul)   `PreflatRank.rankᵒ-kron`, `rk-positive`, `PrimeVecCarrier.lam-mul′`.
--   (push)  reflexivity.
--   (wire)  `PreflatCutRank.rank-unitᵒ` (cut with one row leg and one column leg).
open import Arithmetic.OrderedAbGroup using (OrderedAbGroup)

module Arithmetic.PreflatPrimeVecK1Example (G : OrderedAbGroup) where

open import Data.Nat.Base using (_≤_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeMonoid)

open import Arithmetic.Preflat using (module Over)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 1
  using (world; ⟨_⟩ᵒ; IsZeroᵒ; Obj; module Obj)
open import Arithmetic.PreflatRank 1 using (rankᵒ; rank-restrict-mono; rankᵒ-kron; selN)
import Arithmetic.PreflatCutRank
open import Arithmetic.TensorFlatteningPure using (rk-positive)
open import Arithmetic.RankPriceKron using (rk-zero)
open import Arithmetic.PrimeVec G
open import Arithmetic.PrimeVecCarrier G
open OrderedAbGroup G using (Carrier; P)

private
  module CR = Arithmetic.PreflatCutRank 1
  open Obj
  module VM = CommutativeMonoid vecMonoid

Place : Set
Place = Σ Carrier P

-- A nonzero tensor has flattening rank ≥ 1.
rank-pos : ∀ (X : Obj) → ¬ IsZeroᵒ X → 1 ≤ rankᵒ 0 X
rank-pos X nz = rk-positive (selN 0 (shape X)) (tensor X) nz

F₁ : Place → Obj → Vec
F₁ y t = lam (proj₁ y) (rankᵒ 0 t)

module O = Over vecMonoid _≤v_ vec-isPartialOrder ⊕-mono-≤v ⊕-cancelˡ world
             Place ⊤ Place (λ y _ → y) (λ _ t → t) (λ p _ → p) (λ _ _ → ⟨ 2 ⟩ᵒ) (λ p _ → lam (proj₁ p) 2)

preflat-k1 : O.Preflat
preflat-k1 = record
  { F = F₁
  ; F-zero = λ y {t} z → VM.trans (lam-≡ (proj₁ y) (rk-zero (selN 0 (shape t)) (tensor t) z)) (lam-0 (proj₁ y))
  ; mono = λ y {s} {t} nz r → lam-mono {proj₁ y} {rankᵒ 0 s} {rankᵒ 0 t} (proj₂ y) (rank-pos s nz) (rank-restrict-mono 0 {s} {t} r)
  ; mul = λ y {s} {t} nzs nzt →
      VM.trans (lam-≡ (proj₁ y) (rankᵒ-kron 0 s t)) (lam-mul′ (proj₁ y) (rank-pos s nzs) (rank-pos t nzt))
  ; push = λ y h nz → VM.refl
  ; wire = λ p q → lam-≡ (proj₁ p) (CR.rank-unitᵒ 2 (selN 0 (shape ⟨ 2 ⟩ᵒ)) refl refl)
  }

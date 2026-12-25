{-# OPTIONS --safe --without-K #-}
-- Equal ranks of complementary cuts, from the flattening matrices.
--
-- Let S be a tensor on the shape ds ++ es, and S′ the tensor on es ++ ds with
-- S′(b , a) = S(a , b) (S with its two blocks of legs swapped). The flattening
-- of S′ across (es | ds) is the transpose of the flattening of S across
-- (ds | es). Row rank equals column rank (LinearAlgebra.RankTranspose,
-- `rank-transpose`), so both cuts have the same rank:
--
--   flatten-swap : rank (flatten S′) ≡ rank (flatten S).
--
-- `rk-two-site` gives the hypothesis rk {p} = rk {q} of
-- Arithmetic.CroftonTwoSitePrice.two-site-price (take r = rk {p}).
-- In a two-site network the cut {p} | {q} and the cut {q} | {p} are one cut
-- seen from both sides, so rk {p} = rk {q}. Only this equality is derived.
-- That rk is the flattening rank of the network is the assumption `rkp`, `rkq`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CroftonRankAdapter {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; rank-transpose)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.IndexFin using (enum)
open import Tensor.Finite (CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })) using (Tensor)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })) using (cat)

Swapped : ∀ {ds es} → Tensor (ds ++ es) → Tensor (es ++ ds) → Set
Swapped {ds} {es} S S′ = ∀ a b → S′ (cat {es} {ds} b a) ≡ S (cat {ds} {es} a b)

flatten-swap : ∀ {ds es} {S : Tensor (ds ++ es)} {S′ : Tensor (es ++ ds)} → Swapped S S′ →
  Solve.rank (flatten {es} {ds} S′) ≡ Solve.rank (flatten {ds} {es} S)
flatten-swap {ds} {es} {S} {S′} sw =
  trans (rank-cong {X = flatten {es} {ds} S′} {Y = flatten {ds} {es} S ᵀ}
          (λ j i → sw (enum ds i) (enum es j)))
        (rank-transpose (flatten {ds} {es} S))

-- The ranks of the two single-site cuts of a two-site tensor agree.
-- `rk` is any rank function on lists of sites that records the flattening ranks.
rk-two-site : ∀ {A : Set} (rk : List A → ℕ) {p q : A} {dp dq} {S : Tensor (dp ++ dq)} {S′ : Tensor (dq ++ dp)} →
  Swapped S S′ →
  rk (p ∷ []) ≡ Solve.rank (flatten {dp} {dq} S) → rk (q ∷ []) ≡ Solve.rank (flatten {dq} {dp} S′) →
  rk (p ∷ []) ≡ rk (q ∷ [])
rk-two-site rk {dp = dp} {dq} {S} {S′} sw rp rq =
  trans rp (sym (trans rq (flatten-swap {dp} {dq} {S} {S′} sw)))

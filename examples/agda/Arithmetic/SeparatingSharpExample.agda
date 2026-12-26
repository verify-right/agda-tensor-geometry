{-# OPTIONS --safe --without-K #-}
-- A separating cut can multiply or divide flattening rank by the
-- dimension b of the moved leg. Both changes occur for the same tensor.
--
-- For positive a and b take a copies of the b × b identity matrix,
-- stacked vertically. Splitting the first leg gives T[i,j,k] = δ(j,k).
-- The cut rank depends only on whether j and k lie on opposite sides.
module Arithmetic.SeparatingSharpExample where

open import Arithmetic.TensorFlattening using (QS; Sel; rk)
open import Arithmetic.TensorFlatteningReindex using (CutMaps; rk-cut)
open import Arithmetic.TensorFlatteningSplit using (split; unsplit; rk-split)
open import Arithmetic.CopyRestriction QS using (unit)
open import Arithmetic.UnitCutRank using
  (rank-unit-cut; rank-unit-positive; rank-unit-all-rows; rank-unit-all-cols)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (≤-antisym)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (id; _∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Tensor.Finite QS using (Tensor)
open import Tensor.Index using (Index)

module _ {a b : ℕ} (i₀ : Fin a) (j₀ : Fin b) where
  private
    pair = b ∷ b ∷ []
    wire : Tensor pair
    wire = unit b pair

    project : Index (a * b ∷ b ∷ []) → Index pair
    project (k , x) = proj₂ (remQuot {a} b k) , x

  stacked : Tensor (a * b ∷ b ∷ [])
  stacked = wire ∘ project

  private
    -- Every row or column repeated by the spectator i has a representative i₀.
    forget : ∀ i x → project (unsplit a b (i , x)) ≡ x
    forget i (j , x) = cong (λ z → proj₂ z , x) (remQuot-combine i j)

    repeat-cut : ∀ c (cs : Sel pair) →
      CutMaps {pair} {a ∷ pair} (project ∘ unsplit a b) cs (c , cs)
    repeat-cut true cs = record
      { ρ′ = proj₂ ; γ′ = id
      ; ρ = (i₀ ,_) ; γ = id
      ; ρ′ρ = λ _ → refl ; γ′γ = λ _ → refl
      ; law = λ { (i , r) t → forget i _ } }
    repeat-cut false cs = record
      { ρ′ = id ; γ′ = proj₂
      ; ρ = id ; γ = (i₀ ,_)
      ; ρ′ρ = λ _ → refl ; γ′γ = λ _ → refl
      ; law = λ { r (i , t) → forget i _ } }

    refined : ∀ c d e → rk (c , d , e , tt) (split a b stacked) ≡ rk (d , e , tt) wire
    refined c d e = rk-cut (repeat-cut c (d , e , tt)) wire

    original : ∀ c e → rk (c , e , tt) stacked ≡ rk (c , e , tt) wire
    original c e = trans (sym (rk-split a b c (e , tt) stacked)) (refined c c e)

    together : ∀ c → rk (c , c , tt) wire ≡ 1
    together true = ≤-antisym (rank-unit-all-rows {b} pair (true , true , tt) refl)
      (rank-unit-positive {b} b (b ∷ []) (true , true , tt) j₀)
    together false = ≤-antisym (rank-unit-all-cols {b} pair (false , false , tt) refl)
      (rank-unit-positive {b} b (b ∷ []) (false , false , tt) j₀)

    apart : ∀ c → rk (c , not c , tt) wire ≡ b
    apart true = rank-unit-cut {b} pair (true , false , tt) refl refl
    apart false = rank-unit-cut {b} pair (false , true , tt) refl refl

  -- Moving j away from k creates an identity block of size b.
  sharp-increase : ∀ c → rk (c , c , tt) stacked ≡ 1 ×
    rk (c , not c , c , tt) (split a b stacked) ≡ b
  sharp-increase true = trans (original true true) (together true) ,
    trans (refined true false true) (apart false)
  sharp-increase false = trans (original false false) (together false) ,
    trans (refined false true false) (apart true)

  -- Moving j to the side of k leaves only one independent row or column.
  sharp-decrease : ∀ c → rk (c , not c , tt) stacked ≡ b ×
    rk (c , not c , not c , tt) (split a b stacked) ≡ 1
  sharp-decrease c = trans (original c (not c)) (apart c) ,
    trans (refined c (not c) (not c)) (together (not c))

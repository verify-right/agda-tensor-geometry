{-# OPTIONS --safe --without-K #-}
-- Regrouping the legs of a tensor, and its effect on flattening rank.
--
-- `Reg ds es` is a derivation that turns the shape ds into the shape es by elementary moves:
--   prep d      keep a leg,                      swap d e    exchange two adjacent legs,
--   group d e   merge two adjacent legs of dimensions d, e into one leg of dimension d·e,
--   unit        adjoin a leg of dimension 1,     _then_      composition.
-- Every derivation gives an index map `un π : Index es → Index ds` and the regrouped tensor
--
--   push π T = T ∘ un π     on the shape es      (group: the new leg index k is read as (i , j) = remQuot k).
--
-- A selection cs of the legs of es is pulled back to the selection `pull π cs` of ds: a merged leg
-- is a row (column) leg exactly when both of its factors are, a leg of dimension 1 is dropped.
-- Every elementary move respects the cut (`cutMaps`), so
--
--   rk cs (push π T) ≡ rk (pull π cs) T                                          (`rk-push`),
--
-- the push law of T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2,
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 , for the flattening preflat: the rank across S is the
-- rank of the source across the preimage of S.  Only cuts that are pulled back are covered; a group move
-- cannot send one factor to the rows and the other to the columns.
-- Derivations without `group` and `unit` are the permutations `_↭_` (`perm`): see `rk-permute`.
module Arithmetic.TensorFlatteningRegroup where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
import Data.List.Relation.Binary.Permutation.Propositional as ↭
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening
open import Arithmetic.TensorFlatteningReindex
open import Tensor.Finite QS using (Tensor)

data Reg : Shape → Shape → Set where
  idʳ : ∀ {ds} → Reg ds ds
  prep : ∀ {ds es} d → Reg ds es → Reg (d ∷ ds) (d ∷ es)
  swap : ∀ {ds es} d e → Reg ds es → Reg (d ∷ e ∷ ds) (e ∷ d ∷ es)
  group : ∀ {ds es} d e → Reg ds es → Reg (d ∷ e ∷ ds) (d ×ₙ e ∷ es)
  unit : ∀ {ds es} → Reg ds es → Reg ds (1 ∷ es)
  _then_ : ∀ {ds es fs} → Reg ds es → Reg es fs → Reg ds fs

pull : ∀ {ds es} → Reg ds es → Sel es → Sel ds
pull idʳ cs = cs
pull (prep d π) (b , cs) = b , pull π cs
pull (swap d e π) (b₁ , b₂ , cs) = b₂ , b₁ , pull π cs
pull (group d e π) (b , cs) = b , b , pull π cs
pull (unit π) (b , cs) = pull π cs
pull (π then σ) cs = pull π (pull σ cs)

un : ∀ {ds es} → Reg ds es → Index es → Index ds
un idʳ x = x
un (prep d π) (i , x) = i , un π x
un (swap d e π) (j , i , x) = i , j , un π x
un (group d e π) (k , x) = proj₁ (remQuot {d} e k) , proj₂ (remQuot {d} e k) , un π x
un (unit π) (z , x) = un π x
un (π then σ) x = un π (un σ x)

push : ∀ {ds es} → Reg ds es → Tensor ds → Tensor es
push π T = T ∘ un π

cutMaps : ∀ {ds es} (π : Reg ds es) (cs : Sel es) → CutMaps (un π) (pull π cs) cs
cutMaps idʳ cs = idᶜ cs
cutMaps (π then σ) cs = cutMaps π (pull σ cs) ∘ᶜ cutMaps σ cs
cutMaps (prep d π) (true , cs) = let M = cutMaps π cs in record
  { ρ′ = λ { (i , r) → i , ρ′ M r } ; γ′ = γ′ M
  ; ρ = λ { (i , r) → i , ρ M r } ; γ = γ M
  ; ρ′ρ = λ { (i , r) → cong (i ,_) (ρ′ρ M r) } ; γ′γ = γ′γ M
  ; law = λ { (i , r) c → cong (i ,_) (law M r c) } }
cutMaps (prep d π) (false , cs) = let M = cutMaps π cs in record
  { ρ′ = ρ′ M ; γ′ = λ { (j , c) → j , γ′ M c }
  ; ρ = ρ M ; γ = λ { (j , c) → j , γ M c }
  ; ρ′ρ = ρ′ρ M ; γ′γ = λ { (j , c) → cong (j ,_) (γ′γ M c) }
  ; law = λ { r (j , c) → cong (j ,_) (law M r c) } }
cutMaps (swap d e π) (true , true , cs) = let M = cutMaps π cs in record
  { ρ′ = λ { (j , i , r) → i , j , ρ′ M r } ; γ′ = γ′ M
  ; ρ = λ { (i , j , r) → j , i , ρ M r } ; γ = γ M
  ; ρ′ρ = λ { (i , j , r) → cong (λ y → i , j , y) (ρ′ρ M r) } ; γ′γ = γ′γ M
  ; law = λ { (j , i , r) c → cong (λ y → i , j , y) (law M r c) } }
cutMaps (swap d e π) (true , false , cs) = let M = cutMaps π cs in record
  { ρ′ = λ { (j , r) → j , ρ′ M r } ; γ′ = λ { (i , c) → i , γ′ M c }
  ; ρ = λ { (j , r) → j , ρ M r } ; γ = λ { (i , c) → i , γ M c }
  ; ρ′ρ = λ { (j , r) → cong (j ,_) (ρ′ρ M r) } ; γ′γ = λ { (i , c) → cong (i ,_) (γ′γ M c) }
  ; law = λ { (j , r) (i , c) → cong (λ y → i , j , y) (law M r c) } }
cutMaps (swap d e π) (false , true , cs) = let M = cutMaps π cs in record
  { ρ′ = λ { (i , r) → i , ρ′ M r } ; γ′ = λ { (j , c) → j , γ′ M c }
  ; ρ = λ { (i , r) → i , ρ M r } ; γ = λ { (j , c) → j , γ M c }
  ; ρ′ρ = λ { (i , r) → cong (i ,_) (ρ′ρ M r) } ; γ′γ = λ { (j , c) → cong (j ,_) (γ′γ M c) }
  ; law = λ { (i , r) (j , c) → cong (λ y → i , j , y) (law M r c) } }
cutMaps (swap d e π) (false , false , cs) = let M = cutMaps π cs in record
  { ρ′ = ρ′ M ; γ′ = λ { (j , i , c) → i , j , γ′ M c }
  ; ρ = ρ M ; γ = λ { (i , j , c) → j , i , γ M c }
  ; ρ′ρ = ρ′ρ M ; γ′γ = λ { (i , j , c) → cong (λ y → i , j , y) (γ′γ M c) }
  ; law = λ { r (j , i , c) → cong (λ y → i , j , y) (law M r c) } }
cutMaps (group d e π) (true , cs) = let M = cutMaps π cs in record
  { ρ′ = λ { (k , r) → proj₁ (remQuot {d} e k) , proj₂ (remQuot {d} e k) , ρ′ M r } ; γ′ = γ′ M
  ; ρ = λ { (i , j , r) → combine i j , ρ M r } ; γ = γ M
  ; ρ′ρ = λ { (i , j , r) → cong₂ (λ p y → proj₁ p , proj₂ p , y) (remQuot-combine {d} {e} i j) (ρ′ρ M r) }
  ; γ′γ = γ′γ M
  ; law = λ { (k , r) c → cong (λ y → proj₁ (remQuot {d} e k) , proj₂ (remQuot {d} e k) , y) (law M r c) } }
cutMaps (group d e π) (false , cs) = let M = cutMaps π cs in record
  { ρ′ = ρ′ M ; γ′ = λ { (k , c) → proj₁ (remQuot {d} e k) , proj₂ (remQuot {d} e k) , γ′ M c }
  ; ρ = ρ M ; γ = λ { (i , j , c) → combine i j , γ M c }
  ; ρ′ρ = ρ′ρ M
  ; γ′γ = λ { (i , j , c) → cong₂ (λ p y → proj₁ p , proj₂ p , y) (remQuot-combine {d} {e} i j) (γ′γ M c) }
  ; law = λ { r (k , c) → cong (λ y → proj₁ (remQuot {d} e k) , proj₂ (remQuot {d} e k) , y) (law M r c) } }
cutMaps (unit π) (true , cs) = let M = cutMaps π cs in record
  { ρ′ = λ { (z , r) → ρ′ M r } ; γ′ = γ′ M
  ; ρ = λ r → zero , ρ M r ; γ = γ M
  ; ρ′ρ = ρ′ρ M ; γ′γ = γ′γ M
  ; law = λ { (z , r) c → law M r c } }
cutMaps (unit π) (false , cs) = let M = cutMaps π cs in record
  { ρ′ = ρ′ M ; γ′ = λ { (z , c) → γ′ M c }
  ; ρ = ρ M ; γ = λ c → zero , γ M c
  ; ρ′ρ = ρ′ρ M ; γ′γ = γ′γ M
  ; law = λ { r (z , c) → law M r c } }

-- The push law for flattening ranks.
rk-push : ∀ {ds es} (π : Reg ds es) (cs : Sel es) (T : Tensor ds) → rk cs (push π T) ≡ rk (pull π cs) T
rk-push π cs T = rk-cut (cutMaps π cs) T

------------------------------------------------------------------------
-- Leg permutations

perm : ∀ {ds es} → ds ↭ es → Reg ds es
perm ↭.refl = idʳ
perm (↭.prep d π) = prep d (perm π)
perm (↭.swap d e π) = swap d e (perm π)
perm (↭.trans π σ) = perm π then perm σ

-- Permuting the legs of T and cutting across S is cutting T across the preimage of S.
rk-permute : ∀ {ds es} (π : ds ↭ es) (cs : Sel es) (T : Tensor ds) → rk cs (push (perm π) T) ≡ rk (pull (perm π) cs) T
rk-permute π = rk-push (perm π)

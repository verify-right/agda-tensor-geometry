{-# OPTIONS --safe --without-K #-}
-- Position of two distinct elements u, v in a list without repetitions.
--
-- `split-two`. If L has no repeated element and contains u ≠ v, then
--
--   L = L₁ ++ x ∷ L₂ ++ y ∷ L₃,   (x , y) = (u , v) or (v , u),
--
-- and no element of L₁, L₂, L₃ is u or v. The first of u, v in L is x.
module Arithmetic.CroftonSpectatorSplit {A : Set} where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
import Data.List.Relation.Binary.Permutation.Propositional as P
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

-- no repetitions
Unique : List A → Set
Unique = AllPairs _≢_

-- p is neither u nor v
Neutral : A → A → A → Set
Neutral u v p = (p ≢ u) × (p ≢ v)

Split : A → A → List A → Set
Split u v L = ∃ λ L₁ → ∃ λ x → ∃ λ L₂ → ∃ λ y → ∃ λ L₃ →
  (L ≡ L₁ ++ x ∷ L₂ ++ y ∷ L₃) × All (Neutral u v) L₁ × All (Neutral u v) L₂ × All (Neutral u v) L₃
  × ((x ≡ u × y ≡ v) ⊎ (x ≡ v × y ≡ u))

-- permutation keeps the absence of repetitions
unique-↭ : ∀ {xs ys : List A} → xs ↭ ys → Unique xs → Unique ys
unique-↭ P.refl            u = u
unique-↭ (P.prep x p)       (ax ∷ u) = All-resp-↭ p ax ∷ unique-↭ p u
unique-↭ (P.swap x y p)     ((xy ∷ ax) ∷ (ay ∷ u)) =
  ((λ yx → xy (sym yx)) ∷ All-resp-↭ p ay) ∷ (All-resp-↭ p ax ∷ unique-↭ p u)
unique-↭ (P.trans p q) u = unique-↭ q (unique-↭ p u)

private
  Around : A → List A → Set
  Around v L = ∃ λ L₁ → ∃ λ L₂ → (L ≡ L₁ ++ v ∷ L₂) × All (_≢ v) L₁ × All (_≢ v) L₂

  around-cons : ∀ {v L} p → p ≢ v → Around v L → Around v (p ∷ L)
  around-cons p pv (L₁ , L₂ , eq , a₁ , a₂) = p ∷ L₁ , L₂ , cong (p ∷_) eq , (pv ∷ a₁) , a₂

  -- v ∈ L splits L around its only occurrence of v
  around : ∀ {v L} → v ∈ L → Unique L → Around v L
  around {v} {p ∷ L} (here e) (ap ∷ _) =
    [] , L , cong (_∷ L) (sym e) , [] , All.map (λ {q} pq qv → pq (trans (sym e) (sym qv))) ap
  around {v} {p ∷ L} (there m) (ap ∷ uL) = around-cons p (All.lookup ap m) (around m uL)

  parts : ∀ {P : A → Set} {L L₁ L₂ : List A} {v} → L ≡ L₁ ++ v ∷ L₂ → All P L → All P L₁ × All P L₂
  parts {P} {L₁ = L₁} eq a = proj₁ r , tl (proj₂ r)
    where
    r = AP.++⁻ L₁ (subst (All P) eq a)
    tl : ∀ {x xs} → All P (x ∷ xs) → All P xs
    tl (_ ∷ t) = t

  neutral : ∀ {u v p} {L : List A} → All (p ≢_) L → u ≡ p → All (_≢ v) L → All (Neutral u v) L
  neutral ap eu av = All.map (λ {q} (pq , qv) → (λ qu → pq (trans (sym eu) (sym qu))) , qv) (All.zip (ap , av))

  neutral′ : ∀ {u v p} {L : List A} → All (p ≢_) L → v ≡ p → All (_≢ u) L → All (Neutral u v) L
  neutral′ ap ev au = All.map (λ {q} (pq , qu) → qu , (λ qv → pq (trans (sym ev) (sym qv)))) (All.zip (ap , au))

split-two : ∀ {u v L} → u ∈ L → v ∈ L → u ≢ v → Unique L → Split u v L
split-two {u} {v} {p ∷ L} (here eu) (here ev) uv _ = ⊥-elim (uv (trans eu (sym ev)))
split-two {u} {v} {p ∷ L} (here eu) (there mv) uv (ap ∷ uL) with around mv uL
... | L₁ , L₂ , eq , a₁ , a₂ =
  [] , p , L₁ , v , L₂ , cong (p ∷_) eq , [] ,
  neutral (proj₁ (parts eq ap)) eu a₁ , neutral (proj₂ (parts eq ap)) eu a₂ , inj₁ (sym eu , refl)
split-two {u} {v} {p ∷ L} (there mu) (here ev) uv (ap ∷ uL) with around mu uL
... | L₁ , L₂ , eq , a₁ , a₂ =
  [] , p , L₁ , u , L₂ , cong (p ∷_) eq , [] ,
  neutral′ (proj₁ (parts eq ap)) ev a₁ , neutral′ (proj₂ (parts eq ap)) ev a₂ , inj₂ (sym ev , refl)
split-two {u} {v} {p ∷ L} (there mu) (there mv) uv (ap ∷ uL) with split-two mu mv uv uL
... | L₁ , x , L₂ , y , L₃ , eq , n₁ , n₂ , n₃ , r =
  p ∷ L₁ , x , L₂ , y , L₃ , cong (p ∷_) eq , ((All.lookup ap mu , All.lookup ap mv) ∷ n₁) , n₂ , n₃ , r

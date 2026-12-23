{-# OPTIONS --safe --without-K #-}
-- The increasing enumeration of a subset of Fin n, and its behaviour under adding one element.
--
-- `word B` lists the elements k with B k ≡ true in increasing order, computed by recursion on n:
-- word (B on Fin (suc n)) = (0 if B 0) followed by the successors of word (B ∘ suc).
-- Main lemma (`word-add`): if B j ≡ true, Q j ≡ false and B, Q agree off j, then
--     word B ↭ j ∷ word Q
-- (a permutation of lists). Together with the sign of a determinant under row permutations
-- (`Arithmetic.MinorPermutation`) this identifies the minor of B−i+j with the minor of the rows
-- (j, B∖i) up to sign.
module Arithmetic.SubsetWord where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (suc-injective)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; ↭-reflexive) renaming (refl to ↭-refl; prep to ↭-prep; swap to ↭-swap; trans to ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)


open import Arithmetic.ValuatedMatroidLocal using (Subset)

step : ∀ {n} → Bool → List (Fin n) → List (Fin (suc n))
step true ys = fz ∷ map fs ys
step false ys = map fs ys

word : ∀ {n} → Subset n → List (Fin n)
word {zero} B = []
word {suc n} B = step (B fz) (word (B ∘ fs))

word-ext : ∀ {n} {B C : Subset n} → (∀ k → B k ≡ C k) → word B ≡ word C
word-ext {zero} h = refl
word-ext {suc n} h = cong₂ step (h fz) (word-ext (λ k → h (fs k)))

step-∈ : ∀ {n} b (ys : List (Fin n)) k → k ∈ step b ys → (k ≡ fz × b ≡ true) ⊎ ∃ λ k′ → k ≡ fs k′ × k′ ∈ ys
step-∈ true ys .fz (here refl) = inj₁ (refl , refl)
step-∈ true ys k (there h) with ∈-map⁻ fs h
... | k′ , m , e = inj₂ (k′ , e , m)
step-∈ false ys k h with ∈-map⁻ fs h
... | k′ , m , e = inj₂ (k′ , e , m)

-- Every listed element belongs to the subset.
word-∈ : ∀ {n} (B : Subset n) k → k ∈ word B → B k ≡ true
word-∈ {zero} B () h
word-∈ {suc n} B k h = go k (step-∈ (B fz) (word (B ∘ fs)) k h)
  where
  go : ∀ k → (k ≡ fz × B fz ≡ true) ⊎ ∃ (λ k′ → k ≡ fs k′ × k′ ∈ word (B ∘ fs)) → B k ≡ true
  go .fz (inj₁ (refl , b)) = b
  go .(fs k′) (inj₂ (k′ , refl , m)) = word-∈ (B ∘ fs) k′ m

step-perm : ∀ {n} b (X Y : List (Fin n)) j → X ↭ j ∷ Y → step b X ↭ fs j ∷ step b Y
step-perm true X Y j p = ↭-trans (↭-prep fz (map⁺ fs p)) (↭-swap fz (fs j) ↭-refl)
step-perm false X Y j p = map⁺ fs p

-- word B ↭ j ∷ word Q when B = Q + j.
word-add : ∀ {n} (B Q : Subset n) j → B j ≡ true → Q j ≡ false → (∀ k → ¬ k ≡ j → B k ≡ Q k) →
  word B ↭ j ∷ word Q
word-add {zero} B Q () Bj Qj h
word-add {suc n} B Q fz Bj Qj h = ↭-reflexive
  (trans (cong (λ b → step b (word (B ∘ fs))) Bj)
    (trans (cong (λ z → fz ∷ map fs z) (word-ext (λ k → h (fs k) (λ ()))))
      (cong (fz ∷_) (sym (cong (λ b → step b (word (Q ∘ fs))) Qj)))))
word-add {suc n} B Q (fs j) Bj Qj h =
  subst (λ b → step b (word (B ∘ fs)) ↭ fs j ∷ step (Q fz) (word (Q ∘ fs))) (sym (h fz (λ ())))
    (step-perm (Q fz) (word (B ∘ fs)) (word (Q ∘ fs)) j
      (word-add (B ∘ fs) (Q ∘ fs) j Bj Qj (λ k ne → h (fs k) (λ e → ne (suc-injective e)))))

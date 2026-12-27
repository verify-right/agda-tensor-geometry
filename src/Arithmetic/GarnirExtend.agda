{-# OPTIONS --safe --without-K #-}

-- Permutations of the Garnir exchange set A ++ B.
--
-- For Unique (A ++ B), a signed permutation p of Fin (|A| + |B|) acts on the positions Fin n by
-- `extend (garnirEmb A B u) p`.  This action
--   * fixes every position outside A ++ B       (`extend-fixes`),
--   * permutes the list A ++ B                  (`extend-perm`),
-- so `map (extend E r) (A ++ B) ↭ A ++ B` for every shuffle r ∈ R₀ |A| |B| (and every other p).
-- Together with the position-level Garnir step (Arithmetic.GarnirPositionsAt) this puts the
-- Garnir terms of James, LNM 682, §7-8 in the form needed for the straightening order.

module Arithmetic.GarnirExtend where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; lookup)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭ₛ⇒↭)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; setoid)

open import Arithmetic.GarnirEmbedding
open import Arithmetic.SignedPermutationAction using (SPerm)
open SPerm
open import Arithmetic.SignedPermutationExtend using (Emb; extend; ext; ext-ι; ext-nothing; ext-inv; ι-inj)
open import Arithmetic.UniqueListPermutation using (bag⇒↭)

module _ {n : ℕ} (A B : List (Fin n)) (u : Unique (A ++ B)) where
  private
    E = garnirEmb A B u
    open Emb E

    -- members of a list are listed by the embedding
    mem-ι : ∀ (L : List (Fin n)) {x} → x ∈ L → ∃ λ k → ιAB [] L k ≡ x
    mem-ι (y ∷ L) (here e)  = Data.Fin.Base.zero , sym e
    mem-ι (y ∷ L) (there m) with mem-ι L m
    ... | k , e = Data.Fin.Base.suc k , e

    mem-AB : ∀ A' B' {x} → x ∈ A' ++ B' → ∃ λ j → ιAB A' B' j ≡ x
    mem-AB []       B' m = mem-ι B' m
    mem-AB (y ∷ A') B' (here e)  = Data.Fin.Base.zero , sym e
    mem-AB (y ∷ A') B' (there m) with mem-AB A' B' m
    ... | j , e = Data.Fin.Base.suc j , e

  -- positions outside A ++ B are fixed
  extend-fixes : ∀ (p : SPerm (Fin (length A + length B))) {x} → x ∉ A ++ B →
    Inverse.to (π (extend E p)) x ≡ x
  extend-fixes p {x} x∉ = go (pre x) refl
    where
    go : ∀ q → pre x ≡ q → ext E (Inverse.to (π p)) x ≡ x
    go (just j) e = ⊥-elim (x∉ (subst∈ (ι-pre e) (ιAB-∈ A B j)))
      where subst∈ : ∀ {y z : Fin n} → y ≡ z → y ∈ A ++ B → z ∈ A ++ B
            subst∈ refl m = m
    go nothing e = ext-nothing E (Inverse.to (π p)) e

  -- A ++ B is permuted
  extend-perm : ∀ (p : SPerm (Fin (length A + length B))) →
    map (Inverse.to (π (extend E p))) (A ++ B) ↭ A ++ B
  extend-perm p = ↭ₛ⇒↭ (bag⇒↭ (setoid (Fin n)) uM u into onto)
    where
    f g : Fin (length A + length B) → Fin (length A + length B)
    f = Inverse.to (π p)
    g = Inverse.from (π p)
    ρ : Fin n → Fin n
    ρ = Inverse.to (π (extend E p))

    inj : ∀ {x y} → ρ x ≡ ρ y → x ≡ y
    inj {x} {y} e = trans (sym (ext-inv E (Inverse.strictlyInverseʳ (π p)) x))
      (trans (cong (ext E g) e) (ext-inv E (Inverse.strictlyInverseʳ (π p)) y))

    uM : Unique (map ρ (A ++ B))
    uM = UP.map⁺ inj u

    into : ∀ {z} → z ∈ map ρ (A ++ B) → z ∈ A ++ B
    into m with ∈-map⁻ ρ m
    ... | x , x∈ , refl with mem-AB A B x∈
    ... | j , refl = subst∈ (sym (ext-ι E f j)) (ιAB-∈ A B (f j))
      where subst∈ : ∀ {y z : Fin n} → y ≡ z → y ∈ A ++ B → z ∈ A ++ B
            subst∈ refl m' = m'

    onto : ∀ {z} → z ∈ A ++ B → z ∈ map ρ (A ++ B)
    onto m with mem-AB A B m
    ... | j , refl = subst∈ (trans (ext-ι E f (g j)) (cong (ιAB A B) (Inverse.strictlyInverseˡ (π p) j)))
                       (∈-map⁺ ρ (ιAB-∈ A B (g j)))
      where
      subst∈ : ∀ {y z : Fin n} → y ≡ z → y ∈ map ρ (A ++ B) → z ∈ map ρ (A ++ B)
      subst∈ refl m' = m'

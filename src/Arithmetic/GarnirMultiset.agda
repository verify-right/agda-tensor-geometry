{-# OPTIONS --safe --without-K #-}

-- A shuffle that sends an index of A into B changes the multiset of entries on A.
--
-- Let val : Fin n → X be injective on the Garnir set A ++ B, E = garnirEmb A B u, and p a signed
-- permutation of Fin (|A| + |B|) with p (i ↑ˡ |B|) = |A| ↑ʳ j for some i, j (p moves an A-index
-- into B).  Put val'' = val ∘ extend E p.  Then the entries of val'' on A are not a permutation
-- of the entries of val on A: val'' (A!i) = val (B!j), and B!j ∉ A.

module Arithmetic.GarnirMultiset where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; lookup)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-lookup)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (∃₂; _,_)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

open import Arithmetic.GarnirEmbedding
open import Arithmetic.SignedPermutationAction using (SPerm)
open SPerm
open import Arithmetic.SignedPermutationExtend using (Emb; extend; ext-ι)

-- the two halves of a unique concatenation are disjoint
disjoint : ∀ {n} {A B : List (Fin n)} {x} → Unique (A ++ B) → x ∈ A → x ∈ B → ⊥
disjoint {A = y ∷ A} {B} (y∉ ∷ u) (here e)  xB = All.lookup y∉ (∈-++⁺ʳ A xB) (sym e)
disjoint {A = y ∷ A} {B} (y∉ ∷ u) (there xA) xB = disjoint u xA xB

module _ {n : ℕ} {X : Set} (A B : List (Fin n)) (u : Unique (A ++ B)) (val : Fin n → X)
         (val-inj : ∀ {x y} → x ∈ A ++ B → y ∈ A ++ B → val x ≡ val y → x ≡ y)
         (p : SPerm (Fin (length A + length B))) where

  private
    ρ : Fin n → Fin n
    ρ = Inverse.to (π (extend (garnirEmb A B u) p))

  moved-multiset : ∀ (i : Fin (length A)) (j : Fin (length B)) →
    Inverse.to (π p) (i ↑ˡ length B) ≡ length A ↑ʳ j →
    ¬ (map (λ x → val (ρ x)) A ↭ map val A)
  moved-multiset i j mv perm = disjoint u xA xB
    where
    -- val'' (A!i) = val (B!j)
    step : val (ρ (lookup A i)) ≡ val (lookup B j)
    step = cong val (trans (cong ρ (sym (ιAB-left A B i)))
             (trans (ext-ι (garnirEmb A B u) (Inverse.to (π p)) (i ↑ˡ length B))
               (trans (cong (ιAB A B) mv) (ιAB-right A B j))))

    inA : val (ρ (lookup A i)) ∈ map val A
    inA = ∈-resp-↭ perm (∈-map⁺ (λ x → val (ρ x)) (∈-lookup i))

    xB : lookup B j ∈ B
    xB = ∈-lookup j

    xA : lookup B j ∈ A
    xA with ∈-map⁻ val inA
    ... | x , x∈ , e = subst (_∈ A) (val-inj (∈-++⁺ˡ x∈) (∈-++⁺ʳ A xB) (trans (sym e) step)) x∈
      where open import Relation.Binary.PropositionalEquality using (subst)

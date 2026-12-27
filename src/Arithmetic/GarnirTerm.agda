{-# OPTIONS --safe --without-K #-}

-- Garnir terms are smaller in the column reading order.
--
-- Let t be column-standard with a row descent x = (c, i), y = (c+1, i), t y < t x.  Put
--   A = rows ≥ i of column c,   B = rows ≤ i of column c+1      (positions),
--   vA, vB = the entries of t on A, B                          (|A|, |B| distinct entries).
-- A signed permutation r of Fin (|vA| + |vB|) acts on the entries by `extend (garnirEmb vA vB)`
-- (Arithmetic.GarnirEmbedding, Arithmetic.GarnirExtend); the Garnir term is the tableau
-- r · t = act σ t with σ = the extension of r.  If r is increasing on both blocks (a shuffle,
-- r ∈ R₀ |vA| |vB| of Arithmetic.ShuffleTransversalGeneral) and r ≠ id, then
-- colstd (r · t) ≺ t   (`garnir-term-smaller`).
-- Proof: σ fixes the entries outside vA ++ vB and permutes vA ++ vB; a shuffle r ≠ id sends an
-- index of vA into vB (Arithmetic.ShuffleIdentity), so the multiset of entries on A changes
-- (Arithmetic.GarnirMultiset); apply Arithmetic.GarnirPositionsAt.garnir-descent-smaller.
-- Reference: James, LNM 682, Thm 8.4 (straightening); Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirTerm where

open import Data.Fin.Base using (Fin; _<_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Properties using (map-++; map-∘; map-id; map-cong-local)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive; ↭-trans; ↭-sym)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Properties using (lookup-map)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using ()
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_,_)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (++⁺)
import Data.Fin.Permutation as FP

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.TableauBlocks using (sel; sel-sound; sel-unique; cell-inj)
open import Arithmetic.TableauColumnStandardise using (colstd; act; Inj)
open import Arithmetic.GarnirPositionsAt using (garnir-descent-smaller)
open import Arithmetic.GarnirEmbedding using (garnirEmb; ιAB-left; ιAB-right)
open import Arithmetic.GarnirExtend using (extend-fixes; extend-perm)
open import Arithmetic.GarnirMultiset using (disjoint; moved-multiset)
open import Arithmetic.ShuffleIdentity using (shuffle-moves)
open import Arithmetic.ShuffleFactorisation using (Incr)
open import Arithmetic.SignedPermutationAction using (SPerm)
open SPerm
open import Arithmetic.SignedPermutationExtend using (extend)
open import Arithmetic.MonotonePermutation using (perm-inj)

module _ (cs : Shape) where
  open Lex (size cs)
  open Tableaux (cell cs)

  module _ (c : ℕ) (t : Tableau) (cst : ColumnStandard t) (x y : Fin (size cs))
           (cx : col x ≡ c) (cy : col y ≡ suc c) (rxy : row x ≡ row y) (ty<tx : entry t y < entry t x) where

    -- Garnir sets of positions and their entries
    GA GB : List (Fin (size cs))
    GA = sel (λ r → row x ≤? r) cs c
    GB = sel (λ r → r ≤? row x) cs (suc c)

    vA vB : List (Fin (size cs))
    vA = map (entry t) GA
    vB = map (entry t) GB

    private
      disj : ∀ {v} → v ∈ GA → v ∈ GB → ⊥
      disj {v} vA' vB' = contra (trans (sym (sel-sound _ cs c vA' .proj₁)) (sel-sound _ cs (suc c) vB' .proj₁))
        where open import Data.Product.Base using (proj₁)
              contra : c ≡ suc c → ⊥
              contra ()

    positions-unique : Unique (GA ++ GB)
    positions-unique = ++⁺ (sel-unique _ cs c) (sel-unique _ cs (suc c)) (λ { (a , b) → disj a b })

    values-unique : Unique (vA ++ vB)
    values-unique = subst Unique (map-++ (entry t) GA GB)
      (UP.map⁺ (λ {i} {j} e → distinct t i j e) positions-unique)

    -- the action of a signed permutation r of Fin (|vA| + |vB|) on the entries
    σ : SPerm (Fin (length vA + length vB)) → Fin (size cs) → Fin (size cs)
    σ r = Inverse.to (π (extend (garnirEmb vA vB values-unique) r))

    σ-inj : ∀ r → Inj cs (σ r)
    σ-inj r = perm-inj (π (extend (garnirEmb vA vB values-unique) r))

    -- the Garnir term r · t
    garnir-term : SPerm (Fin (length vA + length vB)) → Tableau
    garnir-term r = act cs (σ r) (σ-inj r) t

    garnir-term-smaller : ∀ (r : SPerm (Fin (length vA + length vB))) →
      Incr (length vA) (Inverse.to (π r)) → ¬ (∀ z → Inverse.to (π r) z ≡ z) →
      colstd cs (garnir-term r) ≺T t
    garnir-term-smaller r incr nid =
      garnir-descent-smaller cs c t (garnir-term r) cst x y cx cy rxy ty<tx agree ex ne
      where
      t'' = garnir-term r

      entry'' : ∀ p → entry t'' p ≡ σ r (entry t p)
      entry'' p = lookup-map p (σ r) (word t)

      agree : ∀ {p} → p ∉ GA ++ GB → entry t'' p ≡ entry t p
      agree {p} p∉ = trans (entry'' p) (extend-fixes vA vB values-unique r out)
        where
        out : entry t p ∉ vA ++ vB
        out m with ∈-map⁻ (entry t) (subst (entry t p ∈_) (sym (map-++ (entry t) GA GB)) m)
        ... | q , q∈ , e = p∉ (subst (_∈ GA ++ GB) (sym (distinct t p q e)) q∈)

      ex : map (entry t'') (GA ++ GB) ↭ map (entry t) (GA ++ GB)
      ex = ↭-trans (↭-reflexive (map-cong-local (All.tabulate (λ {q} _ → entry'' q))))
             (↭-trans (↭-reflexive (map-∘ (GA ++ GB)))
               (↭-trans (↭-reflexive (cong (map (σ r)) (map-++ (entry t) GA GB)))
                 (↭-trans (extend-perm vA vB values-unique r)
                   (↭-reflexive (sym (map-++ (entry t) GA GB))))))
        where open import Data.List.Properties using (map-∘)

      ne : ¬ (map (entry t'') GA ↭ map (entry t) GA)
      ne perm with shuffle-moves (length vA) (length vB) (π r) incr nid
      ... | i , j , mv = moved-multiset vA vB values-unique (λ z → z) (λ _ _ e → e) r i j mv
             (↭-trans (↭-reflexive eq) (↭-trans perm (↭-reflexive (sym (map-id vA)))))
        where
        eq : map (λ z → σ r z) vA ≡ map (entry t'') GA
        eq = trans (sym (map-∘ GA)) (map-cong-local (All.tabulate (λ {q} _ → sym (entry'' q))))
          where open import Data.List.Properties using (map-∘)

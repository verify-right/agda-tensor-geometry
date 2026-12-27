{-# OPTIONS --safe --without-K #-}

-- Column-standardising a tableau whose first changed column has an entry replaced by a
-- smaller one gives a smaller tableau in the reading order of Arithmetic.ColumnReadOrder.
--
-- This is the combinatorial half of the Garnir step (James, LNM 682, Thm 8.4;
-- Fulton, Young Tableaux, §7.4).  For a word w of a shape cs, `FirstChange cs w w''` says:
-- the column blocks of w'' agree with those of w as multisets up to some column, and in the
-- first column where they differ, the multiset of w'' is that of w with one entry x replaced
-- by a smaller entry y.  Then
--
--   colstdW-smaller : colstdW cs w'' <V colstdW cs w.
--
-- The proof compares the descending sorted blocks as lists of numbers
-- (Arithmetic.SortedListLexSmaller.replace-smaller-↭) and lifts the comparison to the
-- word order, which is lexicographic over the blocks.

module Arithmetic.ColumnStandardiseSmaller where

open import Data.Fin.Base using (Fin; toℕ; _<_; _≤_)
open import Data.Fin.Properties using (toℕ-injective)
import Data.List.Base as L
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base using (ℕ; _+_) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop; lookup; toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Data.Vec.Base as V

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.SortedListLexSmaller using (_<L_; here; there; sort; replace-smaller-↭; sort-↭)
import Arithmetic.SortedListLexSmaller as SL
open import Arithmetic.TableauColumnStandardise

module _ {n : ℕ} where
  open Lex n
  open Sort {n}

  -- numbers of a vector
  ν : ∀ {m} → Vec (Fin n) m → L.List ℕ
  ν v = L.map toℕ (toList v)

  ν-ins : ∀ {m} {S : Vec (Fin n) m} v → ν (ins v S) ≡ SL.ins (toℕ v) (ν S)
  ν-insAux : ∀ {m} {S : Vec (Fin n) m} v s → (d : Dec (s ≤ v)) → ν (insAux v s S d) ≡ SL.insAux (toℕ v) (toℕ s) (ν S) d

  ν-ins {S = []} v = refl
  ν-ins {S = s ∷ S} v = ν-insAux v s (Data.Fin.Properties._≤?_ s v)
    where import Data.Fin.Properties

  ν-insAux v s (yes _) = refl
  ν-insAux {S = S} v s (no _) = cong (toℕ s L.∷_) (ν-ins {S = S} v)

  ν-sortV : ∀ {m} (xs : Vec (Fin n) m) → ν (sortV xs) ≡ sort (ν xs)
  ν-sortV [] = refl
  ν-sortV (x ∷ xs) = trans (ν-ins {S = sortV xs} x) (cong (SL.ins (toℕ x)) (ν-sortV xs))

  ν-inj : ∀ {m} {a b : Vec (Fin n) m} → ν a ≡ ν b → a ≡ b
  ν-inj {a = []} {[]} _ = refl
  ν-inj {a = x ∷ a} {y ∷ b} e = cong₂ _∷_ (toℕ-injective (head-eq e)) (ν-inj (tail-eq e))
    where
      open import Data.List.Properties using (∷-injective)
      open import Relation.Binary.PropositionalEquality using (cong₂)
      head-eq = λ e → Data.Product.Base.proj₁ (∷-injective e)
      tail-eq = λ e → Data.Product.Base.proj₂ (∷-injective e)

  <L-inv : ∀ {x y xs ys} → (x ∷ xs) <L (y ∷ ys) → x <ℕ y ⊎ (x ≡ y × xs <L ys)
  <L-inv (here p) = inj₁ p
  <L-inv (there p) = inj₂ (refl , p)

  <L⇒<V : ∀ {m} {a b : Vec (Fin n) m} → ν a <L ν b → a <V b
  <L⇒<V {a = x ∷ a} {y ∷ b} p with <L-inv p
  ... | inj₁ x<y = inj₁ x<y
  ... | inj₂ (e , q) = inj₂ (toℕ-injective e , <L⇒<V q)

  <V-++ʳ : ∀ {h k} (a : Vec (Fin n) h) {r r' : Vec (Fin n) k} → r <V r' → (a ++ r) <V (a ++ r')
  <V-++ʳ [] p = p
  <V-++ʳ (x ∷ a) p = inj₂ (refl , <V-++ʳ a p)

  <V-++ˡ : ∀ {h k} {a a' : Vec (Fin n) h} (r r' : Vec (Fin n) k) → a <V a' → (a ++ r) <V (a' ++ r')
  <V-++ˡ {a = []} {[]} r r' ()
  <V-++ˡ {a = x ∷ a} {y ∷ a'} r r' (inj₁ x<y) = inj₁ x<y
  <V-++ˡ {a = x ∷ a} {y ∷ a'} r r' (inj₂ (e , p)) = inj₂ (e , <V-++ˡ r r' p)

  -- The first column in which w'' differs from w: the multiset of w'' is that of w with
  -- one entry x replaced by a smaller y; the columns before it are rearrangements.
  Replaced : ∀ {h} → Vec (Fin n) h → Vec (Fin n) h → Set
  Replaced a a'' = Σ (Fin n) λ x → Σ (Fin n) λ y → Σ (L.List (Fin n)) λ C →
    y < x × toList a ↭ (x ∷ C) × toList a'' ↭ (y ∷ C)

  FirstChange : (cs : Shape) → Vec (Fin n) (size cs) → Vec (Fin n) (size cs) → Set
  FirstChange [] _ _ = Data.Empty.⊥
    where import Data.Empty
  FirstChange (h ∷ cs) w w'' =
    (toList (take h w'') ↭ toList (take h w) × FirstChange cs (drop h w) (drop h w''))
    ⊎ Replaced (take h w) (take h w'')

  colstdW-smaller : ∀ cs {w w''} → FirstChange cs w w'' → colstdW cs w'' <V colstdW cs w
  colstdW-smaller [] ()
  colstdW-smaller (h ∷ cs) {w} {w''} (inj₁ (p , rest)) =
    subst (λ a → (a ++ colstdW cs (drop h w'')) <V (sortV (take h w) ++ colstdW cs (drop h w)))
          (sym same) (<V-++ʳ (sortV (take h w)) (colstdW-smaller cs rest))
    where
      same : sortV (take h w'') ≡ sortV (take h w)
      same = ν-inj (trans (ν-sortV (take h w''))
               (trans (sort-↭ (map⁺ toℕ p)) (sym (ν-sortV (take h w)))))
  colstdW-smaller (h ∷ cs) {w} {w''} (inj₂ (x , y , C , y<x , pa , pa'')) =
    <V-++ˡ _ _ (<L⇒<V (subst₂ _<L_ (sym (ν-sortV (take h w''))) (sym (ν-sortV (take h w)))
      (replace-smaller-↭ (map⁺ toℕ pa) (map⁺ toℕ pa'') y<x)))
    where open import Relation.Binary.PropositionalEquality using (subst₂)

------------------------------------------------------------------------
-- Tableaux

module _ (cs : Shape) where
  open Lex (size cs)
  open Tableaux (cell cs)

  -- (1c) If t is column-standard in the sense that colstd fixes it, and t'' is obtained from t
  -- by moving a smaller entry into the first changed column, then colstd t'' ≺ t.
  garnir-terms-smaller : (t t'' : Tableau) → colstdW cs (word t) ≡ word t →
    FirstChange cs (word t) (word t'') → colstd cs t'' ≺T t
  garnir-terms-smaller t t'' fixed fc = subst (word (colstd cs t'') <V_) fixed (colstdW-smaller cs fc)

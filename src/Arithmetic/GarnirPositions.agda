{-# OPTIONS --safe --without-K #-}

-- Garnir geometry, block level: the first changed column of a Garnir exchange.
--
-- Let t be column-standard with first row descent x = (c, i), y = (c+1, i), so t y < t x.
-- A = the cells of column c in rows ≥ i, B = the cells of column c+1 in rows ≤ i.  Column
-- standardness gives  b ≤ t y < t x ≤ a  for the entries b on B and a on A.  Let t'' be t
-- with the entries on A ∪ B rearranged.  Write vA, vB for the entries of t on A, B and
-- vA'', vB'' for those of t'', so vA'' ++ vB'' ↭ vA ++ vB.
--
-- * G1 (`ChangeAt`): the cells of A ∪ B lie in columns c and c+1, so for the columns before
--   c the blocks of t'' are permutations of those of t.
-- * G0+G2 (`garnir-replaced`): in column c, the block of t is vA ++ R and that of t'' is
--   vA'' ++ R (R: rows above i, untouched).  If the multiset of entries on A changes,
--   Arithmetic.MultisetDifference gives vA ↭ K ++ X, vA'' ↭ K ++ Y with X ⊆ vA, Y ⊆ vB.
-- * G3: every entry of Y lies in vB, hence is below every entry of X ⊆ vA.
--
-- Hence `ReplacedMany`, so `FirstChangeMany`, so colstd t'' ≺T t
-- (Arithmetic.ColumnStandardiseSmallerMany).

module Arithmetic.GarnirPositions where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; _<_)
open import Data.Fin.Properties using (_≟_)
import Data.List.Base as L
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-reflexive; trans; refl)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (∈-resp-↭; shifts; ++⁺ʳ; ++-comm)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂; _⊎_)
open import Data.Vec.Base using (Vec; take; drop; toList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary.Negation.Core using (¬_)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.ColumnStandardiseSmallerMany using (ReplacedMany; FirstChangeMany; len-eq)
import Arithmetic.MultisetDifference as MD

private
  Unique-++ˡ : ∀ {A : Set} {xs ys : L.List A} → Unique (xs ++ ys) → Unique xs
  Unique-++ˡ {xs = []} _ = []
  Unique-++ˡ {xs = x ∷ xs} (h ∷ u) = AllP.++⁻ˡ xs h ∷ Unique-++ˡ u

  reassoc : ∀ {A : Set} (K X R : L.List A) → (K ++ X) ++ R ↭ X ++ K ++ R
  reassoc K X R = trans (↭-reflexive (++-assoc K X R)) (shifts K X)

module _ {n : ℕ} where
  open Lex n
  private module MDn = MD (_≟_ {n})

  ----------------------------------------------------------------------
  -- G0 + G2 + G3 in the first changed column

  -- vA, vA'' : entries on A in t, t''; vB, vB'' : entries on B; R : untouched entries of the
  -- column.  Entries on B are below entries on A.  The multiset on A changes.
  finish : ∀ {h} (a a'' : Vec (Fin n) h) (vA vA'' vB vB'' R : L.List (Fin n)) →
    toList a ↭ vA ++ R → toList a'' ↭ vA'' ++ R → vA'' ++ vB'' ↭ vA ++ vB →
    (∀ {b x} → b ∈ vB → x ∈ vA → b < x) → ¬ (vA'' ↭ vA) → MDn.Diff vA vA'' →
    ReplacedMany a a''
  finish a a'' vA vA'' vB vB'' R pa pa'' ex sep ne (K , X , Y , e1 , e2 , Yn) =
    go X Y e1 e2 Yn (len-eq a a'' X Y (K ++ R) (pa' X e1) (pa''' Y e2))
    where
      pa' : ∀ X → vA ↭ K ++ X → toList a ↭ X ++ K ++ R
      pa' X e1 = trans pa (trans (++⁺ʳ R e1) (reassoc K X R))
      pa''' : ∀ Y → vA'' ↭ K ++ Y → toList a'' ↭ Y ++ K ++ R
      pa''' Y e2 = trans pa'' (trans (++⁺ʳ R e2) (reassoc K Y R))

      go : ∀ (X Y : L.List (Fin n)) → vA ↭ K ++ X → vA'' ↭ K ++ Y → All (_∉ vA) Y →
        L.length Y ≡ L.length X → ReplacedMany a a''
      go [] [] e1 e2 _ _ =
        ⊥-elim (ne (trans e2 (↭-sym e1)))
      go [] (_ ∷ _) _ _ _ ()
      go (_ ∷ _) [] _ _ _ ()
      go (x ∷ X) (y ∷ Y) e1 e2 Yn _ =
        x , y , X , Y , K ++ R , sepXY (x ∷ X) (y ∷ Y) e1 e2 Yn , pa' (x ∷ X) e1 , pa''' (y ∷ Y) e2
        where
          sepXY : ∀ X Y → vA ↭ K ++ X → vA'' ↭ K ++ Y → All (_∉ vA) Y → All (λ b → All (b <_) X) Y
          sepXY X Y e1 e2 Yn = All.tabulate λ {b} b∈Y →
            All.tabulate λ {a} a∈X → sep (inB b∈Y) (∈-resp-↭ (↭-sym e1) (∈-++⁺ʳ K a∈X))
            where
              inB : ∀ {b} → b ∈ Y → b ∈ vB
              inB {b} b∈Y = from-union (∈-++⁻ vA (∈-resp-↭ ex (∈-++⁺ˡ (∈-resp-↭ (↭-sym e2) (∈-++⁺ʳ K b∈Y)))))
                where
                  from-union : b ∈ vA ⊎ b ∈ vB → b ∈ vB
                  from-union (inj₁ b∈A) = ⊥-elim (All.lookup Yn b∈Y b∈A)
                  from-union (inj₂ b∈B) = b∈B

  garnir-replaced : ∀ {h} (a a'' : Vec (Fin n) h) (vA vA'' vB vB'' R : L.List (Fin n)) →
    toList a ↭ vA ++ R → toList a'' ↭ vA'' ++ R → vA'' ++ vB'' ↭ vA ++ vB →
    Unique (vA ++ vB) → (∀ {b x} → b ∈ vB → x ∈ vA → b < x) → ¬ (vA'' ↭ vA) →
    ReplacedMany a a''
  garnir-replaced a a'' vA vA'' vB vB'' R pa pa'' ex u sep ne =
    finish a a'' vA vA'' vB vB'' R pa pa'' ex sep ne
      (MDn.diff vA vA'' (Unique-++ˡ u) (Unique-++ˡ (MDn.Unique-↭ (↭-sym ex) u)))


  ----------------------------------------------------------------------
  -- G1: the first changed column is column c

  -- The data of a Garnir exchange in one column block (see the header).
  record GarnirBlock {h : ℕ} (a a'' : Vec (Fin n) h) : Set where
    field
      vA vA'' vB vB'' R : L.List (Fin n)
      block-t   : toList a ↭ vA ++ R
      block-t'' : toList a'' ↭ vA'' ++ R
      exchange  : vA'' ++ vB'' ↭ vA ++ vB
      distinct  : Unique (vA ++ vB)
      separated : ∀ {b x} → b ∈ vB → x ∈ vA → b < x
      changed   : ¬ (vA'' ↭ vA)

  -- Blocks before column c are permuted; column c carries the Garnir exchange.
  GarnirAt : ℕ → (cs : Shape) → Vec (Fin n) (size cs) → Vec (Fin n) (size cs) → Set
  GarnirAt c L.[] w w'' = ⊥
  GarnirAt zero (h L.∷ cs) w w'' = GarnirBlock (take h w) (take h w'')
  GarnirAt (suc c) (h L.∷ cs) w w'' =
    toList (take h w'') ↭ toList (take h w) × GarnirAt c cs (drop h w) (drop h w'')

  garnirAt⇒firstChange : ∀ c cs {w w''} → GarnirAt c cs w w'' → FirstChangeMany cs w w''
  garnirAt⇒firstChange c L.[] ()
  garnirAt⇒firstChange zero (h L.∷ cs) g = inj₂ (garnir-replaced _ _ vA vA'' vB vB'' R
    block-t block-t'' exchange distinct separated changed)
    where open GarnirBlock g
  garnirAt⇒firstChange (suc c) (h L.∷ cs) (p , g) = inj₁ (p , garnirAt⇒firstChange c cs g)

open import Arithmetic.ColumnStandardiseSmallerMany using (garnir-terms-smaller-full)
open import Arithmetic.TableauColumnStandardise using (colstd)

module _ (cs : Shape) where
  open Lex (size cs)
  open Tableaux (cell cs)

  -- Garnir exchange in column c of a column-standard t: colstd t'' ≺T t.
  garnir-colstd-smaller : ∀ c (t t'' : Tableau) → ColumnStandard t →
    GarnirAt c cs (word t) (word t'') → colstd cs t'' ≺T t
  garnir-colstd-smaller c t t'' cst g = garnir-terms-smaller-full cs t t'' cst (garnirAt⇒firstChange c cs g)

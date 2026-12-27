{-# OPTIONS --safe --without-K #-}

-- Several moved entries: column-standardisation of a tableau whose first changed column
-- has k entries replaced by smaller ones.
--
-- Arithmetic.ColumnStandardiseSmaller treats one replaced entry.  Here a column loses a
-- nonempty list X of entries and gains a list Y of the same length, every entry of Y below
-- every entry of X.  The sorted column is then lexicographically smaller
-- (`many-smaller`): replace the entries one at a time, each replacement decreases the
-- sorted list (Arithmetic.SortedListLexSmaller.replace-smaller), and `_<L_` is transitive.
--
--   many-smaller    : Y << X → y < x → sort (y ∷ Y ++ C) <L sort (x ∷ X ++ C)
--   colstdW-smaller-many : FirstChangeMany cs w w'' → colstdW cs w'' <V colstdW cs w
--
-- The Garnir geometry (James, LNM 682, Thm 8.4) supplies Y and X: Y consists of entries of B,
-- X of entries of A, and every entry of B is below every entry of A.

module Arithmetic.ColumnStandardiseSmallerMany where

open import Data.Fin.Base using (Fin; toℕ; _<_)
open import Data.Fin.Properties using (toℕ-injective)
import Data.List.Base as L
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.List.Properties using (length-++; length-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap)
  renaming (refl to ↭-refl; trans to ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺; ↭-length)
open import Data.Nat.Base using (ℕ; _+_) renaming (_<_ to _<ℕ_)
open import Data.Nat.Properties using (+-cancelʳ-≡)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; take; drop; toList)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Lex; module Tableaux)
open import Arithmetic.SortedListLexSmaller using (_<L_; sort; replace-smaller; sort-↭; <L-trans)
open import Arithmetic.TableauColumnStandardise
open import Arithmetic.ColumnStandardiseSmaller using (ν; ν-sortV; ν-inj; <L⇒<V; <V-++ʳ; <V-++ˡ)

------------------------------------------------------------------------
-- Lists of numbers

-- pointwise smaller, same length
data _<<_ : L.List ℕ → L.List ℕ → Set where
  []  : [] << []
  _∷_ : ∀ {y x Y X} → y <ℕ x → Y << X → (y ∷ Y) << (x ∷ X)

tl<< : ∀ {y x Y X} → (y ∷ Y) << (x ∷ X) → Y << X
tl<< (_ ∷ p) = p

private
  move : ∀ (y : ℕ) Y C → y ∷ (Y ++ C) ↭ Y ++ y ∷ C
  move y [] C = ↭-refl
  move y (a ∷ Y) C = ↭-trans (swap y a ↭-refl) (prep a (move y Y C))

many-smaller : ∀ y x Y X C → y <ℕ x → Y << X → sort (y ∷ Y ++ C) <L sort (x ∷ X ++ C)
many-smaller y x [] [] C y<x [] = replace-smaller C y<x
many-smaller y x (y' ∷ Y) (x' ∷ X) C y<x (y'<x' ∷ p) =
  <L-trans step2 (replace-smaller (x' ∷ X ++ C) y<x)
  where
    step2 : sort (y ∷ y' ∷ Y ++ C) <L sort (y ∷ x' ∷ X ++ C)
    step2 = subst₂ _<L_ (sym (sort-↭ (move y (y' ∷ Y) C))) (sym (sort-↭ (move y (x' ∷ X) C)))
              (many-smaller y' x' Y X (y ∷ C) y'<x' p)

------------------------------------------------------------------------
-- Separated lists of equal length are pointwise smaller

module _ {n : ℕ} where
  open Lex n
  open Sort {n}

  sep⇒<< : ∀ (Y X : L.List (Fin n)) → All (λ b → All (b <_) X) Y → L.length Y ≡ L.length X →
    L.map toℕ Y << L.map toℕ X
  sep⇒<< [] [] _ _ = []
  sep⇒<< [] (_ ∷ _) _ ()
  sep⇒<< (_ ∷ _) [] _ ()
  sep⇒<< (y ∷ Y) (x ∷ X) ((y<x ∷ _) ∷ sep) e =
    y<x ∷ sep⇒<< Y X (All.map (λ { (_ ∷ r) → r }) sep) (Data.Nat.Properties.suc-injective e)
    where import Data.Nat.Properties

  -- Y gained, X lost, R kept: the multiset of a'' is that of a with the nonempty X replaced
  -- by Y, every entry of Y below every entry of X.
  ReplacedMany : ∀ {h} → Vec (Fin n) h → Vec (Fin n) h → Set
  ReplacedMany a a'' = Σ (Fin n) λ x → Σ (Fin n) λ y → Σ (L.List (Fin n)) λ X → Σ (L.List (Fin n)) λ Y →
    Σ (L.List (Fin n)) λ R →
      All (λ b → All (b <_) (x ∷ X)) (y ∷ Y) × toList a ↭ ((x ∷ X) ++ R) × toList a'' ↭ ((y ∷ Y) ++ R)

  FirstChangeMany : (cs : Shape) → Vec (Fin n) (size cs) → Vec (Fin n) (size cs) → Set
  FirstChangeMany L.[] _ _ = Data.Empty.⊥
    where import Data.Empty
  FirstChangeMany (h L.∷ cs) w w'' =
    (toList (take h w'') ↭ toList (take h w) × FirstChangeMany cs (drop h w) (drop h w''))
    ⊎ ReplacedMany (take h w) (take h w'')

  -- X and Y have equal length because the blocks a and a'' do
  len-eq : ∀ {h} (a b : Vec (Fin n) h) (X Y R : L.List (Fin n)) →
    toList a ↭ (X ++ R) → toList b ↭ (Y ++ R) → L.length Y ≡ L.length X
  len-eq a b X Y R pa pb = +-cancelʳ-≡ (L.length R) (L.length Y) (L.length X)
    (trans (sym (length-++ Y))
      (trans (sym (↭-length pb))
        (trans (trans (length-toList b) (sym (length-toList a)))
          (trans (↭-length pa) (length-++ X)))))
    where
      open import Data.Nat.Properties using (+-cancelʳ-≡)
      open import Data.Vec.Properties using (length-toList)

  replaced-many-smaller : ∀ {h} (a a'' : Vec (Fin n) h) → ReplacedMany a a'' → sortV a'' <V sortV a
  replaced-many-smaller a a'' (x , y , X , Y , R , sep , pa , pa'') =
    <L⇒<V (subst₂ _<L_ (sym (ν-sortV a'')) (sym (ν-sortV a))
      (subst₂ _<L_ (sym (sort-↭ pu)) (sym (sort-↭ pv))
        (many-smaller (toℕ y) (toℕ x) (L.map toℕ Y) (L.map toℕ X) (L.map toℕ R)
          y<x (tl<< (sep⇒<< (y ∷ Y) (x ∷ X) sep (len-eq a a'' (x ∷ X) (y ∷ Y) R pa pa''))))))
    where
      open import Data.List.Properties using (map-++)
      pu : ν a'' ↭ (toℕ y ∷ L.map toℕ Y ++ L.map toℕ R)
      pu = subst (ν a'' ↭_) (map-++ toℕ (y ∷ Y) R) (map⁺ toℕ pa'')
      pv : ν a ↭ (toℕ x ∷ L.map toℕ X ++ L.map toℕ R)
      pv = subst (ν a ↭_) (map-++ toℕ (x ∷ X) R) (map⁺ toℕ pa)
      y<x : toℕ y <ℕ toℕ x
      y<x = head-lt sep
        where
          head-lt : ∀ {Y' X'} → All (λ b → All (b <_) (x ∷ X')) (y ∷ Y') → toℕ y <ℕ toℕ x
          head-lt ((y<x' ∷ _) ∷ _) = y<x'

  colstdW-smaller-many : ∀ cs {w w''} → FirstChangeMany cs w w'' → colstdW cs w'' <V colstdW cs w
  colstdW-smaller-many L.[] ()
  colstdW-smaller-many (h L.∷ cs) {w} {w''} (inj₁ (p , rest)) =
    subst (λ a → (a V.++ colstdW cs (drop h w'')) <V (sortV (take h w) V.++ colstdW cs (drop h w)))
          (sym same) (<V-++ʳ (sortV (take h w)) (colstdW-smaller-many cs rest))
    where
      same : sortV (take h w'') ≡ sortV (take h w)
      same = ν-inj (trans (ν-sortV (take h w''))
               (trans (sort-↭ (map⁺ toℕ p)) (sym (ν-sortV (take h w)))))
  colstdW-smaller-many (h L.∷ cs) {w} {w''} (inj₂ r) =
    <V-++ˡ _ _ (replaced-many-smaller (take h w) (take h w'') r)

------------------------------------------------------------------------
-- Tableaux

open import Arithmetic.ColumnStandardFixed using (colstd-fixes)

module _ (cs : Shape) where
  open Lex (size cs)
  open Tableaux (cell cs)

  -- A column-standard t and a rearrangement t'' that, in the first changed column, trades
  -- entries X for entries Y strictly below them: colstd t'' ≺ t.
  garnir-terms-smaller-full : (t t'' : Tableau) → ColumnStandard t →
    FirstChangeMany cs (word t) (word t'') → colstd cs t'' ≺T t
  garnir-terms-smaller-full t t'' cst fc =
    subst (word (colstd cs t'') <V_) (colstd-fixes cs t cst) (colstdW-smaller-many cs fc)

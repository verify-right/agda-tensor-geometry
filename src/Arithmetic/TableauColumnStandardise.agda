{-# OPTIONS --safe --without-K #-}

-- Column-standardisation of tableaux.
--
-- A tableau is the word of its entries in reading order (Arithmetic.ColumnReadOrder): the
-- columns left to right, each bottom up.  Entries of a column-standard tableau increase down
-- the column, so they decrease along the reading order of the column.  `colstd` sorts each
-- column block of the word into descending order by insertion sort.
--
--   colstd-ColumnStandard : ColumnStandard (colstd t)
--   colstd-rearranges     : each column block of colstd t is a permutation of that of t
--   act                   : an injective renaming f of entries acts on the word (r · t)
--
-- Insertion sort is used because it preserves duplicate-freeness and sortedness by short
-- structural inductions (`unique-sortV`, `sorted-sortV`).

module Arithmetic.TableauColumnStandardise where

open import Data.Fin.Base using (Fin; zero; suc; toℕ; _≤_; _<_) renaming (splitAt to splitAt-F)
open import Data.Fin.Properties using (_≤?_; ≤-trans; ≤∧≢⇒<; toℕ-injective)
import Data.List.Base as L
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; _+_; _∸_; s≤s) renaming (suc to sucℕ; _<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties using (∸-monoʳ-≤; ≰⇒>; <⇒≤; suc-injective; _<?_; ≤⇒≯; ≮⇒≥) renaming (<-irrefl to <ℕ-irrefl)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; map₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Sum.Properties using (inj₁-injective)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop; lookup; map; toList)
open import Data.Vec.Properties using (take++drop≡id; tabulate∘lookup; lookup-splitAt; lookup-map)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
import Data.Vec.Relation.Unary.All as All
import Data.Vec.Relation.Unary.All.Properties as AllP
open import Data.Vec.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.Vec.Relation.Unary.AllPairs.Properties as APP
open import Data.Vec.Relation.Unary.Unique.Propositional using (Unique)
import Data.Vec.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; ↭-trans; ↭-sym)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
import Arithmetic.ColumnReadOrder

------------------------------------------------------------------------
-- Insertion sort into descending order

module Sort {n : ℕ} where

  ins : ∀ {m} → Fin n → Vec (Fin n) m → Vec (Fin n) (sucℕ m)
  insAux : ∀ {m} (v s : Fin n) → Vec (Fin n) m → Dec (s ≤ v) → Vec (Fin n) (sucℕ (sucℕ m))

  ins v [] = v ∷ []
  ins v (s ∷ S) = insAux v s S (s ≤? v)

  insAux v s S (yes _) = v ∷ s ∷ S
  insAux v s S (no _)  = s ∷ ins v S

  sortV : ∀ {m} → Vec (Fin n) m → Vec (Fin n) m
  sortV [] = []
  sortV (x ∷ xs) = ins x (sortV xs)

  -- membership-style invariants: a predicate on all entries survives sorting
  all-ins : ∀ {m} {P : Fin n → Set} {S : Vec (Fin n) m} v → P v → All P S → All P (ins v S)
  all-insAux : ∀ {m} {P : Fin n → Set} {S : Vec (Fin n) m} v s → P v → P s → All P S →
    (d : Dec (s ≤ v)) → All P (insAux v s S d)

  all-ins {S = []} v pv _ = pv ∷ []
  all-ins {S = s ∷ S} v pv (ps ∷ pS) = all-insAux v s pv ps pS (s ≤? v)

  all-insAux v s pv ps pS (yes _) = pv ∷ ps ∷ pS
  all-insAux v s pv ps pS (no _)  = ps ∷ all-ins v pv pS

  all-sortV : ∀ {m} {P : Fin n → Set} {xs : Vec (Fin n) m} → All P xs → All P (sortV xs)
  all-sortV [] = []
  all-sortV (p ∷ ps) = all-ins _ p (all-sortV ps)

  -- sortedness: later entries are ≤ earlier ones
  Sorted : ∀ {m} → Vec (Fin n) m → Set
  Sorted = AllPairs (λ x y → y ≤ x)

  sorted-ins : ∀ {m} {S : Vec (Fin n) m} v → Sorted S → Sorted (ins v S)
  sorted-insAux : ∀ {m} {S : Vec (Fin n) m} v s → All (λ y → y ≤ s) S → Sorted S →
    (d : Dec (s ≤ v)) → Sorted (insAux v s S d)

  sorted-ins {S = []} v _ = [] ∷ []
  sorted-ins {S = s ∷ S} v (hs ∷ ss) = sorted-insAux v s hs ss (s ≤? v)

  sorted-insAux v s hs ss (yes s≤v) = (s≤v ∷ All.map (λ y≤s → ≤-trans y≤s s≤v) hs) ∷ (hs ∷ ss)
  sorted-insAux v s hs ss (no ¬s≤v) =
    all-ins v (<⇒≤ (≰⇒> ¬s≤v)) hs ∷ sorted-ins v ss

  sorted-sortV : ∀ {m} (xs : Vec (Fin n) m) → Sorted (sortV xs)
  sorted-sortV [] = []
  sorted-sortV (x ∷ xs) = sorted-ins x (sorted-sortV xs)

  -- duplicate-freeness
  unique-ins : ∀ {m} {S : Vec (Fin n) m} v → All (v ≢_) S → Unique S → Unique (ins v S)
  unique-insAux : ∀ {m} {S : Vec (Fin n) m} v s → All (v ≢_) (s ∷ S) → All (s ≢_) S → Unique S →
    (d : Dec (s ≤ v)) → Unique (insAux v s S d)

  unique-ins {S = []} v _ _ = [] ∷ []
  unique-ins {S = s ∷ S} v hv (hs ∷ us) = unique-insAux v s hv hs us (s ≤? v)

  unique-insAux v s hv hs us (yes _) = hv ∷ (hs ∷ us)
  unique-insAux v s (v≢s ∷ hv) hs us (no _) =
    all-ins v (λ s≡v → v≢s (sym s≡v)) hs ∷ unique-ins v hv us

  unique-sortV : ∀ {m} {xs : Vec (Fin n) m} → Unique xs → Unique (sortV xs)
  unique-sortV [] = []
  unique-sortV (hx ∷ ux) = unique-ins _ (all-sortV hx) (unique-sortV ux)

  -- sorting permutes the entries
  ins-↭ : ∀ {m} {S : Vec (Fin n) m} v → toList (ins v S) ↭ v L.∷ toList S
  insAux-↭ : ∀ {m} {S : Vec (Fin n) m} v s → (d : Dec (s ≤ v)) →
    toList (insAux v s S d) ↭ v L.∷ s L.∷ toList S

  ins-↭ {S = []} v = refl
  ins-↭ {S = s ∷ S} v = insAux-↭ v s (s ≤? v)

  insAux-↭ v s (yes _) = refl
  insAux-↭ v s (no _) = ↭-trans (prep s (ins-↭ v)) (swap s v refl)

  sortV-↭ : ∀ {m} (xs : Vec (Fin n) m) → toList (sortV xs) ↭ toList xs
  sortV-↭ [] = refl
  sortV-↭ (x ∷ xs) = ↭-trans (ins-↭ x) (prep x (sortV-↭ xs))

------------------------------------------------------------------------
-- Sorting every column block of a word

module _ {n : ℕ} where
  open Sort {n}

  colstdW : (cs : Shape) → Vec (Fin n) (size cs) → Vec (Fin n) (size cs)
  colstdW [] w = w
  colstdW (h ∷ cs) w = sortV (take h w) ++ colstdW cs (drop h w)

  all-colstdW : ∀ {P : Fin n → Set} cs {w} → All P w → All P (colstdW cs w)
  all-colstdW [] pw = pw
  all-colstdW {P} (h ∷ cs) {w} pw =
    AllP.++⁺ (all-sortV (AllP.++ˡ⁻ (take h w) pw'))
             (all-colstdW cs (AllP.++ʳ⁻ (take h w) pw'))
    where pw' : All P (take h w ++ drop h w)
          pw' = subst (All P) (sym (take++drop≡id h w)) pw

  -- the first of a ++ b is unrelated to the second, as All of All
  cross : ∀ {m k} (a : Vec (Fin n) m) {b : Vec (Fin n) k} →
    Unique (a ++ b) → All (λ x → All (x ≢_) b) a
  cross [] _ = []
  cross (x ∷ a) (hx ∷ u) = AllP.++ʳ⁻ a hx ∷ cross a u

  unique-colstdW : ∀ cs {w} → Unique w → Unique (colstdW cs w)
  unique-colstdW [] u = u
  unique-colstdW (h ∷ cs) {w} u =
    APP.++⁺ (unique-sortV (UP.take⁺ h u)) (unique-colstdW cs (UP.drop⁺ h u))
      (All.map (λ {x} hx → all-colstdW cs hx) (all-sortV (cross (take h w) u')))
    where u' : Unique (take h w ++ drop h w)
          u' = subst Unique (sym (take++drop≡id h w)) u

------------------------------------------------------------------------
-- Column-standardness of the sorted word

module _ {n : ℕ} where
  open Sort {n}

  -- entries increase down every column (rows grow downward, the word reads bottom up)
  ColStdW : (cs : Shape) → Vec (Fin n) (size cs) → Set
  ColStdW cs w = ∀ i j → proj₁ (cell cs i) ≡ proj₁ (cell cs j) →
    proj₂ (cell cs i) <ℕ proj₂ (cell cs j) → lookup w i < lookup w j

  sorted-lookup : ∀ {m} {S : Vec (Fin n) m} → Sorted S → ∀ i j → toℕ i <ℕ toℕ j → lookup S j ≤ lookup S i
  sorted-lookup (px ∷ ps) zero (suc j) _ = AllP.lookup⁺ px j
  sorted-lookup (px ∷ ps) (suc i) (suc j) (s≤s i<j) = sorted-lookup ps i j i<j

  -- smaller row = larger reading index within a block
  row-lt : ∀ h (k k' : Fin h) → (h ∸ sucℕ (toℕ k)) <ℕ (h ∸ sucℕ (toℕ k')) → toℕ k' <ℕ toℕ k
  row-lt h k k' lt with toℕ k' <? toℕ k
  ... | yes p = p
  ... | no ¬p = contradiction lt (≤⇒≯ (∸-monoʳ-≤ h (s≤s (≮⇒≥ ¬p))))

  take-++ : ∀ {k} h {a : Vec (Fin n) h} {b : Vec (Fin n) k} → take h (a ++ b) ≡ a
  take-++ zero {[]} = refl
  take-++ (sucℕ h) {x ∷ a} = cong (x ∷_) (take-++ h)

  drop-++ : ∀ {k} h {a : Vec (Fin n) h} {b : Vec (Fin n) k} → drop h (a ++ b) ≡ b
  drop-++ zero {[]} = refl
  drop-++ (sucℕ h) {x ∷ a} = drop-++ h

  colstdW-ColStd : ∀ cs {w} → Unique w → ColStdW cs (colstdW cs w)
  colstdW-ColStd [] u ()
  colstdW-ColStd (h ∷ cs) {w} u i j = go i j
    where
      a : Vec (Fin n) h
      a = sortV (take h w)
      r : Vec (Fin n) (size cs)
      r = colstdW cs (drop h w)
      U : Unique (a ++ r)
      U = unique-colstdW (h ∷ cs) u
      IH : ColStdW cs r
      IH = colstdW-ColStd cs (UP.drop⁺ h u)
      inj : ∀ i j → lookup (a ++ r) i ≡ lookup (a ++ r) j → i ≡ j
      inj = UP.lookup-injective U

      lk-l : ∀ i k → splitAt-F h i ≡ inj₁ k → lookup (a ++ r) i ≡ lookup a k
      lk-l i k e = trans (lookup-splitAt h a r i) (cong [ lookup a , lookup r ]′ e)
      lk-r : ∀ i k → splitAt-F h i ≡ inj₂ k → lookup (a ++ r) i ≡ lookup r k
      lk-r i k e = trans (lookup-splitAt h a r i) (cong [ lookup a , lookup r ]′ e)

      -- both in the sorted block
      left-case : ∀ i j k k' → splitAt-F h i ≡ inj₁ k → splitAt-F h j ≡ inj₁ k' →
        (h ∸ sucℕ (toℕ k)) <ℕ (h ∸ sucℕ (toℕ k')) → lookup a k < lookup a k'
      left-case i j k k' ei ej lt = ≤∧≢⇒< (sorted-lookup (sorted-sortV (take h w)) k' k (row-lt h k k' lt)) ne
        where
          ne : lookup a k ≢ lookup a k'
          ne eq = <ℕ-irrefl (cong toℕ (sym kk)) (row-lt h k k' lt)
            where
              ij : i ≡ j
              ij = inj i j (trans (lk-l i k ei) (trans eq (sym (lk-l j k' ej))))
              kk : k ≡ k'
              kk = inj₁-injective (trans (sym ei) (trans (cong (splitAt-F h) ij) ej))

      go : ∀ i j → proj₁ (cell (h ∷ cs) i) ≡ proj₁ (cell (h ∷ cs) j) →
           proj₂ (cell (h ∷ cs) i) <ℕ proj₂ (cell (h ∷ cs) j) → lookup (a ++ r) i < lookup (a ++ r) j
      go i j with splitAt-F h i in ei | splitAt-F h j in ej
      ... | inj₁ k | inj₁ k' rewrite lk-l i k ei | lk-l j k' ej = λ _ lt → left-case i j k k' ei ej lt
      ... | inj₁ k | inj₂ k' = λ ()
      ... | inj₂ k | inj₁ k' = λ ()
      ... | inj₂ k | inj₂ k' rewrite lk-r i k ei | lk-r j k' ej = λ ce lt → IH k k' (suc-injective ce) lt

  -- each column block of w' is a rearrangement of the same block of w
  ColRearr : (cs : Shape) → Vec (Fin n) (size cs) → Vec (Fin n) (size cs) → Set
  ColRearr [] _ _ = ⊤
  ColRearr (h ∷ cs) w w' = toList (take h w) ↭ toList (take h w') × ColRearr cs (drop h w) (drop h w')

  colstdW-rearranges : ∀ cs (w : Vec (Fin n) (size cs)) → ColRearr cs w (colstdW cs w)
  colstdW-rearranges [] w = tt
  colstdW-rearranges (h ∷ cs) w =
    subst (λ x → toList (take h w) ↭ toList x) (sym (take-++ h)) (↭-sym (sortV-↭ (take h w))) ,
    subst (ColRearr cs (drop h w)) (sym (drop-++ h)) (colstdW-rearranges cs (drop h w))

------------------------------------------------------------------------
-- Tableaux of a shape

module _ (cs : Shape) where
  open Arithmetic.ColumnReadOrder.Tableaux (cell cs)

  unique-word : (t : Tableau) → Unique (word t)
  unique-word t = subst Unique (tabulate∘lookup (word t)) (UP.tabulate⁺ (λ {i j} eq → distinct t i j eq))

  -- sort every column into descending reading order, i.e. increasing down the column
  colstd : Tableau → Tableau
  colstd t = tableau (colstdW cs (word t)) (UP.lookup-injective (unique-colstdW cs (unique-word t)))

  colstd-ColumnStandard : ∀ t → ColumnStandard (colstd t)
  colstd-ColumnStandard t = colstdW-ColStd cs (unique-word t)

  colstd-rearranges : ∀ t → ColRearr cs (word t) (word (colstd t))
  colstd-rearranges t = colstdW-rearranges cs (word t)

  -- renaming the entries by an injective map f (the action of a permutation of entries)
  Inj : (Fin (size cs) → Fin (size cs)) → Set
  Inj f = ∀ {x y} → f x ≡ f y → x ≡ y

  act : (f : Fin (size cs) → Fin (size cs)) → Inj f → Tableau → Tableau
  act f f-inj t = tableau (map f (word t)) dist
    where
      dist : ∀ i j → lookup (map f (word t)) i ≡ lookup (map f (word t)) j → i ≡ j
      dist i j eq = distinct t i j
        (f-inj {lookup (word t) i} {lookup (word t) j} (trans (sym (lookup-map i f (word t))) (trans eq (lookup-map j f (word t)))))

  -- colstd of a renamed tableau is column-standard and rearranges the renamed word
  colstd-act-ColumnStandard : ∀ f (f-inj : Inj f) (t : Tableau) → ColumnStandard (colstd (act f f-inj t))
  colstd-act-ColumnStandard f f-inj t = colstd-ColumnStandard (act f f-inj t)

  colstd-act-rearranges : ∀ f (f-inj : Inj f) (t : Tableau) → ColRearr cs (map f (word t)) (word (colstd (act f f-inj t)))
  colstd-act-rearranges f f-inj t = colstd-rearranges (act f f-inj t)

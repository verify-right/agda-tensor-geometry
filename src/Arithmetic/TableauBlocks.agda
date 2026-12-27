{-# OPTIONS --safe --without-K #-}

-- Column blocks of a tableau word and the positions of a column.
--
-- A tableau of shape cs is the word of its entries in reading order (Arithmetic.ColumnReadOrder).
-- `blk cs k w` is the block of column k: the entries of w on the k-th column, bottom up.
-- `colPos cs k` lists the reading positions of column k, and `sel P? cs k` those whose row
-- (counted from the top) satisfies a decidable predicate P.
--
--   blk-colPos   : blk cs k w ≡ map (lookup w) (colPos cs k)       -- entries at the positions
--   colPos-split : colPos cs k ↭ sel P? cs k ++ sel (∁? P?) cs k   -- rows with P, rows without
--   sel-sound    : p ∈ sel P? cs k → column p ≡ k and P (row p)
--   colPos-sound : p ∈ colPos cs k → column p ≡ k
--   sel-unique   : Unique (sel P? cs k)
--   cell-inj     : cell cs p ≡ cell cs q → p ≡ q
--
-- These are the position-level facts used by Arithmetic.GarnirPositionsAt.

module Arithmetic.TableauBlocks where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; toℕ; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (toℕ-injective; toℕ<n; ↑ˡ-injective; ↑ʳ-injective; splitAt-↑ˡ; splitAt-↑ʳ; splitAt⁻¹-↑ˡ; splitAt⁻¹-↑ʳ)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; allFin; tabulate; partition)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-filter⁻)
open import Data.List.Properties using (map-∘; map-cong; map-++; map-tabulate; partition-defn)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; ↭-trans; ↭-sym; ↭-refl; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺; shift)
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺; filter⁺)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
open import Data.Nat.Properties using (∸-cancelˡ-≡; suc-injective)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; map₁; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; take; drop; lookup; toList; []; _∷_)
open import Data.Vec.Properties using (lookup-++ˡ; lookup-++ʳ; take++drop≡id)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (does)
open import Level using (Level)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Unary.Properties using (∁?)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell)

private variable ℓ : Level

------------------------------------------------------------------------
-- Blocks and positions

-- the entries of w on column k, in reading order
blk : ∀ {X : Set} (cs : Shape) → ℕ → Vec X (size cs) → List X
blk []       k       w = []
blk (h ∷ cs) zero    w = toList (take h w)
blk (h ∷ cs) (suc k) w = blk cs k (drop h w)

-- the reading positions of column k
colPos : (cs : Shape) → ℕ → List (Fin (size cs))
colPos []       k       = []
colPos (h ∷ cs) zero    = map (_↑ˡ size cs) (allFin h)
colPos (h ∷ cs) (suc k) = map (h ↑ʳ_) (colPos cs k)

-- the positions of column k whose row (from the top) satisfies P
sel : ∀ {P : Pred ℕ ℓ} → Decidable P → (cs : Shape) → ℕ → List (Fin (size cs))
sel P? []       k       = []
sel {P = P} P? (h ∷ cs) zero    =
  map (_↑ˡ size cs) (filter {P = λ i → P (h ∸ suc (toℕ i))} (λ i → P? (h ∸ suc (toℕ i))) (allFin h))
sel P? (h ∷ cs) (suc k) = map (h ↑ʳ_) (sel P? cs k)

------------------------------------------------------------------------
-- P1: a block is the list of entries at the positions of its column

lookup-take : ∀ {X : Set} h {m} (w : Vec X (h + m)) (i : Fin h) → lookup (take h w) i ≡ lookup w (i ↑ˡ m)
lookup-take h {m} w i =
  trans (sym (lookup-++ˡ (take h w) (drop h w) i)) (cong (λ v → lookup v (i ↑ˡ m)) (take++drop≡id h w))

lookup-drop : ∀ {X : Set} h {m} (w : Vec X (h + m)) (j : Fin m) → lookup (drop h w) j ≡ lookup w (h ↑ʳ j)
lookup-drop h w j =
  trans (sym (lookup-++ʳ (take h w) (drop h w) j)) (cong (λ v → lookup v (h ↑ʳ j)) (take++drop≡id h w))

toList-tabulate : ∀ {X : Set} {n} (v : Vec X n) → toList v ≡ tabulate (lookup v)
toList-tabulate []      = refl
toList-tabulate (x ∷ v) = cong (x ∷_) (toList-tabulate v)

toList-lookup : ∀ {X : Set} {n} (v : Vec X n) → toList v ≡ map (lookup v) (allFin n)
toList-lookup v = trans (toList-tabulate v) (sym (map-tabulate id (lookup v)))

blk-colPos : ∀ {X : Set} cs k (w : Vec X (size cs)) → blk cs k w ≡ map (lookup w) (colPos cs k)
blk-colPos []       k       []      = refl
blk-colPos (h ∷ cs) zero    w =
  trans (toList-lookup (take h w))
    (trans (map-cong (lookup-take h w) (allFin h)) (map-∘ (allFin h)))
blk-colPos (h ∷ cs) (suc k) w =
  trans (blk-colPos cs k (drop h w))
    (trans (map-cong (lookup-drop h w) (colPos cs k)) (map-∘ (colPos cs k)))

------------------------------------------------------------------------
-- A column splits into the rows with P and the rows without

private
  split : ∀ {A : Set} {Q : Pred A ℓ} (Q? : Decidable Q) (xs : List A) →
    xs ↭ proj₁ (partition Q? xs) ++ proj₂ (partition Q? xs)
  split Q? []       = ↭-refl
  split Q? (x ∷ xs) with does (Q? x)
  ... | true  = prep x (split Q? xs)
  ... | false = ↭-trans (prep x (split Q? xs)) (↭-sym (shift x _ _))

filter-split : ∀ {A : Set} {Q : Pred A ℓ} (Q? : Decidable Q) (xs : List A) →
  xs ↭ filter Q? xs ++ filter (∁? Q?) xs
filter-split Q? xs = subst (λ z → xs ↭ proj₁ z ++ proj₂ z) (partition-defn Q? xs) (split Q? xs)

colPos-split : ∀ {P : Pred ℕ ℓ} (P? : Decidable P) cs k →
  colPos cs k ↭ sel P? cs k ++ sel (∁? P?) cs k
colPos-split P? []       k       = ↭-refl
colPos-split {P = P} P? (h ∷ cs) zero    =
  ↭-trans (map⁺ (_↑ˡ size cs) (filter-split Q? (allFin h)))
    (↭-reflexive (map-++ (_↑ˡ size cs) (filter Q? (allFin h)) (filter (∁? Q?) (allFin h))))
  where
    Q? : Decidable (λ i → P (h ∸ suc (toℕ i)))
    Q? i = P? (h ∸ suc (toℕ i))
colPos-split P? (h ∷ cs) (suc k) =
  ↭-trans (map⁺ (h ↑ʳ_) (colPos-split P? cs k))
    (↭-reflexive (map-++ (h ↑ʳ_) (sel P? cs k) (sel (∁? P?) cs k)))

------------------------------------------------------------------------
-- Cells of a reading position

cell-↑ˡ : ∀ h cs (i : Fin h) → cell (h ∷ cs) (i ↑ˡ size cs) ≡ (0 , h ∸ suc (toℕ i))
cell-↑ˡ h cs i rewrite splitAt-↑ˡ h i (size cs) = refl

cell-↑ʳ : ∀ h cs (j : Fin (size cs)) → cell (h ∷ cs) (h ↑ʳ j) ≡ map₁ suc (cell cs j)
cell-↑ʳ h cs j rewrite splitAt-↑ʳ h (size cs) j = refl

-- every position is in the first column or in the tail
decompose : ∀ h m (p : Fin (h + m)) → (∃ λ i → p ≡ i ↑ˡ m) ⊎ (∃ λ j → p ≡ h ↑ʳ j)
decompose h m p = go (splitAt h p) refl
  where
    go : (s : Fin h ⊎ Fin m) → splitAt h p ≡ s → (∃ λ i → p ≡ i ↑ˡ m) ⊎ (∃ λ j → p ≡ h ↑ʳ j)
    go (inj₁ i) e = inj₁ (i , sym (splitAt⁻¹-↑ˡ e))
    go (inj₂ j) e = inj₂ (j , sym (splitAt⁻¹-↑ʳ e))

-- a selected position is in column k with a row satisfying P
sel-sound : ∀ {P : Pred ℕ ℓ} (P? : Decidable P) cs k {p} → p ∈ sel P? cs k →
  proj₁ (cell cs p) ≡ k × P (proj₂ (cell cs p))
sel-sound P? []       k       ()
sel-sound {P = P} P? (h ∷ cs) zero    {p} m with ∈-map⁻ (_↑ˡ size cs) m
... | i , i∈ , refl with ∈-filter⁻ {P = λ i → P (h ∸ suc (toℕ i))} (λ i → P? (h ∸ suc (toℕ i))) {xs = allFin h} i∈
...   | _ , Pi rewrite cell-↑ˡ h cs i = refl , Pi
sel-sound P? (h ∷ cs) (suc k) {p} m with ∈-map⁻ (h ↑ʳ_) m
... | q , q∈ , refl rewrite cell-↑ʳ h cs q = cong suc (proj₁ (sel-sound P? cs k q∈)) , proj₂ (sel-sound P? cs k q∈)

colPos-sound : ∀ cs k {p} → p ∈ colPos cs k → proj₁ (cell cs p) ≡ k
colPos-sound []       k       ()
colPos-sound (h ∷ cs) zero    {p} m with ∈-map⁻ (_↑ˡ size cs) m
... | i , _ , refl rewrite cell-↑ˡ h cs i = refl
colPos-sound (h ∷ cs) (suc k) {p} m with ∈-map⁻ (h ↑ʳ_) m
... | q , q∈ , refl rewrite cell-↑ʳ h cs q = cong suc (colPos-sound cs k q∈)

sel-unique : ∀ {P : Pred ℕ ℓ} (P? : Decidable P) cs k → Unique (sel P? cs k)
sel-unique P? []       k       = []
sel-unique {P = P} P? (h ∷ cs) zero    =
  UP.map⁺ (↑ˡ-injective (size cs) _ _) (filter⁺ {P = λ i → P (h ∸ suc (toℕ i))} (λ i → P? (h ∸ suc (toℕ i))) {allFin h} (allFin⁺ h))
sel-unique P? (h ∷ cs) (suc k) = UP.map⁺ (↑ʳ-injective h _ _) (sel-unique P? cs k)

-- cells determine positions
cell-inj : ∀ cs {p q : Fin (size cs)} → cell cs p ≡ cell cs q → p ≡ q
cell-inj []       {()}
cell-inj (h ∷ cs) {p} {q} e with decompose h (size cs) p | decompose h (size cs) q
... | inj₁ (i , refl) | inj₁ (j , refl) =
  cong (_↑ˡ size cs) (toℕ-injective (suc-injective (∸-cancelˡ-≡ (toℕ<n i) (toℕ<n j) row-eq)))
  where
    row-eq : h ∸ suc (toℕ i) ≡ h ∸ suc (toℕ j)
    row-eq = cong proj₂ (trans (sym (cell-↑ˡ h cs i)) (trans e (cell-↑ˡ h cs j)))
... | inj₁ (i , refl) | inj₂ (j , refl) = contra (cong proj₁ (trans (sym (cell-↑ˡ h cs i)) (trans e (cell-↑ʳ h cs j))))
  where contra : 0 ≡ suc (proj₁ (cell cs j)) → _
        contra ()
... | inj₂ (i , refl) | inj₁ (j , refl) = contra (cong proj₁ (trans (sym (cell-↑ʳ h cs i)) (trans e (cell-↑ˡ h cs j))))
  where contra : suc (proj₁ (cell cs i)) ≡ 0 → _
        contra ()
... | inj₂ (i , refl) | inj₂ (j , refl) = cong (h ↑ʳ_) (cell-inj cs (cong₂ _,_ col-eq row-eq))
  where
    e' : map₁ suc (cell cs i) ≡ map₁ suc (cell cs j)
    e' = trans (sym (cell-↑ʳ h cs i)) (trans e (cell-↑ʳ h cs j))
    col-eq = suc-injective (cong proj₁ e')
    row-eq = cong proj₂ e'

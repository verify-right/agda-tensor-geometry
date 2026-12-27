{-# OPTIONS --safe --without-K #-}

-- Garnir exchange at the level of reading positions.
--
-- Let w, w'' be words of a shape cs.  Fix a column c and decidable row predicates P, Q.
-- Put SA = the positions of column c whose row satisfies P (for a Garnir exchange: rows ≥ i)
-- and SB = the positions of column c+1 whose row satisfies Q (rows ≤ i).  `garnir-at-positions`
-- builds `GarnirAt c cs w w''` (Arithmetic.GarnirPositions) from
--
--   * w'' agrees with w outside SA ++ SB;
--   * the entries of w'' on SA ++ SB are a permutation of those of w;
--   * the entries of w on SA ++ SB are pairwise distinct;
--   * every entry of w on SB is below every entry of w on SA;
--   * the entries on SA change as a multiset.
--
-- The proof is by recursion on the shape.  Columns before c are unchanged, hence their
-- blocks are permutations of each other.  In column c the block is (entries on SA) ++
-- (entries on the rows without P), and the second part is unchanged
-- (`Arithmetic.TableauBlocks.blk-colPos`, `colPos-split`).
-- `garnir-at-descent` derives the separation from column-standardness.

module Arithmetic.GarnirPositionsAt where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; _<_; _↑ʳ_; toℕ) renaming (_≤_ to _≤F_)
open import Data.Fin.Properties using (↑ʳ-injective)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Properties using (map-++; map-cong-local; map-∘)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-sym; ↭-trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ʳ; ++⁺ˡ)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; take; drop; lookup; toList)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Unary using (Pred; Decidable; ∁)
open import Relation.Unary.Properties using (∁?)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell)
open import Arithmetic.GarnirPositions using (GarnirAt; GarnirBlock; module GarnirBlock)
open import Arithmetic.TableauBlocks

private
  map-agree : ∀ {A B : Set} {f g : A → B} (L : List A) → (∀ {q} → q ∈ L → f q ≡ g q) → map f L ≡ map g L
  map-agree L e = map-cong-local (All.tabulate e)

  -- positions of a tail column, seen from the whole shape
  lift∈ : ∀ {m} h {p : Fin m} {L : List (Fin m)} → p ∈ L → h ↑ʳ p ∈ map (h ↑ʳ_) L
  lift∈ h = ∈-map⁺ (h ↑ʳ_)

  lower∈ : ∀ {m} h {p : Fin m} {L : List (Fin m)} → h ↑ʳ p ∈ map (h ↑ʳ_) L → p ∈ L
  lower∈ h {p} m with ∈-map⁻ (h ↑ʳ_) m
  ... | q , q∈ , e = subst (_∈ _) (sym (↑ʳ-injective h p q e)) q∈

  -- reading the tail of a word at lifted positions
  transfer : ∀ {X : Set} h {m} (w : Vec X (h + m)) (L : List (Fin m)) →
    map (lookup (drop h w)) L ≡ map (lookup w) (map (h ↑ʳ_) L)
  transfer h w L = trans (map-cong-local (All.tabulate (λ {j} _ → lookup-drop h w j))) (map-∘ L)
    where open import Data.List.Properties using (map-∘)

module _ {n : ℕ} where

  engine-zero : ∀ {P Q : Pred ℕ 0ℓ} (P? : Decidable P) (Q? : Decidable Q) h cs
    (w w'' : Vec (Fin n) (size (h ∷ cs))) →
    (∀ {p} → p ∉ sel P? (h ∷ cs) zero ++ sel Q? (h ∷ cs) 1 → lookup w'' p ≡ lookup w p) →
    map (lookup w'') (sel P? (h ∷ cs) zero ++ sel Q? (h ∷ cs) 1) ↭ map (lookup w) (sel P? (h ∷ cs) zero ++ sel Q? (h ∷ cs) 1) →
    Unique (map (lookup w) (sel P? (h ∷ cs) zero ++ sel Q? (h ∷ cs) 1)) →
    (∀ {b x} → b ∈ map (lookup w) (sel Q? (h ∷ cs) 1) → x ∈ map (lookup w) (sel P? (h ∷ cs) zero) → b < x) →
    ¬ (map (lookup w'') (sel P? (h ∷ cs) zero) ↭ map (lookup w) (sel P? (h ∷ cs) zero)) →
    GarnirBlock (take h w) (take h w'')
  engine-zero {P = P} P? Q? h cs w w'' agree ex u sep ne = record
    { vA = vA; vA'' = vA''; vB = vB; vB'' = vB''; R = R
    ; block-t = ↭-trans (↭-reflexive (blk-colPos (h ∷ cs) zero w))
        (↭-trans (map⁺' w) (↭-reflexive (map-++ (lookup w) SA SR)))
    ; block-t'' = ↭-trans (↭-reflexive (blk-colPos (h ∷ cs) zero w''))
        (↭-trans (map⁺' w'') (↭-trans (↭-reflexive (map-++ (lookup w'') SA SR)) (++⁺ˡ vA'' (↭-reflexive R-same))))
    ; exchange = ↭-trans (↭-reflexive (sym (map-++ (lookup w'') SA SB))) (↭-trans ex (↭-reflexive (map-++ (lookup w) SA SB)))
    ; distinct = subst Unique (map-++ (lookup w) SA SB) u
    ; separated = sep
    ; changed = ne
    }
    where
      SA = sel P? (h ∷ cs) zero
      SB = sel Q? (h ∷ cs) 1
      SR = sel (∁? P?) (h ∷ cs) zero
      vA   = map (lookup w) SA
      vA'' = map (lookup w'') SA
      vB   = map (lookup w) SB
      vB'' = map (lookup w'') SB
      R    = map (lookup w) SR

      map⁺' : ∀ (v : Vec (Fin n) (size (h ∷ cs))) →
        map (lookup v) (colPos (h ∷ cs) zero) ↭ map (lookup v) (SA ++ SR)
      map⁺' v = Data.List.Relation.Binary.Permutation.Propositional.Properties.map⁺ (lookup v) (colPos-split P? (h ∷ cs) zero)

      -- rows without P are in neither SA nor SB
      outside : ∀ {q} → q ∈ SR → q ∉ SA ++ SB
      outside {q} q∈R q∈S with ∈-++⁻ SA q∈S
      ... | inj₁ q∈A = proj₂ (sel-sound (∁? P?) (h ∷ cs) zero q∈R) (proj₂ (sel-sound P? (h ∷ cs) zero q∈A))
      ... | inj₂ q∈B = contra (trans (sym (proj₁ (sel-sound (∁? P?) (h ∷ cs) zero q∈R))) (proj₁ (sel-sound Q? (h ∷ cs) 1 q∈B)))
        where contra : 0 ≡ 1 → _
              contra ()

      R-same : map (lookup w'') SR ≡ R
      R-same = map-agree SR (λ q∈ → agree (outside q∈))

  -- Garnir exchange at positions: the main construction.
  garnir-at-positions : ∀ {P Q : Pred ℕ 0ℓ} (P? : Decidable P) (Q? : Decidable Q) cs c
    (w w'' : Vec (Fin n) (size cs)) →
    (∀ {p} → p ∉ sel P? cs c ++ sel Q? cs (suc c) → lookup w'' p ≡ lookup w p) →
    map (lookup w'') (sel P? cs c ++ sel Q? cs (suc c)) ↭ map (lookup w) (sel P? cs c ++ sel Q? cs (suc c)) →
    Unique (map (lookup w) (sel P? cs c ++ sel Q? cs (suc c))) →
    (∀ {b x} → b ∈ map (lookup w) (sel Q? cs (suc c)) → x ∈ map (lookup w) (sel P? cs c) → b < x) →
    ¬ (map (lookup w'') (sel P? cs c) ↭ map (lookup w) (sel P? cs c)) →
    GarnirAt c cs w w''
  garnir-at-positions P? Q? []       c w w'' agree ex u sep ne = ne ↭-refl
  garnir-at-positions P? Q? (h ∷ cs) zero w w'' agree ex u sep ne = engine-zero P? Q? h cs w w'' agree ex u sep ne
  garnir-at-positions {P} {Q} P? Q? (h ∷ cs) (suc c) w w'' agree ex u sep ne =
    ↭-reflexive block-eq , garnir-at-positions P? Q? cs c (drop h w) (drop h w'') agree' ex' u' sep' ne'
    where
      SA' = sel P? cs c
      SB' = sel Q? cs (suc c)
      -- the whole-shape lists are the lifted tail lists
      eqS : map (h ↑ʳ_) SA' ++ map (h ↑ʳ_) SB' ≡ map (h ↑ʳ_) (SA' ++ SB')
      eqS = sym (map-++ (h ↑ʳ_) SA' SB')

      -- column 0 is outside the exchange
      block-eq : toList (take h w'') ≡ toList (take h w)
      block-eq = trans (blk-colPos (h ∷ cs) zero w'')
        (trans (map-agree (colPos (h ∷ cs) zero) (λ q∈ → agree (col0-outside q∈)))
          (sym (blk-colPos (h ∷ cs) zero w)))
        where
          col0-outside : ∀ {q} → q ∈ colPos (h ∷ cs) zero → q ∉ map (h ↑ʳ_) SA' ++ map (h ↑ʳ_) SB'
          col0-outside {q} q∈0 q∈S with ∈-++⁻ (map (h ↑ʳ_) SA') q∈S
          ... | inj₁ q∈A = contra (trans (sym (colPos-sound (h ∷ cs) zero q∈0)) (proj₁ (sel-sound P? (h ∷ cs) (suc c) q∈A)))
            where contra : 0 ≡ suc c → _
                  contra ()
          ... | inj₂ q∈B = contra (trans (sym (colPos-sound (h ∷ cs) zero q∈0)) (proj₁ (sel-sound Q? (h ∷ cs) (suc (suc c)) q∈B)))
            where contra : 0 ≡ suc (suc c) → _
                  contra ()

      agree' : ∀ {p} → p ∉ SA' ++ SB' → lookup (drop h w'') p ≡ lookup (drop h w) p
      agree' {p} p∉ = trans (lookup-drop h w'' p) (trans (agree (λ m → p∉ (lower∈ h (subst (h ↑ʳ p ∈_) eqS m)))) (sym (lookup-drop h w p)))

      ex' : map (lookup (drop h w'')) (SA' ++ SB') ↭ map (lookup (drop h w)) (SA' ++ SB')
      ex' = subst₂ _↭_ (sym (transfer h w'' (SA' ++ SB'))) (sym (transfer h w (SA' ++ SB')))
              (subst (λ L → map (lookup w'') L ↭ map (lookup w) L) eqS ex)

      u' : Unique (map (lookup (drop h w)) (SA' ++ SB'))
      u' = subst Unique (sym (transfer h w (SA' ++ SB'))) (subst (λ L → Unique (map (lookup w) L)) eqS u)

      sep' : ∀ {b x} → b ∈ map (lookup (drop h w)) SB' → x ∈ map (lookup (drop h w)) SA' → b < x
      sep' bB xA = sep (subst (_ ∈_) (transfer h w SB') bB) (subst (_ ∈_) (transfer h w SA') xA)

      ne' : ¬ (map (lookup (drop h w'')) SA' ↭ map (lookup (drop h w)) SA')
      ne' q = ne (subst₂ _↭_ (transfer h w'' SA') (transfer h w SA') q)

------------------------------------------------------------------------
-- Garnir exchange at a row descent of a column-standard tableau

open import Data.Fin.Properties using (≤-reflexive)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (++⁺)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UP
open import Data.Nat.Properties using (m≤n⇒m<n∨m≡n; _≤?_; <⇒≤; <-≤-trans; ≤-<-trans)
open import Data.Nat.Base using () renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
open import Data.Empty using (⊥)
open import Arithmetic.ColumnReadOrder using (module Lex; module Tableaux)
open import Arithmetic.GarnirPositions using (garnir-colstd-smaller)
open import Arithmetic.TableauColumnStandardise using (colstd)

module _ (cs : Shape) where
  open Lex (size cs)
  open Tableaux (cell cs)

  -- A = rows ≥ row x of column c, B = rows ≤ row x of column c+1.
  -- Let x = (c, i), y = (c+1, i) with entry y < entry x (a row descent), and let t'' agree
  -- with t outside A ∪ B, permute the entries on A ∪ B and change the multiset on A.
  -- Then the blocks of t'' satisfy the hypotheses of `GarnirAt`.
  garnir-at-descent : ∀ c (t t'' : Tableau) → ColumnStandard t → (x y : Fin (size cs)) →
    col x ≡ c → col y ≡ suc c → row x ≡ row y → entry t y < entry t x →
    (∀ {p} → p ∉ sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c) → entry t'' p ≡ entry t p) →
    map (entry t'') (sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c)) ↭
      map (entry t) (sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c)) →
    ¬ (map (entry t'') (sel (λ r → row x ≤? r) cs c) ↭ map (entry t) (sel (λ r → row x ≤? r) cs c)) →
    GarnirAt c cs (word t) (word t'')
  garnir-at-descent c t t'' cst x y cx cy rxy ty<tx agree ex ne =
    garnir-at-positions (λ r → row x ≤? r) (λ r → r ≤? row x) cs c (word t) (word t'') agree ex uniq sep ne
    where
      A = sel (λ r → row x ≤? r) cs c
      B = sel (λ r → r ≤? row x) cs (suc c)

      le : ∀ {u v} → col u ≡ col v → row u ≤ℕ row v → entry t u ≤F entry t v
      le {u} {v} ce re with m≤n⇒m<n∨m≡n re
      ... | inj₁ lt = <⇒≤ (cst u v ce lt)
      ... | inj₂ eq = ≤-reflexive (cong (entry t) (cell-inj cs (cong₂ _,_ ce eq)))

      sep : ∀ {b a} → b ∈ map (entry t) B → a ∈ map (entry t) A → b < a
      sep {b} {a} b∈ a∈ with ∈-map⁻ (entry t) b∈ | ∈-map⁻ (entry t) a∈
      ... | q , q∈B , refl | p , p∈A , refl =
        ≤-<-trans (le (trans (proj₁ (sel-sound _ cs (suc c) q∈B)) (sym cy)) (subst (_ ≤ℕ_) rxy (proj₂ (sel-sound _ cs (suc c) q∈B))))
          (<-≤-trans ty<tx (le (trans cx (sym (proj₁ (sel-sound _ cs c p∈A)))) (proj₂ (sel-sound _ cs c p∈A))))

      disj : ∀ {v} → v ∈ A → v ∈ B → ⊥
      disj {v} vA vB = contra (trans (sym (proj₁ (sel-sound _ cs c vA))) (proj₁ (sel-sound _ cs (suc c) vB)))
        where contra : c ≡ suc c → _
              contra ()

      uniq : Unique (map (entry t) (A ++ B))
      uniq = UP.map⁺ (λ {i} {j} e → distinct t i j e)
        (++⁺ (sel-unique _ cs c) (sel-unique _ cs (suc c)) (λ { (vA , vB) → disj vA vB }))

  -- colstd t'' ≺T t.
  garnir-descent-smaller : ∀ c (t t'' : Tableau) → ColumnStandard t → (x y : Fin (size cs)) →
    col x ≡ c → col y ≡ suc c → row x ≡ row y → entry t y < entry t x →
    (∀ {p} → p ∉ sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c) → entry t'' p ≡ entry t p) →
    map (entry t'') (sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c)) ↭
      map (entry t) (sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c)) →
    ¬ (map (entry t'') (sel (λ r → row x ≤? r) cs c) ↭ map (entry t) (sel (λ r → row x ≤? r) cs c)) →
    colstd cs t'' ≺T t
  garnir-descent-smaller c t t'' cst x y cx cy rxy ty<tx agree ex ne =
    garnir-colstd-smaller cs c t t'' cst (garnir-at-descent c t t'' cst x y cx cy rxy ty<tx agree ex ne)

  -- The same for t'' = t ∘ r, where r permutes the positions of A ∪ B and fixes all others.
  garnir-descent-smaller-perm : ∀ c (t t'' : Tableau) → ColumnStandard t → (x y : Fin (size cs)) →
    col x ≡ c → col y ≡ suc c → row x ≡ row y → entry t y < entry t x →
    (r : Fin (size cs) → Fin (size cs)) → (∀ p → entry t'' p ≡ entry t (r p)) →
    (∀ {p} → p ∉ sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c) → r p ≡ p) →
    map r (sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c)) ↭
      sel (λ r → row x ≤? r) cs c ++ sel (λ r → r ≤? row x) cs (suc c) →
    ¬ (map (entry t'') (sel (λ r → row x ≤? r) cs c) ↭ map (entry t) (sel (λ r → row x ≤? r) cs c)) →
    colstd cs t'' ≺T t
  garnir-descent-smaller-perm c t t'' cst x y cx cy rxy ty<tx r def fix perm ne =
    garnir-descent-smaller c t t'' cst x y cx cy rxy ty<tx
      (λ {p} p∉ → trans (def p) (cong (entry t) (fix p∉)))
      (↭-trans (↭-reflexive (map-agree _ (λ {q} _ → def q)))
        (↭-trans (↭-reflexive (map-∘ _)) (↭-trans (map⁺ (entry t) perm) ↭-refl)))
      ne
    where open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)

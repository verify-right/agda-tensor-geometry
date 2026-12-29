{-# OPTIONS --safe --without-K #-}
-- An explicit list of the words of a type class, of length the multinomial coefficient.
--
-- A word is a list over the letters Fin a; its type is the function b ↦ cnt b w (occurrences of b). For counts c : Fin a → ℕ,
-- `Wd c` lists words by shuffling: Wd c = { shuffle (zero^{c 0}) (map suc w′) : w′ ∈ Wd (c ∘ suc) }, and shuffle xs ys lists
-- all C(|xs|+|ys|, |xs|) interleavings of xs and ys (with multiplicity, `shuffle-length`).
--   * `Wd-length`:   length (Wd c) ≡ multinomial (tabulate c)   (`Arithmetic.Multinomial.multinomial`);
--   * `Wd-complete`: every word w with cnt b w ≡ c b for all b occurs in Wd c;
--   * `Wd-words`:    every word of Wd c has length Σ c.
-- So Wd c lists, with repetitions allowed, all words of the type class, and no more than multinomial many entries.
-- This is the upper-bound half of |T(P)| = multinomial: only the number of list entries and completeness are needed
-- by the slice-rank type bound (`Tensor.SliceRankTypes`); distinctness is not.
-- Reference: R. P. Stanley, Enumerative Combinatorics Vol. 1, 2nd ed., §1.2 (multiset permutations, multinomial coefficients).
module Arithmetic.TypeClassWords where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as N
open import Data.Nat.Combinatorics using (_C_; nCn≡1; nCk+nC[k+1]≡[n+1]C[k+1])
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; replicate; length; tabulate)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-concatMap⁺)
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺; map⁺)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Bool.Base using (if_then_else_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.Multinomial using (multinomial; sum)

------------------------------------------------------------------------
-- Occurrence counts

cnt : ∀ {a} → Fin a → List (Fin a) → ℕ
cnt b [] = 0
cnt b (c ∷ w) = (if ⌊ c ≟ b ⌋ then 1 else 0) + cnt b w

------------------------------------------------------------------------
-- Shuffles

shuffle : ∀ {A : Set} → List A → List A → List (List A)
shuffle [] ys = ys ∷ []
shuffle (x ∷ xs) [] = (x ∷ xs) ∷ []
shuffle (x ∷ xs) (y ∷ ys) = map (x ∷_) (shuffle xs (y ∷ ys)) ++ map (y ∷_) (shuffle (x ∷ xs) ys)

shuffle-nil : ∀ {A : Set} (xs : List A) → shuffle xs [] ≡ xs ∷ []
shuffle-nil [] = refl
shuffle-nil (x ∷ xs) = refl

shuffle-length : ∀ {A : Set} (xs ys : List A) → length (shuffle xs ys) ≡ (length xs + length ys) C length xs
shuffle-length [] ys = refl
shuffle-length (x ∷ xs) [] = sym (trans (cong (λ n → suc n C suc (length xs)) (N.+-identityʳ (length xs))) (nCn≡1 (suc (length xs))))
shuffle-length {A} (x ∷ xs) (y ∷ ys) = trans (LP.length-++ (map (x ∷_) (shuffle xs (y ∷ ys))))
  (trans (cong₂ _+_ (trans (LP.length-map (x ∷_) (shuffle xs (y ∷ ys))) (shuffle-length xs (y ∷ ys)))
                    (trans (LP.length-map (y ∷_) (shuffle (x ∷ xs) ys)) (shuffle-length (x ∷ xs) ys)))
    (trans (cong (λ n → (length xs + suc (length ys)) C length xs + n C suc (length xs)) (sym (N.+-suc (length xs) (length ys))))
      (nCk+nC[k+1]≡[n+1]C[k+1] (length xs + suc (length ys)) (length xs))))

-- All shuffles have length |xs| + |ys|.
shuffle-all : ∀ {A : Set} (xs ys : List A) → All (λ u → length u ≡ length xs + length ys) (shuffle xs ys)
shuffle-all [] ys = refl ∷ []
shuffle-all (x ∷ xs) [] = cong suc (sym (N.+-identityʳ (length xs))) ∷ []
shuffle-all (x ∷ xs) (y ∷ ys) = ++⁺
  (map⁺ (All.map (cong suc) (shuffle-all xs (y ∷ ys))))
  (map⁺ (All.map (λ {u} h → cong suc (trans h (sym (N.+-suc (length xs) (length ys))))) (shuffle-all (x ∷ xs) ys)))

shuffle-cons-left : ∀ {A : Set} (x : A) xs ys {u} → u ∈ shuffle xs ys → x ∷ u ∈ shuffle (x ∷ xs) ys
shuffle-cons-left x xs [] {u} h with subst (u ∈_) (shuffle-nil xs) h
... | here refl = here refl
shuffle-cons-left x xs (y ∷ ys) h = ∈-++⁺ˡ (∈-map⁺ (x ∷_) h)

shuffle-cons-right : ∀ {A : Set} (y : A) xs ys {u} → u ∈ shuffle xs ys → y ∷ u ∈ shuffle xs (y ∷ ys)
shuffle-cons-right y [] ys (here refl) = here refl
shuffle-cons-right y (x ∷ xs) ys h = ∈-++⁺ʳ _ (∈-map⁺ (y ∷_) h)

------------------------------------------------------------------------
-- The word list

Wd : ∀ {a} → (Fin a → ℕ) → List (List (Fin a))
Wd {zero} c = [] ∷ []
Wd {suc a} c = concatMap (λ w → shuffle (replicate (c fz) fz) (map fs w)) (Wd (c ∘ fs))

-- Every entry of Wd c has length Σ c.
cm-all : ∀ {A B : Set} {P : List B → Set} {Q : A → Set} (f : A → List (List B)) {ws : List A}
  → All Q ws → (∀ w → Q w → All (λ u → P u) (f w)) → All P (concatMap f ws)
cm-all f [] h = []
cm-all f (q ∷ qs) h = ++⁺ (h _ q) (cm-all f qs h)

Wd-words : ∀ {a} (c : Fin a → ℕ) → All (λ w → length w ≡ sum (tabulate c)) (Wd c)
Wd-words {zero} c = refl ∷ []
Wd-words {suc a} c = cm-all {Q = λ w → length w ≡ sum (tabulate (c ∘ fs))} _ (Wd-words (c ∘ fs))
  (λ w lw → All.map (λ {u} h → trans h (cong₂ _+_ (LP.length-replicate (c fz)) (trans (LP.length-map fs w) lw)))
    (shuffle-all (replicate (c fz) fz) (map fs w)))

cm-length : ∀ {A B : Set} (f : A → List B) {ws : List A} (k : ℕ) → All (λ w → length (f w) ≡ k) ws
  → length (concatMap f ws) ≡ length ws * k
cm-length f k [] = refl
cm-length f k (h ∷ hs) = trans (LP.length-++ (f _)) (trans (cong₂ _+_ h (cm-length f k hs)) refl)

Wd-length : ∀ {a} (c : Fin a → ℕ) → length (Wd c) ≡ multinomial (tabulate c)
Wd-length {zero} c = refl
Wd-length {suc a} c = trans (cm-length _ k blocks) (trans (cong (_* k) (Wd-length (c ∘ fs))) (N.*-comm _ k))
  where
  k = (c fz + sum (tabulate (c ∘ fs))) C c fz
  blocks = All.map (λ {w} lw → trans (shuffle-length (replicate (c fz) fz) (map fs w))
      (cong₂ (λ i j → (i + j) C i) (LP.length-replicate (c fz)) (trans (LP.length-map fs w) lw) ))
    (Wd-words (c ∘ fs))

------------------------------------------------------------------------
-- Completeness

-- Delete the letter 0 and shift the others down.
drop0 : ∀ {a} → List (Fin (suc a)) → List (Fin a)
drop0 [] = []
drop0 (fz ∷ w) = drop0 w
drop0 (fs b ∷ w) = b ∷ drop0 w

private
  if-suc : ∀ {a} (c b : Fin a) → (if ⌊ fs c ≟ fs b ⌋ then 1 else 0) ≡ (if ⌊ c ≟ b ⌋ then 1 else 0)
  if-suc c b with c ≟ b
  ... | yes _ = refl
  ... | no _ = refl

cnt-drop0 : ∀ {a} (b : Fin a) (w : List (Fin (suc a))) → cnt b (drop0 w) ≡ cnt (fs b) w
cnt-drop0 b [] = refl
cnt-drop0 b (fz ∷ w) = cnt-drop0 b w
cnt-drop0 b (fs c ∷ w) = cong₂ _+_ (sym (if-suc c b)) (cnt-drop0 b w)

-- A word is a shuffle of its zeros with its other letters.
shuffle-complete : ∀ {a} (w : List (Fin (suc a))) → w ∈ shuffle (replicate (cnt fz w) fz) (map fs (drop0 w))
shuffle-complete [] = here refl
shuffle-complete (fz ∷ u) = shuffle-cons-left fz (replicate (cnt fz u) fz) (map fs (drop0 u)) (shuffle-complete u)
shuffle-complete (fs c ∷ u) = shuffle-cons-right (fs c) (replicate (cnt fz u) fz) (map fs (drop0 u)) (shuffle-complete u)

-- Every word of type c occurs in `Wd c`.
Wd-complete : ∀ {a} (c : Fin a → ℕ) (w : List (Fin a)) → (∀ b → cnt b w ≡ c b) → w ∈ Wd c
Wd-complete {zero} c [] h = here refl
Wd-complete {zero} c (() ∷ w) h
Wd-complete {suc a} c w h = ∈-concatMap⁺ (λ u → shuffle (replicate (c fz) fz) (map fs u)) (Any.map step (Wd-complete (c ∘ fs) (drop0 w) hs))
  where
  hs : ∀ b → cnt b (drop0 w) ≡ c (fs b)
  hs b = trans (cnt-drop0 b w) (h (fs b))
  mem : w ∈ shuffle (replicate (c fz) fz) (map fs (drop0 w))
  mem = subst (λ k → w ∈ shuffle (replicate k fz) (map fs (drop0 w))) (h fz) (shuffle-complete w)
  step : ∀ {u} → drop0 w ≡ u → w ∈ shuffle (replicate (c fz) fz) (map fs u)
  step refl = mem

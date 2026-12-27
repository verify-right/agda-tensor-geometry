{-# OPTIONS --safe --without-K #-}

-- Triangularity implies independence.
--
-- Let b : S → V be independent: every finite ℤ-combination of the b s that
-- vanishes has total coefficient 0 at each index s.  Let S be strictly
-- ordered and e s = b s + (combination of b u with u < s) for all s.
-- Then every e-combination over a strictly decreasing list of indices that
-- vanishes has all coefficients 0.
--
-- Proof: expand the combination in b.  The head index s is the largest, so
-- only the head term contributes to the coefficient at s; it vanishes by
-- independence of b.  Drop the head and repeat.
--
-- Use for Specht modules: take S = standard tableaux, e = standard
-- polytabloids, b = tabloids (James, "The Representation Theory of the
-- Symmetric Groups", LNM 682, Thm 8.3), together with
-- Arithmetic.StraighteningTermination for the spanning half.

module Arithmetic.TriangularIndependence where

open import Arithmetic.StraighteningTermination
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; _+_; _*_) renaming (+_ to pos)
open import Data.Integer.Properties using (+-identityʳ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Definitions using (DecidableEquality)

module _ (M : ZModule) {S : Set}
         (_<_ : S → S → Set)
         (<-trans : ∀ {x y z} → x < y → y < z → x < z)
         (<-irrefl : ∀ {x} → ¬ (x < x))
         (_≟_ : DecidableEquality S)
         (b e : S → ZModule.V M) where
  open ZModule M

  private
    ev : (S → V) → Comb M b → V
    ev f l = ⟦_⟧ M f l

    zero-coeff : ℤ
    zero-coeff = pos 0

    pick : ∀ {u s : S} → Dec (u ≡ s) → ℤ → ℤ → ℤ
    pick (yes _) c r = c + r
    pick (no _)  c r = r

    pick-no : ∀ {u s : S} (d : Dec (u ≡ s)) → ¬ (u ≡ s) → ∀ c r → pick d c r ≡ r
    pick-no (yes p) n c r = ⊥-elim (n p)
    pick-no (no _)  n c r = refl

    pick-yes : ∀ {u s : S} (d : Dec (u ≡ s)) → u ≡ s → ∀ c r → pick d c r ≡ c + r
    pick-yes (yes _) p c r = refl
    pick-yes (no n)  p c r = ⊥-elim (n p)

  -- Total coefficient of index s.
  coeff : Comb M b → S → ℤ
  coeff [] s = pos 0
  coeff ((c , u) ∷ l) s = pick (u ≟ s) c (coeff l s)

  Independent : Set
  Independent = ∀ (m : Comb M b) → ev b m ≡ 0v → ∀ s → coeff m s ≡ pos 0

  -- e s = b s + Σ (b u), u < s.
  Triangular : Set
  Triangular = ∀ s → ∃ λ m → All (λ p → proj₂ p < s) m × e s ≡ (b s ⊕ ev b m)

  -- Strictly decreasing lists of indices.
  data Desc : Comb M b → Set where
    nil  : Desc []
    cons : ∀ {c s l} → All (λ p → proj₂ p < s) l → Desc l → Desc ((c , s) ∷ l)

  Zeros : Comb M b → Set
  Zeros = All (λ p → proj₁ p ≡ pos 0)

  module _ (indep : Independent) (tri : Triangular) (∙-zeroˡ : ∀ x → pos 0 ∙ x ≡ 0v) where

    below : S → Comb M b
    below s = proj₁ (tri s)

    -- Expansion of an e-combination in b.
    expand : Comb M b → Comb M b
    expand [] = []
    expand ((c , u) ∷ l) = (c , u) ∷ (scale M b c (below u) ++ expand l)

    expand-ev : ∀ l → ev b (expand l) ≡ ev e l
    expand-ev [] = refl
    expand-ev ((c , u) ∷ l) =
      trans (cong ((c ∙ b u) ⊕_) (trans (⟦++⟧ M b (scale M b c (below u)) (expand l))
              (cong₂ _⊕_ (⟦scale⟧ M b c (below u)) (expand-ev l))))
      (trans (sym (⊕-assoc _ _ _))
        (cong (_⊕ ev e l)
          (trans (sym (∙-dist c _ _))
                 (cong (c ∙_) (sym (proj₂ (proj₂ (tri u))))))))

    <-all : ∀ {s} (c : ℤ) (m : Comb M b) → All (λ p → proj₂ p < s) m →
            All (λ p → proj₂ p < s) (scale M b c m)
    <-all c [] [] = []
    <-all c (_ ∷ m) (x ∷ xs) = x ∷ <-all c m xs

    ++-all : ∀ {s} {m n : Comb M b} → All (λ p → proj₂ p < s) m →
             All (λ p → proj₂ p < s) n → All (λ p → proj₂ p < s) (m ++ n)
    ++-all [] ys = ys
    ++-all (x ∷ xs) ys = x ∷ ++-all xs ys

    expand-< : ∀ {s} (l : Comb M b) → All (λ p → proj₂ p < s) l →
               All (λ p → proj₂ p < s) (expand l)
    expand-< [] [] = []
    expand-< ((c , u) ∷ l) (x ∷ xs) =
      x ∷ ++-all (<-all c (below u) (All-map (λ y → <-trans y x) (proj₁ (proj₂ (tri u)))))
                 (expand-< l xs)
      where
        All-map : ∀ {P Q : ℤ × S → Set} {k : Comb M b} → (∀ {p} → P p → Q p) → All P k → All Q k
        All-map f [] = []
        All-map f (x ∷ xs) = f x ∷ All-map f xs

    coeff-< : ∀ {s} (m : Comb M b) → All (λ p → proj₂ p < s) m → coeff m s ≡ pos 0
    coeff-< [] [] = refl
    coeff-< {s} ((c , u) ∷ m) (x ∷ xs) =
      trans (pick-no (u ≟ s) (λ p → <-irrefl (subst< p x)) c (coeff m s)) (coeff-< m xs)
      where
        subst< : u ≡ s → u < s → s < s
        subst< refl q = q

    independent-e : ∀ l → Desc l → ev e l ≡ 0v → Zeros l
    independent-e [] nil _ = []
    independent-e ((c , s) ∷ l) (cons small d) h = c0 ∷ independent-e l d rest
      where
        tailLess : All (λ p → proj₂ p < s) (scale M b c (below s) ++ expand l)
        tailLess = ++-all (<-all c (below s) (proj₁ (proj₂ (tri s)))) (expand-< l small)

        cs : coeff (expand ((c , s) ∷ l)) s ≡ pos 0
        cs = indep (expand ((c , s) ∷ l)) (trans (expand-ev ((c , s) ∷ l)) h) s

        pickEq : pick (s ≟ s) c (coeff (scale M b c (below s) ++ expand l) s) ≡ c
        pickEq = trans (pick-yes (s ≟ s) refl c _)
                       (trans (cong (c +_) (coeff-< _ tailLess)) (+-identityʳ c))

        c0 : c ≡ pos 0
        c0 = trans (sym pickEq) cs

        z : c ∙ e s ≡ 0v
        z = trans (cong (_∙ e s) c0) (∙-zeroˡ _)

        rest : ev e l ≡ 0v
        rest = trans (sym (⊕-idˡ _)) (trans (cong (_⊕ ev e l) (sym z)) h)

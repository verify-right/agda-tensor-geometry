{-# OPTIONS --safe --without-K #-}

-- Termination of straightening, abstractly.
--
-- Let e : T → V be a family of vectors in a ℤ-module V, Std ⊆ T the
-- "standard" indices and ≺ a well-founded relation on T.  Suppose each t
-- is standard or has a Garnir-type expansion
--     e t = Σ cₖ · e tₖ      with every tₖ ≺ t.
-- Then every e t is a ℤ-combination of standard e s.  The proof is
-- well-founded induction (Acc), flattening the expansion by linearity.
--
-- For polytabloids (James, "The Representation Theory of the Symmetric
-- Groups", LNM 682, Thm 8.4 and 8.1-8.3) the order ≺ that works on all
-- tested shapes (examples/python/straighten_check.py) is: t' ≺ t when the
-- column-standardised t' is lexicographically smaller than t, reading the
-- columns left to right, each bottom up.

module Arithmetic.StraighteningTermination where

open import Data.Integer.Base using (ℤ; _*_) renaming (+_ to pos)
open import Data.Integer.Properties using (*-assoc; *-identityˡ)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

-- Laws of a ℤ-module, in the form used (propositional equality).
record ZModule : Set₁ where
  field
    V    : Set
    _⊕_  : V → V → V
    0v   : V
    _∙_  : ℤ → V → V
    ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    ⊕-idˡ   : ∀ x → 0v ⊕ x ≡ x
    ⊕-idʳ   : ∀ x → x ⊕ 0v ≡ x
    ∙-dist  : ∀ c x y → c ∙ (x ⊕ y) ≡ (c ∙ x) ⊕ (c ∙ y)
    ∙-zero  : ∀ c → c ∙ 0v ≡ 0v
    ∙-mul   : ∀ c d x → (c * d) ∙ x ≡ c ∙ (d ∙ x)
    ∙-one   : ∀ x → (pos 1) ∙ x ≡ x

module _ (M : ZModule) {T : Set} (e : T → ZModule.V M) where
  open ZModule M

  Comb : Set
  Comb = List (ℤ × T)

  ⟦_⟧ : Comb → V
  ⟦ [] ⟧ = 0v
  ⟦ (c , t) ∷ l ⟧ = (c ∙ e t) ⊕ ⟦ l ⟧

  scale : ℤ → Comb → Comb
  scale c = map (λ p → c * proj₁ p , proj₂ p)

  ⟦++⟧ : ∀ l m → ⟦ l ++ m ⟧ ≡ ⟦ l ⟧ ⊕ ⟦ m ⟧
  ⟦++⟧ [] m = sym (⊕-idˡ _)
  ⟦++⟧ ((c , t) ∷ l) m =
    trans (cong ((c ∙ e t) ⊕_) (⟦++⟧ l m)) (sym (⊕-assoc _ _ _))

  ⟦scale⟧ : ∀ c l → ⟦ scale c l ⟧ ≡ c ∙ ⟦ l ⟧
  ⟦scale⟧ c [] = sym (∙-zero c)
  ⟦scale⟧ c ((d , t) ∷ l) =
    trans (cong₂ _⊕_ (∙-mul c d (e t)) (⟦scale⟧ c l)) (sym (∙-dist c _ _))

  module _ (Std : T → Set) (_≺_ : T → T → Set) where

    -- A straightened form of t.
    Straight : T → Set
    Straight t = ∃ λ l → All (λ p → Std (proj₂ p)) l × e t ≡ ⟦ l ⟧

    -- Expansion of a non-standard t into strictly smaller indices.
    Step : T → Set
    Step t = ∃ λ s → All (λ p → proj₂ p ≺ t) s × e t ≡ ⟦ s ⟧

    private
      single : ∀ {t} → Std t → Straight t
      single {t} st =
        (pos 1 , t) ∷ [] , (st ∷ []) ,
        sym (trans (cong (_⊕ 0v) (∙-one (e t))) (⊕-idʳ _))

    straighten-comb : (s : Comb) → All (λ p → Straight (proj₂ p)) s →
      ∃ λ l → All (λ p → Std (proj₂ p)) l × ⟦ s ⟧ ≡ ⟦ l ⟧
    straighten-comb [] [] = [] , [] , refl
    straighten-comb ((c , u) ∷ s) (( lu , oku , equ) ∷ ih) with straighten-comb s ih
    ... | ls , oks , eqs =
      scale c lu ++ ls , AllAppend c lu ls oku oks ,
      trans (cong₂ _⊕_ (cong (c ∙_) equ) eqs)
            (sym (trans (⟦++⟧ (scale c lu) ls) (cong (_⊕ ⟦ ls ⟧) (⟦scale⟧ c lu))))
      where
        AllAppend : ∀ c (a b : Comb) → All (λ p → Std (proj₂ p)) a → All (λ p → Std (proj₂ p)) b →
                    All (λ p → Std (proj₂ p)) (scale c a ++ b)
        AllAppend c [] b _ ok = ok
        AllAppend c (_ ∷ a) b (x ∷ oka) ok = x ∷ AllAppend c a b oka ok

    -- Every e t is a ℤ-combination of standard e s.
    straighten : WellFounded _≺_ → (∀ t → Std t ⊎ Step t) → ∀ t → Straight t
    straighten wf step t₀ = go t₀ (wf t₀)
      where
        mutual
          go : ∀ t → Acc _≺_ t → Straight t
          go t (acc rs) with step t
          ... | inj₁ st = single st
          ... | inj₂ (s , small , eq) with straighten-comb s (liftAll s small rs)
          ...   | l , ok , eql = l , ok , trans eq eql

          liftAll : ∀ {t} (s : Comb) → All (λ p → proj₂ p ≺ t) s →
                    (∀ {y} → y ≺ t → Acc _≺_ y) → All (λ p → Straight (proj₂ p)) s
          liftAll [] [] _ = []
          liftAll (p ∷ s) (x ∷ xs) r = go (proj₂ p) (r x) ∷ liftAll s xs r

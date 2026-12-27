{-# OPTIONS --safe --without-K #-}

-- Two facts about permutations of Fin m and the order of Fin m.
--
--   * `monotone-id`: a permutation that preserves a subset P ⊆ Fin m (both ways) and is strictly
--     increasing on P is the identity on P.  Strong induction on i ∈ P: the preimage x of i lies in
--     P; x < i contradicts the induction hypothesis g x = x, and i < x gives g i < i with g i ∈ P,
--     contradicting the induction hypothesis again.  With P = Fin m this is "an increasing
--     permutation of a finite chain is the identity".
--   * `sort`: an injective f : Fin k → Fin m is sorted by a permutation g of Fin k, i.e. f ∘ g is
--     strictly increasing (selection sort: g 0 is the position of the minimum, `insert zero`).
-- Together they give the uniqueness and existence halves of the shuffle factorisation
-- (Arithmetic.ShuffleTransversalGeneral).  Reference: Sagan, The Symmetric Group, 2nd ed., §1.1.

module Arithmetic.MonotonePermutation where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s)
open import Data.Fin.Base using (Fin; zero; suc; punchIn; _<_)
open import Data.Fin.Properties using (<-cmp; <-irrefl; <-trans; <⇒≢; punchIn-injective; punchInᵢ≢i)
import Data.Fin.Permutation as FP
open FP using (Permutation; _⟨$⟩ʳ_; _⟨$⟩ˡ_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Empty using (⊥-elim)
open import Induction.WellFounded using (Acc; acc)
open import Data.Fin.Induction using (<-wellFounded)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)

perm-inj : ∀ {m} (g : Permutation m m) {x y} → g ⟨$⟩ʳ x ≡ g ⟨$⟩ʳ y → x ≡ y
perm-inj g e = trans (sym (FP.inverseˡ g)) (trans (cong (g ⟨$⟩ˡ_) e) (FP.inverseˡ g))

module _ {m} (P : Fin m → Set) (g : Permutation m m)
         (pres  : ∀ i → P i → P (g ⟨$⟩ʳ i))
         (pres⁻ : ∀ i → P (g ⟨$⟩ʳ i) → P i)
         (mono  : ∀ i j → P i → P j → i < j → g ⟨$⟩ʳ i < g ⟨$⟩ʳ j) where

  private
    go : ∀ i → Acc _<_ i → P i → g ⟨$⟩ʳ i ≡ i
    go i (acc rs) Pi with <-cmp (g ⟨$⟩ˡ i) i
    ... | tri< x<i _ _ = ⊥-elim (<-irrefl (trans (sym (go x (rs x<i) Px)) (FP.inverseʳ g)) x<i)
      where
      x = g ⟨$⟩ˡ i
      Px : P x
      Px = pres⁻ x (subst P (sym (FP.inverseʳ g)) Pi)
    ... | tri≈ _ x≡i _ = trans (cong (g ⟨$⟩ʳ_) (sym x≡i)) (FP.inverseʳ g)
    ... | tri> _ _ i<x = ⊥-elim (<-irrefl (perm-inj g (go j (rs j<i) Pj)) j<i)
      where
      x = g ⟨$⟩ˡ i
      Px : P x
      Px = pres⁻ x (subst P (sym (FP.inverseʳ g)) Pi)
      j = g ⟨$⟩ʳ i
      Pj : P j
      Pj = pres i Pi
      j<i : j < i
      j<i = subst (j <_) (FP.inverseʳ g) (mono i x Pi Px i<x)

  monotone-id : ∀ i → P i → g ⟨$⟩ʳ i ≡ i
  monotone-id i = go i (<-wellFounded i)

------------------------------------------------------------------------
-- sorting

private
  min-index : ∀ {k m} (f : Fin (suc k) → Fin m) → (∀ {x y} → f x ≡ f y → x ≡ y) →
              ∃ λ i₀ → ∀ i → ¬ i ≡ i₀ → f i₀ < f i
  min-index {zero} f inj = zero , λ { zero ne → ⊥-elim (ne refl) }
  min-index {suc k} f inj with min-index (λ x → f (suc x)) (λ e → suc-inj (inj e))
    where suc-inj : ∀ {x y : Fin (suc k)} → suc x ≡ suc y → x ≡ y
          suc-inj refl = refl
  ... | i' , mn with <-cmp (f zero) (f (suc i'))
  ...   | tri< lt _ _ = zero , λ { zero ne → ⊥-elim (ne refl)
                                ; (suc j) _ → step j }
    where
    step : ∀ j → f zero < f (suc j)
    step j with <-cmp j i'
    ... | tri< _ ne _  = <-trans lt (mn j (λ e → ne e))
    ... | tri≈ _ e _   = subst (λ y → f zero < f (suc y)) (sym e) lt
    ... | tri> _ ne _  = <-trans lt (mn j ne)
  ...   | tri≈ _ e _ = ⊥-elim (case (inj e))
    where case : ∀ {A : Set} → zero ≡ suc i' → A
          case ()
  ...   | tri> _ _ gt = suc i' , λ { zero _ → gt
                                  ; (suc j) ne → mn j (λ e → ne (cong suc e)) }

sort : ∀ {k m} (f : Fin k → Fin m) → (∀ {x y} → f x ≡ f y → x ≡ y) →
       ∃ λ (g : Permutation k k) → ∀ i j → i < j → f (g ⟨$⟩ʳ i) < f (g ⟨$⟩ʳ j)
sort {zero}  f inj = FP.id , λ ()
sort {suc k} f inj with min-index f inj
... | i₀ , mn with sort (λ x → f (punchIn i₀ x)) (λ e → punchIn-injective i₀ _ _ (inj e))
...   | g' , mono' = FP.insert zero i₀ g' , mono
  where
  mono : ∀ i j → i < j → f (FP.insert zero i₀ g' ⟨$⟩ʳ i) < f (FP.insert zero i₀ g' ⟨$⟩ʳ j)
  mono zero (suc j) _ =
    subst (λ y → f i₀ < f y) (sym (FP.insert-punchIn zero i₀ g' j))
      (mn (punchIn i₀ (g' ⟨$⟩ʳ j)) (punchInᵢ≢i i₀ _))
  mono (suc i) (suc j) (s≤s i<j) =
    subst₂ _<_ (cong f (sym (FP.insert-punchIn zero i₀ g' i))) (cong f (sym (FP.insert-punchIn zero i₀ g' j)))
      (mono' i j i<j)

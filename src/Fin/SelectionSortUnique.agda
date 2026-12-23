{-# OPTIONS --safe --without-K #-}
-- Uniqueness of the sorted rearrangement.
--
-- If S sorts w and S′ sorts w ∘ π for a bijection π of Fin n, then S and S′ list the same values:
-- e S j ≡ e S′ j for every j : Fin n.
-- Core lemma: two nondecreasing sequences related by an injective reindexing of Fin n satisfy
-- f j ≤ g j.  The proof is a pigeonhole argument: the j+1 indices i ≤ j cannot all be sent below j, so
-- some i ≤ j has σ i ≥ j, whence f j ≤ f (σ i) = g i ≤ g j.  Applying the lemma in both directions gives equality.
module Fin.SelectionSortUnique where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _<_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ; inject≤)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Fin.SelectionSort
open import Function.Base using (_∘_)

Monotone : (ℕ → ℕ) → Set
Monotone f = ∀ {a b} → a ≤ b → f a ≤ f b

module _ {n : ℕ} (f g : ℕ → ℕ) (mf : Monotone f) (mg : Monotone g)
         (σ : Fin n → Fin n) (inj : ∀ {x y} → σ x ≡ σ y → x ≡ y)
         (rel : ∀ x → g (toℕ x) ≡ f (toℕ (σ x))) where

  -- Some index i ≤ j is sent to σ i ≥ j.
  witness : (j : Fin n) → ∃ λ i → (toℕ i ≤ toℕ j) × (toℕ j ≤ toℕ (σ i))
  witness j with FP.any? {P = λ i → (toℕ i ≤ toℕ j) × (toℕ j ≤ toℕ (σ i))}
                   (λ i → (toℕ i ℕP.≤? toℕ j) ×? (toℕ j ℕP.≤? toℕ (σ i)))
  ... | yes w = w
  ... | no none = ⊥-elim (clash (FP.pigeonhole (ℕP.n<1+n k) h))
    where
    k = toℕ j
    k<n : suc k ≤ n
    k<n = FP.toℕ<n j
    I : Fin (suc k) → Fin n
    I i = inject≤ i k<n
    I≤ : ∀ i → toℕ (I i) ≤ k
    I≤ i = P.subst (_≤ k) (P.sym (FP.toℕ-inject≤ i k<n)) (ℕ.s≤s⁻¹ (FP.toℕ<n i))
    below : ∀ i → toℕ (σ (I i)) < k
    below i = ℕP.≰⇒> (λ le → none (I i , I≤ i , le))
    h : Fin (suc k) → Fin k
    h i = Fin.fromℕ< (below i)
    clash : ∃ (λ a → ∃ λ b → (a Fin.< b) × (h a ≡ h b)) → _
    clash (a , b , a<b , eq) = ℕP.<-irrefl refl
      (P.subst (toℕ a <_) ab a<b)
      where
      σeq : σ (I a) ≡ σ (I b)
      σeq = FP.toℕ-injective (P.trans (P.sym (FP.toℕ-fromℕ< (below a))) (P.trans (P.cong toℕ eq) (FP.toℕ-fromℕ< (below b))))
      ab : toℕ b ≡ toℕ a
      ab = P.trans (P.sym (FP.toℕ-inject≤ b k<n)) (P.trans (P.cong toℕ (P.sym (inj σeq))) (FP.toℕ-inject≤ a k<n))

  reindex-≤ : ∀ j → f (toℕ j) ≤ g (toℕ j)
  reindex-≤ j with witness j
  ... | i , i≤j , j≤σi = ℕP.≤-trans (mf j≤σi)
      (ℕP.≤-trans (ℕP.≤-reflexive (P.sym (rel i))) (mg i≤j))

-- Permutation invariance of the sorted values.
module _ {n : ℕ} (w : Fin n → ℕ) (π π⁻¹ : Fin n → Fin n)
         (π⁻¹π : ∀ a → π⁻¹ (π a) ≡ a) (ππ⁻¹ : ∀ a → π (π⁻¹ a) ≡ a)
         (S : Sorting w) (S′ : Sorting (λ a → w (π a))) where

  -- e′ x = e (σ x) with σ = rank ∘ π ∘ pos′, and e x = e′ (τ x) with τ = rank′ ∘ π⁻¹ ∘ pos.
  σ τ : Fin n → Fin n
  σ x = rank S (π (pos S′ x))
  τ y = rank S′ (π⁻¹ (pos S y))

  rel-σ : ∀ x → e S′ (toℕ x) ≡ e S (toℕ (σ x))
  rel-σ x = P.trans (P.cong (e S′ ∘ toℕ) (P.sym (rank-pos S′ x)))
              (P.trans (P.sym (w-rank S′ (pos S′ x))) (w-rank S (π (pos S′ x))))

  rel-τ : ∀ y → e S (toℕ y) ≡ e S′ (toℕ (τ y))
  rel-τ y = P.trans (P.cong (e S ∘ toℕ) (P.sym (rank-pos S y)))
              (P.trans (P.sym (w-rank S (pos S y)))
                (P.trans (P.cong w (P.sym (ππ⁻¹ (pos S y)))) (w-rank S′ (π⁻¹ (pos S y)))))

  σ-inj : ∀ {x y} → σ x ≡ σ y → x ≡ y
  σ-inj {x} {y} eq = P.trans (P.sym (rank-pos S′ x)) (P.trans (P.cong (rank S′) pe) (rank-pos S′ y))
    where
    pe : pos S′ x ≡ pos S′ y
    pe = P.trans (P.sym (π⁻¹π _)) (P.trans (P.cong π⁻¹ (P.trans (P.sym (pos-rank S _)) (P.trans (P.cong (pos S) eq) (pos-rank S _)))) (π⁻¹π _))

  τ-inj : ∀ {x y} → τ x ≡ τ y → x ≡ y
  τ-inj {x} {y} eq = P.trans (P.sym (rank-pos S x)) (P.trans (P.cong (rank S) pe) (rank-pos S y))
    where
    pe : pos S x ≡ pos S y
    pe = P.trans (P.sym (ππ⁻¹ _)) (P.trans (P.cong π (P.trans (P.sym (pos-rank S′ _)) (P.trans (P.cong (pos S′) eq) (pos-rank S′ _)))) (ππ⁻¹ _))

  -- Uniqueness of the sorted rearrangement.
  sorted-values-unique : ∀ j → e S (toℕ j) ≡ e S′ (toℕ j)
  sorted-values-unique j = ℕP.≤-antisym
    (reindex-≤ (e S) (e S′) (mono S) (mono S′) σ σ-inj rel-σ′ j)
    (reindex-≤ (e S′) (e S) (mono S′) (mono S) τ τ-inj rel-τ′ j)
    where
    rel-σ′ : ∀ x → e S′ (toℕ x) ≡ e S (toℕ (σ x))
    rel-σ′ = rel-σ
    rel-τ′ : ∀ x → e S (toℕ x) ≡ e S′ (toℕ (τ x))
    rel-τ′ = rel-τ

{-# OPTIONS --safe --without-K #-}

-- A shuffle that keeps the first block inside the first block is the identity.
--
-- Let r be a permutation of Fin (a + b), strictly increasing on {i < a} and on {i ≥ a}
-- (Arithmetic.ShuffleFactorisation.Incr).  If r maps the first block into itself, then r is
-- the identity.  Equivalently, a shuffle r ≠ id sends some index i < a to a position a + j.
--   * `pres-back`  : if r maps {i < a} into itself, then r i < a implies i < a (pigeonhole:
--                    a + 1 indices cannot be sent injectively into a places);
--   * `shuffle-id` : r preserves both blocks, so r = id by uniqueness of the factorisation
--                    r ∘ id = id ∘ r (Arithmetic.ShuffleFactorisation.factor-unique);
--   * `shuffle-moves` : r ≠ id gives i, j with r (i ↑ˡ b) = a ↑ʳ j (decidable search).
-- Reference: Sagan, The Symmetric Group, 2nd ed., §1.1, §2.9.

module Arithmetic.ShuffleIdentity where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; _<_; _↑ˡ_; _↑ʳ_; splitAt; join)
open import Data.Fin.Properties using (pigeonhole; toℕ-fromℕ<; toℕ-↑ˡ; toℕ-↑ʳ; splitAt-↑ˡ; join-splitAt; <-irrefl; any?; _≟_; toℕ-injective; ↑ˡ-injective)
import Data.Fin.Permutation as FP
open FP using (Permutation; _⟨$⟩ʳ_)
open import Data.Nat.Base as ℕ using (ℕ; _+_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; ∃₂; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (¬?)

open import Arithmetic.MonotonePermutation using (perm-inj)
open import Arithmetic.ShuffleFactorisation using (A; Incr; IncrOn; BlockPres; factor-unique)

private
  -- positions below a are those of the form i ↑ˡ b
  splitA : ∀ a b (y : Fin (a + b)) → A a y → ∃ λ (i : Fin a) → y ≡ i ↑ˡ b
  splitA a b y Ay with splitAt a y in e
  ... | inj₁ i = i , trans (sym (join-splitAt a b y)) (cong (join a b) e)
  ... | inj₂ j = ⊥-elim (ℕP.<⇒≱ Ay (subst (a ℕ.≤_) (sym (trans (cong toℕ (trans (sym (join-splitAt a b y)) (cong (join a b) e))) (toℕ-↑ʳ a j))) (ℕP.m≤m+n a (toℕ j))))

  A-↑ˡ : ∀ a b (i : Fin a) → A a (i ↑ˡ b)
  A-↑ˡ a b i = subst (ℕ._< a) (sym (toℕ-↑ˡ i b)) (Data.Fin.Properties.toℕ<n i)

  A-↑ʳ : ∀ a b (j : Fin b) → ¬ A a (a ↑ʳ j)
  A-↑ʳ a b j h = ℕP.<⇒≱ h (subst (a ℕ.≤_) (sym (toℕ-↑ʳ a j)) (ℕP.m≤m+n a (toℕ j)))

-- pigeonhole: a + 1 indices cannot be injected into the a positions of the first block
pres-back : ∀ a b (f : Permutation (a + b) (a + b)) →
  (∀ y → A a y → A a (f ⟨$⟩ʳ y)) → ∀ x → A a (f ⟨$⟩ʳ x) → A a x
pres-back a b f pres x Afx with toℕ x ℕP.<? a
... | yes Ax = Ax
... | no ¬Ax = ⊥-elim (<-irrefl ij i<j)
  where
  h : Fin (ℕ.suc a) → Fin (a + b)
  h zero    = x
  h (suc k) = k ↑ˡ b

  prf : ∀ k → A a (f ⟨$⟩ʳ h k)
  prf zero    = Afx
  prf (suc k) = pres (k ↑ˡ b) (A-↑ˡ a b k)

  F : Fin (ℕ.suc a) → Fin a
  F k = fromℕ< (prf k)

  hinj : ∀ {i j} → h i ≡ h j → i ≡ j
  hinj {zero}  {zero}  _ = refl
  hinj {zero}  {suc k} e = ⊥-elim (¬Ax (subst (A a) (sym e) (A-↑ˡ a b k)))
  hinj {suc k} {zero}  e = ⊥-elim (¬Ax (subst (A a) e (A-↑ˡ a b k)))
  hinj {suc k} {suc l} e = cong suc (↑ˡ-injective b k l e)

  pg : ∃₂ λ i j → (i < j) × (F i ≡ F j)
  pg = pigeonhole (ℕP.n<1+n a) F

  i<j : proj₁ pg < proj₁ (proj₂ pg)
  i<j = proj₁ (proj₂ (proj₂ pg))

  ij : proj₁ pg ≡ proj₁ (proj₂ pg)
  ij = hinj (perm-inj f (toℕ-injective
         (trans (sym (toℕ-fromℕ< (prf (proj₁ pg))))
           (trans (cong toℕ (proj₂ (proj₂ (proj₂ pg)))) (toℕ-fromℕ< (prf (proj₁ (proj₂ pg))))))))

-- A block-increasing permutation that maps the first block into itself is the identity.
shuffle-id : ∀ a b (r : Permutation (a + b) (a + b)) → Incr a (r ⟨$⟩ʳ_) →
  (∀ y → A a y → A a (r ⟨$⟩ʳ y)) → ∀ x → r ⟨$⟩ʳ x ≡ x
shuffle-id a b r incr pres x = sym (proj₁ (factor-unique a FP.id r r FP.id idIncr incr bp bpId (λ _ → refl)) x)
  where
  idIncr : Incr a (FP.id {n = a + b} ⟨$⟩ʳ_)
  idIncr = (λ _ _ _ _ lt → lt) , (λ _ _ _ _ lt → lt)

  bpId : BlockPres a (FP.id {n = a + b} ⟨$⟩ʳ_)
  bpId i = (λ Ai → Ai) , (λ Ai → Ai)

  bp : BlockPres a (r ⟨$⟩ʳ_)
  bp i = pres i , pres-back a b r pres i

-- A shuffle different from the identity sends some index i < a to a position a + j.
shuffle-moves : ∀ a b (r : Permutation (a + b) (a + b)) → Incr a (r ⟨$⟩ʳ_) →
  ¬ (∀ x → r ⟨$⟩ʳ x ≡ x) → ∃₂ λ (i : Fin a) (j : Fin b) → r ⟨$⟩ʳ (i ↑ˡ b) ≡ a ↑ʳ j
shuffle-moves a b r incr nid with any? (λ i → any? (λ j → (r ⟨$⟩ʳ (i ↑ˡ b)) ≟ (a ↑ʳ j)))
... | yes (i , j , e) = i , j , e
... | no ne = ⊥-elim (nid (shuffle-id a b r incr pres))
  where
  pres : ∀ y → A a y → A a (r ⟨$⟩ʳ y)
  pres y Ay with splitA a b y Ay
  ... | i , refl with splitAt a (r ⟨$⟩ʳ (i ↑ˡ b)) in e
  ...   | inj₁ i' = subst (A a) (sym (trans (sym (join-splitAt a b _)) (cong (join a b) e))) (A-↑ˡ a b i')
  ...   | inj₂ j = ⊥-elim (ne (i , j , trans (sym (join-splitAt a b _)) (cong (join a b) e)))

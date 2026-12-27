{-# OPTIONS --safe --without-K #-}

-- Unique factorisation S_{a+b} = Sh(a,b) · (S_a × S_b), as functions on Fin (a+b).
--
-- Write A i for "i lies in the first block", toℕ i < a.  A permutation h is block-preserving if
-- A (h i) ⇔ A i (h ∈ S_a × S_b), and a function r is block-increasing if it is strictly
-- increasing on {i | A i} and on {i | ¬ A i} (r ∈ Sh(a,b), the shuffles).  Then
--   * `factor-unique`: r ∘ h = r' ∘ h' with r, r' block-increasing and h, h' block-preserving
--     forces r = r' and h = h'.  Proof: γ = r'⁻¹ r = h' h⁻¹ preserves each block and is increasing
--     on it, so it is the identity (Arithmetic.MonotonePermutation.monotone-id).
--   * `factor-exists`: every ρ is r ∘ h.  Proof: sort the injective restrictions of ρ to the two
--     blocks (Arithmetic.MonotonePermutation.sort); h⁻¹ is the resulting block permutation.
-- References: Sagan, The Symmetric Group, 2nd ed., §1.1 and §2.9 (S_n = Sh · S_λ, Young's
-- rule); Stanley, Enumerative Combinatorics 1, Prop. 1.3.17 (shuffles / multiset permutations).

module Arithmetic.ShuffleFactorisation where

open import Data.Nat.Base as ℕ using (ℕ; _+_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; _↑ˡ_; _↑ʳ_; splitAt; join)
open import Data.Fin.Properties using (<-cmp; <-irrefl; <-trans; toℕ-↑ˡ; toℕ-↑ʳ; toℕ<n; splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt; splitAt-join; ↑ˡ-injective; ↑ʳ-injective)
import Data.Nat.Properties as ℕP
import Data.Fin.Permutation as FP
open FP using (Permutation; _⟨$⟩ʳ_; _⟨$⟩ˡ_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_)
import Relation.Nullary.Decidable as Dec
open import Arithmetic.MonotonePermutation using (monotone-id; sort; perm-inj)

A : ∀ {m} (a : ℕ) → Fin m → Set
A a i = toℕ i ℕ.< a

BlockPres : ∀ {m} (a : ℕ) → (Fin m → Fin m) → Set
BlockPres a f = ∀ i → (A a i → A a (f i)) × (A a (f i) → A a i)

IncrOn : ∀ {m} → (Fin m → Set) → (Fin m → Fin m) → Set
IncrOn P f = ∀ i j → P i → P j → i < j → f i < f j

Incr : ∀ {m} (a : ℕ) → (Fin m → Fin m) → Set
Incr a f = IncrOn (A a) f × IncrOn (λ i → ¬ A a i) f

------------------------------------------------------------------------
-- uniqueness

private
  reflect : ∀ {m} (P : Fin m → Set) (f : Permutation m m) → IncrOn P (f ⟨$⟩ʳ_) →
            ∀ x y → P x → P y → f ⟨$⟩ʳ x < f ⟨$⟩ʳ y → x < y
  reflect P f mono x y Px Py lt with <-cmp x y
  ... | tri< x<y _ _ = x<y
  ... | tri≈ _ e _   = ⊥-elim (<-irrefl (cong (f ⟨$⟩ʳ_) e) lt)
  ... | tri> _ _ y<x = ⊥-elim (<-irrefl refl (<-trans lt (mono y x Py Px y<x)))

  -- γ = r'⁻¹ ∘ r preserving P and the two monotonicities give r = r' on P
  id-on : ∀ {m} (P : Fin m → Set) (r r' : Permutation m m) → IncrOn P (r ⟨$⟩ʳ_) → IncrOn P (r' ⟨$⟩ʳ_) →
          (∀ x → P x → P (r' ⟨$⟩ˡ (r ⟨$⟩ʳ x))) → (∀ x → P (r' ⟨$⟩ˡ (r ⟨$⟩ʳ x)) → P x) →
          ∀ x → P x → r ⟨$⟩ʳ x ≡ r' ⟨$⟩ʳ x
  id-on P r r' mr mr' pres pres⁻ x Px = trans (sym (FP.inverseʳ r')) (cong (r' ⟨$⟩ʳ_) γx)
    where
    γ : Permutation _ _
    γ = r FP.∘ₚ FP.flip r'
    γx : r' ⟨$⟩ˡ (r ⟨$⟩ʳ x) ≡ x
    γx = monotone-id P γ pres pres⁻ mono x Px
      where
      mono : IncrOn P (γ ⟨$⟩ʳ_)
      mono i j Pi Pj i<j =
        reflect P r' mr' _ _ (pres i Pi) (pres j Pj)
          (subst₂ _<_ (sym (FP.inverseʳ r')) (sym (FP.inverseʳ r')) (mr i j Pi Pj i<j))

factor-unique : ∀ {m} (a : ℕ) (r r' h h' : Permutation m m) →
  Incr a (r ⟨$⟩ʳ_) → Incr a (r' ⟨$⟩ʳ_) → BlockPres a (h ⟨$⟩ʳ_) → BlockPres a (h' ⟨$⟩ʳ_) →
  (∀ x → r ⟨$⟩ʳ (h ⟨$⟩ʳ x) ≡ r' ⟨$⟩ʳ (h' ⟨$⟩ʳ x)) →
  (∀ x → r ⟨$⟩ʳ x ≡ r' ⟨$⟩ʳ x) × (∀ x → h ⟨$⟩ʳ x ≡ h' ⟨$⟩ʳ x)
factor-unique a r r' h h' (rA , rN) (r'A , r'N) hp h'p e = rr , hh
  where
  -- γ (h y) = h' y
  γh : ∀ y → r' ⟨$⟩ˡ (r ⟨$⟩ʳ (h ⟨$⟩ʳ y)) ≡ h' ⟨$⟩ʳ y
  γh y = trans (cong (r' ⟨$⟩ˡ_) (e y)) (FP.inverseˡ r')

  -- γ x = h' (h⁻¹ x), and A is preserved by h⁻¹ and h'
  γ-eq : ∀ x → r' ⟨$⟩ˡ (r ⟨$⟩ʳ x) ≡ h' ⟨$⟩ʳ (h ⟨$⟩ˡ x)
  γ-eq x = trans (cong (λ z → r' ⟨$⟩ˡ (r ⟨$⟩ʳ z)) (sym (FP.inverseʳ h))) (γh (h ⟨$⟩ˡ x))

  pres : ∀ x → A a x → A a (r' ⟨$⟩ˡ (r ⟨$⟩ʳ x))
  pres x Ax = subst (A a) (sym (γ-eq x))
    (proj₁ (h'p _) (proj₂ (hp (h ⟨$⟩ˡ x)) (subst (A a) (sym (FP.inverseʳ h)) Ax)))

  pres⁻ : ∀ x → A a (r' ⟨$⟩ˡ (r ⟨$⟩ʳ x)) → A a x
  pres⁻ x Ax = subst (A a) (FP.inverseʳ h)
    (proj₁ (hp (h ⟨$⟩ˡ x)) (proj₂ (h'p _) (subst (A a) (γ-eq x) Ax)))

  presN : ∀ x → ¬ A a x → ¬ A a (r' ⟨$⟩ˡ (r ⟨$⟩ʳ x))
  presN x n y = n (pres⁻ x y)

  presN⁻ : ∀ x → ¬ A a (r' ⟨$⟩ˡ (r ⟨$⟩ʳ x)) → ¬ A a x
  presN⁻ x n y = n (pres x y)

  rr : ∀ x → r ⟨$⟩ʳ x ≡ r' ⟨$⟩ʳ x
  rr x with <-cmp' x
    where <-cmp' : ∀ (x : Fin _) → A a x ⊎ ¬ A a x
          <-cmp' x = dec (toℕ x) a
            where dec : ∀ n k → n ℕ.< k ⊎ ¬ n ℕ.< k
                  dec n k with n ℕP.<? k
                  ... | Dec.yes p = inj₁ p
                  ... | Dec.no  p = inj₂ p
  ... | inj₁ Ax = id-on (A a) r r' rA r'A pres pres⁻ x Ax
  ... | inj₂ Nx = id-on (λ i → ¬ A a i) r r' rN r'N presN presN⁻ x Nx

  hh : ∀ x → h ⟨$⟩ʳ x ≡ h' ⟨$⟩ʳ x
  hh x = perm-inj r' (trans (trans (sym (rr (h ⟨$⟩ʳ x))) (e x)) refl)

------------------------------------------------------------------------
-- existence

private
  -- block sum of permutations, through Fin (a + b) ↔ Fin a ⊎ Fin b
  sumPerm : ∀ {a b} → Permutation a a → Permutation b b → Permutation (a + b) (a + b)
  sumPerm {a} {b} g₁ g₂ = flip+ ↔-∘ ((g₁ ⊎-↔ g₂) ↔-∘ +↔⊎)
    where
    open import Function.Construct.Composition using (_↔-∘_)
    open import Data.Sum.Function.Propositional using (_⊎-↔_)
    open import Data.Fin.Properties using (+↔⊎)
    open import Function.Properties.Inverse using (↔-sym)
    flip+ = ↔-sym (+↔⊎ {a} {b})

  sum-↑ˡ : ∀ {a b} (g₁ : Permutation a a) (g₂ : Permutation b b) (k : Fin a) →
           sumPerm g₁ g₂ ⟨$⟩ʳ (k ↑ˡ b) ≡ (g₁ ⟨$⟩ʳ k) ↑ˡ b
  sum-↑ˡ {a} {b} g₁ g₂ k = cong (λ s → join a b (map (g₁ ⟨$⟩ʳ_) (g₂ ⟨$⟩ʳ_) s)) (splitAt-↑ˡ a k b)

  sum-↑ʳ : ∀ {a b} (g₁ : Permutation a a) (g₂ : Permutation b b) (k : Fin b) →
           sumPerm g₁ g₂ ⟨$⟩ʳ (a ↑ʳ k) ≡ a ↑ʳ (g₂ ⟨$⟩ʳ k)
  sum-↑ʳ {a} {b} g₁ g₂ k = cong (λ s → join a b (map (g₁ ⟨$⟩ʳ_) (g₂ ⟨$⟩ʳ_) s)) (splitAt-↑ʳ a b k)

  view : ∀ a b (i : Fin (a + b)) → (∃ λ k → i ≡ k ↑ˡ b) ⊎ (∃ λ k → i ≡ a ↑ʳ k)
  view a b i = go (splitAt a i) (join-splitAt a b i)
    where
    go : ∀ s → join a b s ≡ i → (∃ λ k → i ≡ k ↑ˡ b) ⊎ (∃ λ k → i ≡ a ↑ʳ k)
    go (inj₁ k) e = inj₁ (k , sym e)
    go (inj₂ k) e = inj₂ (k , sym e)

  A-left : ∀ {a b} (k : Fin a) → A a (k ↑ˡ b)
  A-left {a} {b} k = subst (ℕ._< a) (sym (toℕ-↑ˡ k b)) (toℕ<n k)

  A-right : ∀ {a b} (k : Fin b) → ¬ A a (a ↑ʳ k)
  A-right {a} k lt = ℕP.<⇒≱ (subst (ℕ._< a) (toℕ-↑ʳ a k) lt) (ℕP.m≤m+n a (toℕ k))

  sum-pres : ∀ {a b} (g₁ : Permutation a a) (g₂ : Permutation b b) → BlockPres a (sumPerm g₁ g₂ ⟨$⟩ʳ_)
  sum-pres {a} {b} g₁ g₂ i with view a b i
  ... | inj₁ (k , refl) = (λ _ → subst (A a) (sym (sum-↑ˡ g₁ g₂ k)) (A-left _)) , (λ _ → A-left k)
  ... | inj₂ (k , refl) = (λ Ai → ⊥-elim (A-right k Ai)) ,
                          (λ Ai → ⊥-elim (A-right (g₂ ⟨$⟩ʳ k) (subst (A a) (sum-↑ʳ g₁ g₂ k) Ai)))

factor-exists : ∀ a b (ρ : Permutation (a + b) (a + b)) →
  ∃ λ (r : Permutation (a + b) (a + b)) → ∃ λ (h : Permutation (a + b) (a + b)) →
    Incr a (r ⟨$⟩ʳ_) × BlockPres a (h ⟨$⟩ʳ_) × (∀ x → ρ ⟨$⟩ʳ x ≡ r ⟨$⟩ʳ (h ⟨$⟩ʳ x))
factor-exists a b ρ with sort (λ k → ρ ⟨$⟩ʳ (k ↑ˡ b)) (λ e → ↑ˡ-injective b _ _ (perm-inj ρ e))
                       | sort (λ k → ρ ⟨$⟩ʳ (a ↑ʳ k)) (λ e → ↑ʳ-injective a _ _ (perm-inj ρ e))
... | g₁ , m₁ | g₂ , m₂ = r , FP.flip G , (incrA , incrN) , bp , back
  where
  G : Permutation (a + b) (a + b)
  G = sumPerm g₁ g₂
  r : Permutation (a + b) (a + b)
  r = G FP.∘ₚ ρ

  incrA : IncrOn (A a) (r ⟨$⟩ʳ_)
  incrA i j Ai Aj i<j with view a b i | view a b j
  ... | inj₁ (k , refl) | inj₁ (k' , refl) =
    subst₂ _<_ (cong (ρ ⟨$⟩ʳ_) (sym (sum-↑ˡ g₁ g₂ k))) (cong (ρ ⟨$⟩ʳ_) (sym (sum-↑ˡ g₁ g₂ k')))
      (m₁ k k' (subst₂ ℕ._<_ (toℕ-↑ˡ k b) (toℕ-↑ˡ k' b) i<j))
  ... | inj₂ (k , refl) | _ = ⊥-elim (A-right k Ai)
  ... | inj₁ _ | inj₂ (k' , refl) = ⊥-elim (A-right k' Aj)

  incrN : IncrOn (λ i → ¬ A a i) (r ⟨$⟩ʳ_)
  incrN i j Ni Nj i<j with view a b i | view a b j
  ... | inj₂ (k , refl) | inj₂ (k' , refl) =
    subst₂ _<_ (cong (ρ ⟨$⟩ʳ_) (sym (sum-↑ʳ g₁ g₂ k))) (cong (ρ ⟨$⟩ʳ_) (sym (sum-↑ʳ g₁ g₂ k')))
      (m₂ k k' (ℕP.+-cancelˡ-< a _ _ (subst₂ ℕ._<_ (toℕ-↑ʳ a k) (toℕ-↑ʳ a k') i<j)))
  ... | inj₁ (k , refl) | _ = ⊥-elim (Ni (A-left k))
  ... | inj₂ _ | inj₁ (k' , refl) = ⊥-elim (Nj (A-left k'))

  bp : BlockPres a (FP.flip G ⟨$⟩ʳ_)
  bp x = (λ Ax → proj₂ (sum-pres g₁ g₂ y) (subst (A a) (sym (FP.inverseʳ G)) Ax)) ,
         (λ Ay → subst (A a) (FP.inverseʳ G) (proj₁ (sum-pres g₁ g₂ y) Ay))
    where y = G ⟨$⟩ˡ x

  back : ∀ x → ρ ⟨$⟩ʳ x ≡ r ⟨$⟩ʳ (FP.flip G ⟨$⟩ʳ x)
  back x = cong (ρ ⟨$⟩ʳ_) (sym (FP.inverseʳ G))

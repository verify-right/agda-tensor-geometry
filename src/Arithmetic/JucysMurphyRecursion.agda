{-# OPTIONS --safe --without-K #-}
-- Jucys–Murphy recursion, in the form that needs no group algebra.
--
-- The Jucys–Murphy element X_m = Σ_{j<m} (j m) of ℤ[S_n] is represented by the list of its transpositions,
-- `jm m = (0 m) ∷ … ∷ (m−1 m)`.  Permutations act as functions ℕ → ℕ and are compared pointwise (no extensionality).
-- Theorem `recursion`: with s = (m m+1),
--   jm (m+1) = s ∷ (s ∘ _ ∘ s applied termwise to jm m),
-- i.e. X_{m+1} = s X_m s + s, because s (j m) s = (j m+1) for j < m.  Both sides are lists of permutations, and the
-- equality is the pointwise equality of the evaluated lists (`_≈ₗ_`).
-- Not proved here: that the X_m commute, and that they act on the Young basis with eigenvalue = content
-- (Okounkov–Vershik, Selecta Math. 2 (1996), Thm. 5.1; Murphy, J. Algebra 69 (1981)); see reports/S8cd-blocker.md.
module Arithmetic.JucysMurphyRecursion where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_)
open import Data.Nat.Properties using (_≟_; <⇒≢; <-trans; n<1+n; <⇒≤; ≤-refl)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Binary.Pointwise using (Pointwise)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality

Perm : Set
Perm = ℕ → ℕ

-- the transposition (a b)
tr : ℕ → ℕ → Perm
tr a b x with x ≟ a
... | yes _ = b
... | no _ with x ≟ b
...   | yes _ = a
...   | no _ = x

-- X_m as a list of permutations: (j m) for j = m−1, …, 0
jm : ℕ → List Perm
jm₀ : ℕ → ℕ → List Perm
jm₀ zero m = []
jm₀ (suc j) m = tr j m ∷ jm₀ j m
jm m = jm₀ m m

-- pointwise equality of permutations, and of lists of permutations
_≈_ : Perm → Perm → Set
f ≈ g = ∀ x → f x ≡ g x

_≈ₗ_ : List Perm → List Perm → Set
_≈ₗ_ = Pointwise _≈_

-- conjugation by s
conj : Perm → Perm → Perm
conj s f = s ∘ f ∘ s

private
  tr-l : ∀ a b → tr a b a ≡ b
  tr-l a b with a ≟ a
  ... | yes _ = refl
  ... | no a≢a = ⊥-elim (a≢a refl)

  tr-r : ∀ a b → b ≢ a → tr a b b ≡ a
  tr-r a b b≢a with b ≟ a
  ... | yes e = ⊥-elim (b≢a e)
  ... | no _ with b ≟ b
  ...   | yes _ = refl
  ...   | no b≢b = ⊥-elim (b≢b refl)

  tr-o : ∀ a b x → x ≢ a → x ≢ b → tr a b x ≡ x
  tr-o a b x x≢a x≢b with x ≟ a
  ... | yes e = ⊥-elim (x≢a e)
  ... | no _ with x ≟ b
  ...   | yes e = ⊥-elim (x≢b e)
  ...   | no _ = refl

  sm≢m : ∀ m → suc m ≢ m
  sm≢m m e = <⇒≢ (n<1+n m) (sym e)

  caseJ : ∀ j m → j < m → conj (tr m (suc m)) (tr j m) j ≡ tr j (suc m) j
  caseJ j m j<m =
    trans (cong (tr m (suc m)) (trans (cong (tr j m) (tr-o m (suc m) j (<⇒≢ j<m) j≢sm)) (tr-l j m)))
      (trans (tr-l m (suc m)) (sym (tr-l j (suc m))))
    where j≢sm = <⇒≢ (<-trans j<m (n<1+n m))

  caseM : ∀ j m → j < m → conj (tr m (suc m)) (tr j m) m ≡ tr j (suc m) m
  caseM j m j<m =
    trans (cong (tr m (suc m)) (trans (cong (tr j m) (tr-l m (suc m))) (tr-o j m (suc m) (λ e → j≢sm (sym e)) (sm≢m m))))
      (trans (tr-r m (suc m) (sm≢m m)) (sym (tr-o j (suc m) m (λ e → <⇒≢ j<m (sym e)) (<⇒≢ (n<1+n m)))))
    where j≢sm = <⇒≢ (<-trans j<m (n<1+n m))

  caseS : ∀ j m → j < m → conj (tr m (suc m)) (tr j m) (suc m) ≡ tr j (suc m) (suc m)
  caseS j m j<m =
    trans (cong (tr m (suc m)) (trans (cong (tr j m) (tr-r m (suc m) (sm≢m m))) (tr-r j m (λ e → <⇒≢ j<m (sym e)))))
      (trans (tr-o m (suc m) j (<⇒≢ j<m) j≢sm) (sym (tr-r j (suc m) (λ e → j≢sm (sym e)))))
    where j≢sm = <⇒≢ (<-trans j<m (n<1+n m))

  P : ℕ → ℕ → ℕ → Set
  P j m x = conj (tr m (suc m)) (tr j m) x ≡ tr j (suc m) x

  lemma : ∀ j m x → j < m → P j m x
  lemma j m x j<m = go (x ≟ j) (x ≟ m) (x ≟ suc m)
    where
    go : Dec (x ≡ j) → Dec (x ≡ m) → Dec (x ≡ suc m) → P j m x
    go (yes e) _ _ = subst (P j m) (sym e) (caseJ j m j<m)
    go (no _) (yes e) _ = subst (P j m) (sym e) (caseM j m j<m)
    go (no _) (no _) (yes e) = subst (P j m) (sym e) (caseS j m j<m)
    go (no x≢j) (no x≢m) (no x≢sm) =
      trans (cong (tr m (suc m)) (trans (cong (tr j m) (tr-o m (suc m) x x≢m x≢sm)) (tr-o j m x x≢j x≢m)))
        (trans (tr-o m (suc m) x x≢m x≢sm) (sym (tr-o j (suc m) x x≢j x≢sm)))

-- Termwise conjugation of the first j terms (j ≤ m) of X_m by s = (m m+1) gives the first j terms of X_{m+1}.
conj-jm₀ : ∀ j m → j ≤ m → jm₀ j (suc m) ≈ₗ map (conj (tr m (suc m))) (jm₀ j m)
conj-jm₀ zero m _ = Pointwise.[]
conj-jm₀ (suc j) m sj≤m =
  (λ x → sym (lemma j m x sj≤m)) Pointwise.∷ conj-jm₀ j m (<⇒≤ sj≤m)

-- X_{m+1} = s X_m s + s, with s = (m m+1).
recursion : ∀ m → jm (suc m) ≈ₗ (tr m (suc m) ∷ map (conj (tr m (suc m))) (jm m))
recursion m = (λ x → refl) Pointwise.∷ conj-jm₀ m m ≤-refl

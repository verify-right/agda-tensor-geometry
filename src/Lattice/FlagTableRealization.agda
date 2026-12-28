{-# OPTIONS --safe --without-K #-}
-- Intersection dimensions of two complete flags form a flag table.
--
-- A decreasing flag in 𝔽ⁿ is given by one equation per step: F₀ = 𝔽ⁿ, F_{i+1} = F_i ∩ ker α_i. It is complete when
-- dim F_i + i = n. For complete flags F, G the table R(i, j) = dim(F_i ∩ G_j) satisfies `Lattice.PermutationTable.Table`
-- (`flag-table`), so it is the rank table of a permutation (`PermutationTable`), and every permutation arises
-- (`Presentation.CoordinateKernel`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Lattice.FlagTableRealization {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (n≤0⇒n≡0; ≤-trans; ≤-reflexive; ≤-refl; +-cancelʳ-≡; ≤-total; ≤⇒≤′)
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import LinearAlgebra.FlagTable isField inverse nontrivial using (two-flag)
open import Lattice.PermutationTable using (Table)

-- Number of equations after i steps.
rows : ℕ → ℕ
rows zero = 0
rows (suc i) = rows i + 1

-- Equations of F_i: the first i steps.
eqs : ∀ {n} → (ℕ → Matrix 1 n) → (i : ℕ) → Matrix (rows i) n
eqs α zero = λ ()
eqs α (suc i) = vcat (eqs α i) (α i)

dimF : ∀ {n} → (ℕ → Matrix 1 n) → ℕ → ℕ
dimF α i = Solve.nullity (eqs α i)

Complete : ∀ {n} → (ℕ → Matrix 1 n) → Set
Complete {n} α = ∀ i → i ≤ n → dimF α i + i ≡ n

table : ∀ {n} → (α β : ℕ → Matrix 1 n) → ℕ → ℕ → ℕ
table α β i j = Solve.nullity (vcat (eqs α i) (eqs β j))

module _ {n} (α β : ℕ → Matrix 1 n) (cα : Complete α) (cβ : Complete β) where

  private
    left-le : ∀ {a b} (U : Matrix a n) (V : Matrix b n) → Solve.nullity (vcat U V) ≤ Solve.nullity U
    left-le U V = nullity-mono (vcat U V) U (λ v k → proj₁ (Equivalence.to (stack-kernel U V v) k))
    right-le : ∀ {a b} (U : Matrix a n) (V : Matrix b n) → Solve.nullity (vcat U V) ≤ Solve.nullity V
    right-le U V = nullity-mono (vcat U V) V (λ v k → proj₂ (Equivalence.to (stack-kernel U V v) k))

    zero-dim : ∀ γ → Complete γ → dimF γ n ≡ 0
    zero-dim γ c = +-cancelʳ-≡ n (dimF γ n) 0 (c n ≤-refl)

  flag-table : Table n (table α β)
  flag-table = record
    { right0 = λ i → n≤0⇒n≡0 (≤-trans (right-le (eqs α i) (eqs β n)) (≤-reflexive (zero-dim β cβ)))
    ; down0 = λ j → n≤0⇒n≡0 (≤-trans (left-le (eqs α n) (eqs β j)) (≤-reflexive (zero-dim α cα)))
    ; left = λ i i≤n → trans (cong (_+ i) (same-kernel (vcat (eqs α i) (eqs β 0)) (eqs α i)
        (λ x k → proj₁ (Equivalence.to (stack-kernel (eqs α i) (eqs β 0) x) k))
        (λ x k → Equivalence.from (stack-kernel (eqs α i) (eqs β 0) x) (k , λ ())))) (cα i i≤n)
    ; top = λ j j≤n → trans (cong (_+ j) (same-kernel (vcat (eqs α 0) (eqs β j)) (eqs β j)
        (λ x k → proj₂ (Equivalence.to (stack-kernel (eqs α 0) (eqs β j) x) k))
        (λ x k → Equivalence.from (stack-kernel (eqs α 0) (eqs β j) x) ((λ ()) , k)))) (cβ j j≤n)
    ; submod = λ i j _ _ → two-flag (eqs α i) (α i) (eqs β j) (β j) }

  -- F_j ⊆ F_i for i ≤ j.
  private
    nested : ∀ (γ : ℕ → Matrix 1 n) {i j} → i ≤′ j → ∀ x → Kernel (eqs γ j) x → Kernel (eqs γ i) x
    nested γ ≤′-refl x k = k
    nested γ (≤′-step {n = m} le) x k = nested γ le x (proj₁ (Equivalence.to (stack-kernel (eqs γ m) (γ m) x) k))

  -- Equal flags give the largest table: with rank tables ordered entrywise, the identity permutation (G = F) is the
  -- minimum of the Bruhat order (the order being taken as: u ≤ v iff the rank table of v is entrywise ≤ that of u).
  self-minimum : ∀ i j → i ≤ n → j ≤ n → table α β i j ≤ table α α i j
  self-minimum i j i≤n j≤n with ≤-total i j
  ... | inj₁ i≤j = ≤-trans (right-le (eqs α i) (eqs β j)) (≤-reflexive (trans same
        (sym (same-kernel (vcat (eqs α i) (eqs α j)) (eqs α j)
          (λ x k → proj₂ (Equivalence.to (stack-kernel (eqs α i) (eqs α j) x) k))
          (λ x k → Equivalence.from (stack-kernel (eqs α i) (eqs α j) x) (nested α (≤⇒≤′ i≤j) x k , k))))))
    where
    same : dimF β j ≡ dimF α j
    same = +-cancelʳ-≡ j (dimF β j) (dimF α j) (trans (cβ j j≤n) (sym (cα j j≤n)))
  ... | inj₂ j≤i = ≤-trans (left-le (eqs α i) (eqs β j)) (≤-reflexive
        (sym (same-kernel (vcat (eqs α i) (eqs α j)) (eqs α i)
          (λ x k → proj₁ (Equivalence.to (stack-kernel (eqs α i) (eqs α j) x) k))
          (λ x k → Equivalence.from (stack-kernel (eqs α i) (eqs α j) x) (k , nested α (≤⇒≤′ j≤i) x k)))))

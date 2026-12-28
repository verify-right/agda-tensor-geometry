{-# OPTIONS --safe --without-K #-}
-- Every complete flag is given by one equation per step.
--
-- Let F_i = ker H_i (i ≤ n) with any number of equations H_i, F_{i+1} ⊆ F_i and dim F_i + i = n. Then there are rows α_i with
-- ker (eqs α i) = F_i for all i ≤ n (`flag-equations`), where `eqs` stacks the first i rows
-- (`FlagTableRealization`). α_i is a row of H_{i+1} not vanishing on F_i; it exists because dim drops.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Lattice.FlagEquations {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators)
open import LinearAlgebra.KernelFactor isField inverse nontrivial using (kernel-factor)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-sym; ∙-assoc; ∙-congʳ; zero-left)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stack-kernel)
open import Matrix.Concat using (vcat)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.KernelEquality isField inverse nontrivial using (kernel-⊇)
open import Lattice.FlagTableRealization isField inverse nontrivial using (rows; eqs; dimF; Complete; table)

module _ {n} (p : ℕ → ℕ) (H : ∀ i → Matrix (p i) n)
         (nest : ∀ i → i < n → ∀ x → Kernel (H (suc i)) x → Kernel (H i) x)
         (dim : ∀ i → i ≤ n → Solve.nullity (H i) + i ≡ n) where

  private
    -- Some row of H_{i+1} is nonzero on F_i.
    Witness : ℕ → Set
    Witness i = Σ (Fin (p (suc i))) λ a → Σ (Fin (Solve.nullity (H i))) λ k → (H (suc i) ∙ K (H i)) a k ≢ 𝟘

    witness : ∀ i → i < n → Witness i
    witness i i<n with any? (λ a → any? (λ k → ¬? ((H (suc i) ∙ K (H i)) a k ≟ 𝟘)))
    ... | yes w = w
    ... | no none = ⊥-elim (NP.<-irrefl refl (NP.≤-trans (NP.≤-reflexive strict) le))
      where
      vanish : ∀ a k → (H (suc i) ∙ K (H i)) a k ≡ 𝟘
      vanish a k with (H (suc i) ∙ K (H i)) a k ≟ 𝟘
      ... | yes e = e
      ... | no ne = ⊥-elim (none (a , k , ne))
      back : ∀ x → Kernel (H i) x → Kernel (H (suc i)) x
      back x kx a = trans (∙-congʳ (H (suc i)) factor a zero)
        (trans (≈-sym (∙-assoc (H (suc i)) (K (H i)) Y) a zero) (zero-left Y vanish a zero))
        where
        X : Matrix n 1
        X j _ = x j
        Y = Coord (H i) ∙ X
        factor : X ≈ (K (H i) ∙ Y)
        factor = kernel-factor (H i) X (λ l _ → kx l)
      strict : suc (Solve.nullity (H (suc i))) ≡ Solve.nullity (H i)
      strict = NP.+-cancelʳ-≡ i _ _ (trans (sym (NP.+-suc (Solve.nullity (H (suc i))) i)) (trans (dim (suc i) i<n) (sym (dim i (NP.<⇒≤ i<n)))))
      le : Solve.nullity (H i) ≤ Solve.nullity (H (suc i))
      le = nullity-mono (H i) (H (suc i)) back

    pick : ∀ i → Dec (i < n) → Matrix 1 n
    pick i (yes i<n) = λ _ → H (suc i) (proj₁ (witness i i<n))
    pick i (no _) = λ _ _ → 𝟘

  -- The chosen equations.
  α : ℕ → Matrix 1 n
  α i = pick i (i NP.<? n)

  private
    -- α_i is a row of H_{i+1} that does not vanish on F_i.
    pick-spec : ∀ i (i<n : i < n) (d : Dec (i < n)) →
      (∀ x → Kernel (H (suc i)) x → Kernel (pick i d) x) × ¬ (∀ x → Kernel (H i) x → Kernel (pick i d) x)
    pick-spec i i<n (no ¬lt) = ⊥-elim (¬lt i<n)
    pick-spec i _ (yes i<n) =
        (λ x kx _ → kx (proj₁ w))
      , (λ all → proj₂ (proj₂ w) (all (λ j → K (H i) j (proj₁ (proj₂ w))) (λ l → kernel-generators (H i) l (proj₁ (proj₂ w))) zero))
      where w = witness i i<n

  private
    empty-dim : Solve.nullity (eqs {n} α 0) ≡ n
    empty-dim = trans (sym (cong (_+ Solve.nullity (eqs α 0)) (NP.n≤0⇒n≡0 (rank≤rows (eqs α 0))))) (Solve.rank-nullity (eqs α 0))

  -- The stacked first i rows cut out F_i.
  flag-equations : ∀ i → i ≤ n → (∀ x → Kernel (eqs α i) x → Kernel (H i) x) × (∀ x → Kernel (H i) x → Kernel (eqs α i) x)
  flag-equations zero _ = kernel-⊇ (H 0) (eqs α 0) (λ x _ ()) (trans (sym (NP.+-identityʳ _)) (trans (dim 0 z≤n) (sym empty-dim))) , (λ x _ ())
  flag-equations (suc i) i<n = kernel-⊇ (H (suc i)) S inc equal , inc
    where
    i≤n = NP.<⇒≤ i<n
    IH = flag-equations i i≤n
    spec = pick-spec i i<n (i NP.<? n)
    S = vcat (eqs α i) (α i)
    inc : ∀ x → Kernel (H (suc i)) x → Kernel S x
    inc x kx = Equivalence.from (stack-kernel (eqs α i) (α i) x) (proj₂ IH x (nest i i<n x kx) , proj₁ spec x kx)
    S⊆F : ∀ x → Kernel S x → Kernel (H i) x
    S⊆F x kS = proj₁ IH x (proj₁ (Equivalence.to (stack-kernel (eqs α i) (α i) x) kS))
    S<F : Solve.nullity S < Solve.nullity (H i)
    S<F = NP.≤∧≢⇒< (nullity-mono S (H i) S⊆F) (λ e → proj₂ spec (λ x kx →
      proj₂ (Equivalence.to (stack-kernel (eqs α i) (α i) x) (kernel-⊇ S (H i) S⊆F e x kx))))
    drop : suc (Solve.nullity (H (suc i))) ≡ Solve.nullity (H i)
    drop = NP.+-cancelʳ-≡ i _ _ (trans (sym (NP.+-suc (Solve.nullity (H (suc i))) i)) (trans (dim (suc i) i<n) (sym (dim i i≤n))))
    equal : Solve.nullity (H (suc i)) ≡ Solve.nullity S
    equal = NP.≤-antisym (nullity-mono (H (suc i)) S inc) (NP.≤-pred (NP.≤-trans S<F (NP.≤-reflexive (sym drop))))

  flag-complete : Complete α
  flag-complete i i≤n = trans (cong (_+ i) (same-kernel (eqs α i) (H i) (proj₁ (flag-equations i i≤n)) (proj₂ (flag-equations i i≤n)))) (dim i i≤n)

-- Hence the intersection dimensions of two complete flags F_i = ker H_i, G_j = ker J_j are those of the tables of their
-- equations: `FlagTableRealization.flag-table` applies to arbitrary complete flags.
module _ {n} (p p′ : ℕ → ℕ) (H : ∀ i → Matrix (p i) n) (J : ∀ j → Matrix (p′ j) n)
         (nestH : ∀ i → i < n → ∀ x → Kernel (H (suc i)) x → Kernel (H i) x)
         (nestJ : ∀ j → j < n → ∀ x → Kernel (J (suc j)) x → Kernel (J j) x)
         (dimH : ∀ i → i ≤ n → Solve.nullity (H i) + i ≡ n)
         (dimJ : ∀ j → j ≤ n → Solve.nullity (J j) + j ≡ n) where

  intersection : ∀ i j → i ≤ n → j ≤ n →
    Solve.nullity (vcat (H i) (J j)) ≡ table (α p H nestH dimH) (α p′ J nestJ dimJ) i j
  intersection i j i≤n j≤n = same-kernel (vcat (H i) (J j)) (vcat (eqs a i) (eqs b j))
    (λ x k → let kk = Equivalence.to (stack-kernel (H i) (J j) x) k in
       Equivalence.from (stack-kernel (eqs a i) (eqs b j) x)
         (proj₂ (flag-equations p H nestH dimH i i≤n) x (proj₁ kk) , proj₂ (flag-equations p′ J nestJ dimJ j j≤n) x (proj₂ kk)))
    (λ x k → let kk = Equivalence.to (stack-kernel (eqs a i) (eqs b j) x) k in
       Equivalence.from (stack-kernel (H i) (J j) x)
         (proj₁ (flag-equations p H nestH dimH i i≤n) x (proj₁ kk) , proj₁ (flag-equations p′ J nestJ dimJ j j≤n) x (proj₂ kk)))
    where
    a = α p H nestH dimH
    b = α p′ J nestJ dimJ

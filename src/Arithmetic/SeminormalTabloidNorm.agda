{-# OPTIONS --safe --without-K #-}

-- Orthogonality of the seminormal vectors, and the change of their norms under an exchange.
--
-- Fix a partition shape, with standard tableaux t_i and seminormal vectors v_i = v_{t_i}.  The inner product is
-- ⟨f, g⟩ = Σ_r f(r) g(r), for which the tabloids are orthonormal.  Results:
--   * `basis-orthogonal`: ⟨v_i, v_j⟩ = 0 for i ≠ j;
--   * `norm-nonneg`, `norm-nonzero`: ‖v_i‖² ≥ 0 and ‖v_i‖² ≠ 0;
--   * `norm-exchange`: let y = x + 1 and let t_j be t_i with x and y exchanged.  If M is the matrix of (x y) and
--     d_i = c_y(t_i) − c_x(t_i), then ‖v_i‖² = (1/d_i²) ‖v_i‖² + M_ij² ‖v_j‖²;
--   * `norm-raise`: if y is in a higher row than x in t_i, then ‖v_j‖² = (1 − 1/d_i²) ‖v_i‖².
--
-- The Jucys-Murphy elements are self-adjoint, so eigenvectors with different contents are orthogonal.  The
-- transposition σ = (x y) preserves the inner product.  Expand ‖σ v_i‖² with σ v_i = (1/d_i) v_i + M_ij v_j.
--
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996), 581-605, revised version https://arxiv.org/abs/math/0503040, Prop. 6.1
-- (the matrices; the norms follow from them and from orthogonality);
-- G. James, A. Kerber, The Representation Theory of the Symmetric Group (1981), §3.2 (section title only checked).

module Arithmetic.SeminormalTabloidNorm where

open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Permutation.Components as PC
open import Data.Nat.Base using (suc) renaming (_<_ to _<ℕ_)
open import Data.Product.Base using (∃; _,_; proj₁)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι; injective)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf)
open import Arithmetic.RowDescent using (Partition)
open import Arithmetic.SeminormalBasis using
  (dimension; tableauAt; cellAt; contentAt; basis; basis-eigen; basis-extensional; basis-leading; content-separated)
open import Arithmetic.SeminormalMatrix using
  (transpositionMatrix; inverseDistance; ExchangedAt; exchanged-irreflexive; exchanged-action; matrix-action; matrix-raise)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidInnerProduct using
  (form; form-cong; form-comm; form-+; form-*; form-nonneg; form-definite; form-transpose; eigenvectors-orthogonal)

private
  1≢0 : 1ℚ ≢ 0ℚ
  1≢0 ()

  -- ‖a v + m w‖² from the inner products of v and w
  expand-square : ∀ a m V W Z →
    a ℚ.* (a ℚ.* V ℚ.+ m ℚ.* Z) ℚ.+ m ℚ.* (a ℚ.* Z ℚ.+ m ℚ.* W) ≡
    (a ℚ.* a ℚ.* V ℚ.+ m ℚ.* m ℚ.* W) ℚ.+ (a ℚ.* m ℚ.+ a ℚ.* m) ℚ.* Z
  expand-square = solve-∀

  drop-zero : ∀ A c → A ℚ.+ c ℚ.* 0ℚ ≡ A
  drop-zero = solve-∀

  solve-raise : ∀ a V W → W ≡ (a ℚ.* a ℚ.* V ℚ.+ 1ℚ ℚ.* 1ℚ ℚ.* W) ℚ.+ ℚ.- (a ℚ.* a ℚ.* V)
  solve-raise = solve-∀

  collect : ∀ a V → V ℚ.+ ℚ.- (a ℚ.* a ℚ.* V) ≡ (1ℚ ℚ.+ ℚ.- (a ℚ.* a)) ℚ.* V
  collect = solve-∀

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs) using (row)

  private
    n = size cs
    ℓ = colLen cs 0
    N = dimension cs P

    v : Fin N → Tabloid ℓ n → ℚ
    v = basis cs P

    ⟨_,_⟩ : (Tabloid ℓ n → ℚ) → (Tabloid ℓ n → ℚ) → ℚ
    ⟨_,_⟩ = form

  -- ‖v_i‖²
  norm : Fin N → ℚ
  norm i = form (basis cs P i) (basis cs P i)

  basis-orthogonal : ∀ i j → i ≢ j → form (basis cs P i) (basis cs P j) ≡ 0ℚ
  basis-orthogonal i j ne = go (content-separated cs P i j ne)
    where
    go : (∃ λ m → contentAt cs P i m ≢ contentAt cs P j m) → ⟨ v i , v j ⟩ ≡ 0ℚ
    go (m , differ) = eigenvectors-orthogonal m (ι (contentAt cs P i m)) (ι (contentAt cs P j m))
      (basis-extensional cs P i) (basis-extensional cs P j) (basis-eigen cs P i m) (basis-eigen cs P j m)
      (differ ∘ injective)

  norm-nonneg : ∀ i → 0ℚ ℚ.≤ norm i
  norm-nonneg i = form-nonneg (v i)

  norm-nonzero : ∀ i → norm i ≢ 0ℚ
  norm-nonzero i z = 1≢0 (trans (sym (basis-leading cs P i))
    (form-definite (basis-extensional cs P i) z (tabloidOf cs P (proj₁ (tableauAt cs P i)))))

  private
    square : ∀ i j a m → i ≢ j →
      ⟨ (λ r → a ℚ.* v i r ℚ.+ m ℚ.* v j r) , (λ r → a ℚ.* v i r ℚ.+ m ℚ.* v j r) ⟩ ≡
      a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j
    square i j a m ne = begin
      ⟨ u , u ⟩
        ≡⟨ outer u ⟩
      a ℚ.* ⟨ v i , u ⟩ ℚ.+ m ℚ.* ⟨ v j , u ⟩
        ≡⟨ cong₂ (λ p q → a ℚ.* p ℚ.+ m ℚ.* q)
             (trans (form-comm (v i) u) (trans (outer (v i)) (cong (λ z → a ℚ.* norm i ℚ.+ m ℚ.* z) (form-comm (v j) (v i)))))
             (trans (form-comm (v j) u) (outer (v j))) ⟩
      a ℚ.* (a ℚ.* norm i ℚ.+ m ℚ.* ⟨ v i , v j ⟩) ℚ.+ m ℚ.* (a ℚ.* ⟨ v i , v j ⟩ ℚ.+ m ℚ.* norm j)
        ≡⟨ expand-square a m (norm i) (norm j) ⟨ v i , v j ⟩ ⟩
      (a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j) ℚ.+ (a ℚ.* m ℚ.+ a ℚ.* m) ℚ.* ⟨ v i , v j ⟩
        ≡⟨ cong (λ z → (a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j) ℚ.+ (a ℚ.* m ℚ.+ a ℚ.* m) ℚ.* z)
             (basis-orthogonal i j ne) ⟩
      (a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j) ℚ.+ (a ℚ.* m ℚ.+ a ℚ.* m) ℚ.* 0ℚ
        ≡⟨ drop-zero (a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j) (a ℚ.* m ℚ.+ a ℚ.* m) ⟩
      a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j ∎
      where
      open ≡-Reasoning
      u : Tabloid ℓ n → ℚ
      u r = a ℚ.* v i r ℚ.+ m ℚ.* v j r
      outer : ∀ g → ⟨ u , g ⟩ ≡ a ℚ.* ⟨ v i , g ⟩ ℚ.+ m ℚ.* ⟨ v j , g ⟩
      outer g = trans (form-+ (λ r → a ℚ.* v i r) (λ r → m ℚ.* v j r) g)
        (cong₂ ℚ._+_ (form-* a (v i) g) (form-* m (v j) g))

  module _ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) where

    norm-exchange : ∀ i j → ExchangedAt cs P xy i j →
      norm i ≡ inverseDistance cs P xy i ℚ.* inverseDistance cs P xy i ℚ.* norm i ℚ.+
               transpositionMatrix cs P xy i j ℚ.* transpositionMatrix cs P xy i j ℚ.* norm j
    norm-exchange i j ex = trans
      (sym (form-transpose x y (basis-extensional cs P i) (basis-extensional cs P i)))
      (trans (form-cong image image)
        (square i j (inverseDistance cs P xy i) (transpositionMatrix cs P xy i j) different))
      where
      image : ∀ r → v i (r ∘ PC.transpose x y) ≡
        inverseDistance cs P xy i ℚ.* v i r ℚ.+ transpositionMatrix cs P xy i j ℚ.* v j r
      image r = trans (matrix-action cs P xy i r) (exchanged-action cs P xy i j ex r)
      different : i ≢ j
      different refl = exchanged-irreflexive cs P xy i ex

    norm-raise : ∀ i j → ExchangedAt cs P xy i j → row (cellAt cs P i y) <ℕ row (cellAt cs P i x) →
      norm j ≡ (1ℚ ℚ.+ ℚ.- (inverseDistance cs P xy i ℚ.* inverseDistance cs P xy i)) ℚ.* norm i
    norm-raise i j ex higher = begin
      norm j
        ≡⟨ solve-raise a (norm i) (norm j) ⟩
      (a ℚ.* a ℚ.* norm i ℚ.+ 1ℚ ℚ.* 1ℚ ℚ.* norm j) ℚ.+ ℚ.- (a ℚ.* a ℚ.* norm i)
        ≡⟨ cong (ℚ._+ ℚ.- (a ℚ.* a ℚ.* norm i)) (sym (trans (norm-exchange i j ex)
             (cong (λ m → a ℚ.* a ℚ.* norm i ℚ.+ m ℚ.* m ℚ.* norm j) (matrix-raise cs P xy i j ex higher)))) ⟩
      norm i ℚ.+ ℚ.- (a ℚ.* a ℚ.* norm i)
        ≡⟨ collect a (norm i) ⟩
      (1ℚ ℚ.+ ℚ.- (a ℚ.* a)) ℚ.* norm i ∎
      where
      open ≡-Reasoning
      a : ℚ
      a = inverseDistance cs P xy i

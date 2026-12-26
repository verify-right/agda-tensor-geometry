{-# OPTIONS --safe --without-K #-}
-- Orthogonalised polytabloids are common eigenvectors of the Jucys–Murphy elements; the eigenvalues are the contents.
--
-- Shape a × k. b₀, …, b_{n−1} are the standard polytabloids in increasing lex order of their words, and
-- ⟨x, y⟩ = Σ_w x(w) y(w).
--
-- Theorem.
--   * `jm-self-adjoint`: ⟨X_μ ▷ x, y⟩ = ⟨x, X_μ ▷ y⟩ for all integer tensors x, y.
--   * `jm-eigenvector`:  let f = Σ_{s≥i} cₛ bₛ with ⟨f, bₛ⟩ = 0 for every s > i (`Orthogonalised i c`). Then
--                        X_μ ▷ f = content_{tᵢ}(μ) · f for every μ.
--   * `orthogonal`:      if f and g are such vectors for i < j, then ⟨f, g⟩ = 0.
-- A Gram–Schmidt step that projects bᵢ away from the later b_{i+1}, …, b_{n−1} gives, after clearing denominators, a
-- vector f of this kind, so the theorem applies to Young's seminormal basis. The order matters: projecting away from the
-- earlier vectors does not give eigenvectors, already for a = k = 2.
-- `Arithmetic.JucysMurphyEigenbasis` constructs f with cᵢ ≠ 0 for every i.
-- `examples/python/jucys_murphy_polytabloids.py` checks both orders of projection.
--
-- Proof of `jm-eigenvector`. Let γ = content_{tᵢ}(μ) and g = X_μ ▷ f − γ f. The matrix of X_μ is triangular with γ at
-- (i, i) (`Arithmetic.JucysMurphyMatrix`), so g is a combination of the bₛ with s > i. By self-adjointness and
-- triangularity ⟨g, bₛ⟩ = 0 for s > i. Hence ⟨g, g⟩ = 0, a sum of squares of integers, and g = 0. The contents of
-- different tableaux need not be compared.
-- References: G. E. Murphy, J. Algebra 69 (1981) 287–297; A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605.
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.JucysMurphyEigenvector where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_)
open import Data.Fin.Properties using (<-cmp; toℕ-injective)
open import Data.Fin.Permutation.Components using (transpose)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate∘lookup)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_]; -_; _+_; _*_; _≤_; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:=_; _:*_; _:+_; :-_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.FinSumSupport R.+-monoid using (sum-zeros; sum-single)
open import Tensor.WordBasis using (Word; act; inner; wix; wenum; wenum-wix)
open import Tensor.WordPermutation using (box-enum; inner-act)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.LevelIndicator using (sumℤ; nonneg-sum≡0⇒allZero)
open import Arithmetic.RangeSumReindex using (tr-inv)
open import Arithmetic.JucysMurphyRecursion using (tr)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE)
open import Arithmetic.PermWordAction using (_▷_)
open import Arithmetic.SpechtVector using (rect)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.PolytabloidAction using (swapₚ; toℕ-transpose)
open import Arithmetic.JucysMurphyLeading using (below; jm-sum)
open import Arithmetic.JucysMurphyMatrix using (content; module JMMatrix)

------------------------------------------------------------------------
-- The inner product

module _ {a d : ℕ} where
  private
    T = Word a d → ℤ
    N = a ℕ.^ d

    at : T → Fin N → ℤ
    at x j = x (wenum d j)

    inner-sum : ∀ (x y : T) → inner x y ≡ sum {N} (λ j → at x j * at y j)
    inner-sum x y = box-enum d (λ w → x w * y w)

  inner-cong : ∀ {x x′ y y′ : T} → (∀ w → x w ≡ x′ w) → (∀ w → y w ≡ y′ w) → inner x y ≡ inner x′ y′
  inner-cong {x} {x′} {y} {y′} e e′ = trans (inner-sum x y)
    (trans (sum-cong-≋ {N} (λ j → cong₂ _*_ (e (wenum d j)) (e′ (wenum d j)))) (sym (inner-sum x′ y′)))

  inner-comm : ∀ (x y : T) → inner x y ≡ inner y x
  inner-comm x y = trans (inner-sum x y) (trans (sum-cong-≋ {N} (λ j → Z.*-comm (at x j) (at y j))) (sym (inner-sum y x)))

  inner-combination : ∀ {n} (c : Fin n → ℤ) (x : Fin n → T) (y : T) →
    inner (λ w → sum (λ i → c i * x i w)) y ≡ sum (λ i → c i * inner (x i) y)
  inner-combination {n} c x y = trans (inner-sum (λ w → sum (λ i → c i * x i w)) y)
    (trans (sum-cong-≋ {N} (λ j → trans (*-distribʳ-sum (at y j) (λ i → c i * at (x i) j))
        (sum-cong-≋ {n} (λ i → Z.*-assoc (c i) (at (x i) j) (at y j)))))
      (trans (∑-comm (λ j i → c i * (at (x i) j * at y j)))
        (sum-cong-≋ {n} (λ i → trans (sym (*-distribˡ-sum (c i) (λ j → at (x i) j * at y j)))
          (cong (c i *_) (sym (inner-sum (x i) y)))))))

  private
    square-nonneg : ∀ z → + 0 ≤ z * z
    square-nonneg (+ m) = subst (+ 0 ≤_) (Z.pos-* m m) (+≤+ z≤n)
    square-nonneg -[1+ m ] = +≤+ z≤n

    sumℤ-sum : ∀ {m} (f : Fin m → ℤ) → sumℤ f ≡ sum f
    sumℤ-sum {zero} f = refl
    sumℤ-sum {suc m} f = cong (_+_ (f zero)) (sumℤ-sum (λ i → f (suc i)))

  -- A tensor of norm zero is zero.
  inner-definite : ∀ (x : T) → inner x x ≡ + 0 → ∀ w → x w ≡ + 0
  inner-definite x e w = trans (cong x (sym (wenum-wix w))) (root (Z.i*j≡0⇒i≡0∨j≡0 (at x (wix w)) square))
    where
    square : at x (wix w) * at x (wix w) ≡ + 0
    square = nonneg-sum≡0⇒allZero (λ j → at x j * at x j) (λ j → square-nonneg (at x j))
      (trans (sumℤ-sum {N} (λ j → at x j * at x j)) (trans (sym (inner-sum x x)) e)) (wix w)
    root : ∀ {z : ℤ} → z ≡ + 0 ⊎ z ≡ + 0 → z ≡ + 0
    root (inj₁ z) = z
    root (inj₂ z) = z

  ----------------------------------------------------------------------
  -- X_μ is self-adjoint

  private
    swap-twice : ∀ (e μ : Fin d) (w : Word a d) → act (swapₚ e μ) (act (swapₚ e μ) w) ≡ w
    swap-twice e μ w = trans (tabulate-cong (λ i → trans (lookup∘tabulate (λ j → lookup w (transpose e μ j)) (transpose e μ i))
        (cong (lookup w) (toℕ-injective (involution i))))) (tabulate∘lookup w)
      where
      involution : ∀ i → toℕ (transpose e μ (transpose e μ i)) ≡ toℕ i
      involution i = trans (toℕ-transpose e μ (transpose e μ i))
        (trans (cong (tr (toℕ e) (toℕ μ)) (toℕ-transpose e μ i)) (tr-inv (toℕ e) (toℕ μ) (toℕ i)))

    swap-adjoint : ∀ e μ (x y : T) → inner (λ w → x (act (swapₚ e μ) w)) y ≡ inner x (λ w → y (act (swapₚ e μ) w))
    swap-adjoint e μ x y = trans (inner-cong {x = λ w → x (act (swapₚ e μ) w)} (λ _ → refl) (λ w → cong y (sym (swap-twice e μ w))))
      (inner-act (swapₚ e μ) x (λ w → y (act (swapₚ e μ) w)))

    jm-inner : ∀ μ (x y : T) →
      inner (_▷_ a d (jmE (toℕ μ)) x) y ≡ sum {d} (λ e → below (toℕ e) (toℕ μ) * inner (λ w → x (act (swapₚ e μ) w)) y)
    jm-inner μ x y = trans (inner-cong {y = y} (jm-sum a d μ x) (λ _ → refl))
      (inner-combination (λ e → below (toℕ e) (toℕ μ)) (λ e w → x (act (swapₚ e μ) w)) y)

  jm-self-adjoint : ∀ μ (x y : T) → inner (_▷_ a d (jmE (toℕ μ)) x) y ≡ inner x (_▷_ a d (jmE (toℕ μ)) y)
  jm-self-adjoint μ x y = trans (jm-inner μ x y)
    (trans (sum-cong-≋ {d} (λ e → cong (below (toℕ e) (toℕ μ) *_)
        (trans (swap-adjoint e μ x y) (inner-comm x (λ w → y (act (swapₚ e μ) w))))))
      (trans (sym (jm-inner μ y x)) (inner-comm (_▷_ a d (jmE (toℕ μ)) y) x)))

------------------------------------------------------------------------
-- Eigenvectors

module Eigenvector (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete using (family; b; combination) renaming (m to n)
  open JMMatrix a k ts nodup complete using (J; J-lower; J-diagonal; jm-expansion; jm-combination)

  private
    d = size (rect a k)

  -- f = Σₛ cₛ bₛ has no term before i and is orthogonal to every bₛ after i.
  record Orthogonalised (i : Fin n) (c : Fin n → ℤ) : Set where
    field
      before : ∀ s → s < i → c s ≡ + 0
      after  : ∀ s → i < s → inner (combination c) (b s) ≡ + 0

  open Orthogonalised

  orthogonal : ∀ {i j c e} → Orthogonalised i c → Orthogonalised j e → i < j → inner (combination c) (combination e) ≡ + 0
  orthogonal {i} {j} {c} {e} oc oe i<j = trans (inner-comm (combination c) (combination e))
    (trans (inner-combination e b (combination c)) (sum-zeros {n} (λ s → e s * inner (b s) (combination c)) (λ s → term s (<-cmp s j))))
    where
    later : ∀ s → i < s → e s * inner (b s) (combination c) ≡ + 0
    later s l = trans (cong (e s *_) (trans (inner-comm (b s) (combination c)) (after oc s l))) (Z.*-zeroʳ (e s))
    term : ∀ s → Tri (s < j) (s ≡ j) (j < s) → e s * inner (b s) (combination c) ≡ + 0
    term s (tri< s<j _ _) = trans (cong (_* inner (b s) (combination c)) (before oe s s<j)) (Z.*-zeroˡ (inner (b s) (combination c)))
    term s (tri≈ _ refl _) = later s i<j
    term s (tri> _ _ j<s) = later s (NP.<-trans i<j j<s)

  module _ {i : Fin n} {c : Fin n → ℤ} (o : Orthogonalised i c) (μ : Fin d) where
    private
      γ = content {a} {k} (family i) μ
      f : Word a d → ℤ
      f = combination c
      Xf : Word a d → ℤ
      Xf = _▷_ a d (jmE (toℕ μ)) f

      -- the coordinates of X_μ f and of g = X_μ f − γ f
      e h : Fin n → ℤ
      e l = sum (λ s → c s * J μ s l)
      h l = e l + - γ * c l

      g : Word a d → ℤ
      g = combination h

      g-value : ∀ w → g w ≡ Xf w + - γ * f w
      g-value w = trans (sum-cong-≋ {n} (λ l → trans (Z.*-distribʳ-+ (b l w) (e l) (- γ * c l))
            (cong (_+_ (e l * b l w)) (Z.*-assoc (- γ) (c l) (b l w)))))
        (trans (∑-distrib-+ {n} (λ l → e l * b l w) (λ l → - γ * (c l * b l w)))
          (cong₂ _+_ (sym (jm-combination μ c w)) (sym (*-distribˡ-sum (- γ) (λ l → c l * b l w)))))

      -- terms of e at l ≤ i
      e-term : ∀ l s → l < s → c s * J μ s l ≡ + 0
      e-term l s l<s = trans (cong (c s *_) (J-lower μ s l l<s)) (Z.*-zeroʳ (c s))

      c-term : ∀ l s → s < i → c s * J μ s l ≡ + 0
      c-term l s s<i = trans (cong (_* J μ s l) (before o s s<i)) (Z.*-zeroˡ (J μ s l))

      h-before : ∀ l → l < i → h l ≡ + 0
      h-before l l<i = cong₂ _+_ (sum-zeros {n} (λ s → c s * J μ s l) (λ s → zero-term s (<-cmp s i)))
        (trans (cong (- γ *_) (before o l l<i)) (Z.*-zeroʳ (- γ)))
        where
        zero-term : ∀ s → Tri (s < i) (s ≡ i) (i < s) → c s * J μ s l ≡ + 0
        zero-term s (tri< s<i _ _) = c-term l s s<i
        zero-term s (tri≈ _ refl _) = e-term l s l<i
        zero-term s (tri> _ _ i<s) = e-term l s (NP.<-trans l<i i<s)

      h-at : h i ≡ + 0
      h-at = trans (cong (_+ - γ * c i) (trans (sum-single {n} (λ s → c s * J μ s i) i (λ s ne → off s ne (<-cmp s i)))
          (cong (c i *_) (J-diagonal μ i))))
        (trans (solve 2 (λ x y → x :* y :+ (:- y) :* x := (x :* y) :+ (:- (x :* y))) refl (c i) γ) (Z.+-inverseʳ (c i * γ)))
        where
        off : ∀ s → ¬ s ≡ i → Tri (s < i) (s ≡ i) (i < s) → c s * J μ s i ≡ + 0
        off s ne (tri< s<i _ _) = c-term i s s<i
        off s ne (tri≈ _ q _) = ⊥-elim (ne q)
        off s ne (tri> _ _ i<s) = e-term i s i<s

      -- X_μ f is orthogonal to the later bₛ
      Xf-after : ∀ s → i < s → inner Xf (b s) ≡ + 0
      Xf-after s i<s = trans (jm-self-adjoint μ f (b s))
        (trans (inner-comm f (_▷_ a d (jmE (toℕ μ)) (b s)))
          (trans (inner-cong {y = f} (jm-expansion μ s) (λ _ → refl))
            (trans (inner-combination (J μ s) b f) (sum-zeros {n} (λ l → J μ s l * inner (b l) f) (λ l → term l (<-cmp l s))))))
        where
        later : ∀ l → i < l → J μ s l * inner (b l) f ≡ + 0
        later l i<l = trans (cong (J μ s l *_) (trans (inner-comm (b l) f) (after o l i<l))) (Z.*-zeroʳ (J μ s l))
        term : ∀ l → Tri (l < s) (l ≡ s) (s < l) → J μ s l * inner (b l) f ≡ + 0
        term l (tri< l<s _ _) = trans (cong (_* inner (b l) f) (J-lower μ s l l<s)) (Z.*-zeroˡ (inner (b l) f))
        term l (tri≈ _ refl _) = later l i<s
        term l (tri> _ _ s<l) = later l (NP.<-trans i<s s<l)

      g-after : ∀ s → i < s → inner (b s) g ≡ + 0
      g-after s i<s = trans (inner-comm (b s) g)
        (trans (inner-cong {y = b s} (λ w → trans (g-value w) (as-pair w)) (λ _ → refl))
          (trans (inner-combination {n = 2} coefficient vector (b s))
            (trans (cong₂ (λ p q → + 1 * p + (- γ * q + + 0)) (Xf-after s i<s) (after o s i<s))
              (trans (Z.+-identityˡ _) (trans (Z.+-identityʳ (- γ * + 0)) (Z.*-zeroʳ (- γ)))))))
        where
        coefficient : Fin 2 → ℤ
        coefficient zero = + 1
        coefficient (suc _) = - γ
        vector : Fin 2 → Word a d → ℤ
        vector zero = Xf
        vector (suc _) = f
        as-pair : ∀ w → Xf w + - γ * f w ≡ sum {2} (λ j → coefficient j * vector j w)
        as-pair w = cong₂ _+_ (sym (Z.*-identityˡ (Xf w))) (sym (Z.+-identityʳ (- γ * f w)))

      g-norm : inner g g ≡ + 0
      g-norm = trans (inner-combination h b g) (sum-zeros {n} (λ l → h l * inner (b l) g) (λ l → term l (<-cmp l i)))
        where
        vanish : ∀ l → h l ≡ + 0 → h l * inner (b l) g ≡ + 0
        vanish l z = trans (cong (_* inner (b l) g) z) (Z.*-zeroˡ (inner (b l) g))
        term : ∀ l → Tri (l < i) (l ≡ i) (i < l) → h l * inner (b l) g ≡ + 0
        term l (tri< l<i _ _) = vanish l (h-before l l<i)
        term l (tri≈ _ refl _) = vanish l h-at
        term l (tri> _ _ i<l) = trans (cong (h l *_) (g-after l i<l)) (Z.*-zeroʳ (h l))

    jm-eigenvector : ∀ w → _▷_ a d (jmE (toℕ μ)) (combination c) w ≡ content {a} {k} (family i) μ * combination c w
    jm-eigenvector w = trans (solve 3 (λ x y z → x := (x :+ (:- y) :* z) :+ y :* z) refl (Xf w) γ (f w))
      (trans (cong (_+ γ * f w) (trans (sym (g-value w)) (inner-definite g g-norm w))) (Z.+-identityˡ (γ * f w)))

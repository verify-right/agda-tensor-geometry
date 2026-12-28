{-# OPTIONS --safe --without-K #-}
-- Young's norm ratio for two standard tableaux that differ by the exchange of consecutive entries.
--
-- Shape a × k; t₀, …, t_{n−1} are the standard tableaux in increasing lex order of their words, and
-- Fᵢ = Σ_{s≥i} c(i, s) bₛ the orthogonal eigenvectors of `Arithmetic.JucysMurphyEigenbasis`; Nᵢ = ⟨Fᵢ, Fᵢ⟩.
--
-- Results.
--   * `eigen-orthogonal`: if X_μ g = content_{tᵢ}(μ) g for all μ, then ⟨g, F_l⟩ = 0 for l ≠ i.
--   * `multiplicity-one`: if g also lies in the span of the polytabloids, then Nᵢ g = ⟨g, Fᵢ⟩ Fᵢ.
--   * `norm-swap`: let i < j, let t_j be tᵢ with the entries x and y = x + 1 exchanged, and
--     Δ = content_{t_j}(y) − content_{t_j}(x).  Then
--         (Δ² − 1) · N_j · c(i, i)² = Δ² · Nᵢ · c(j, j)².
--     For the monic vectors F̂ᵢ = Fᵢ / c(i, i) this is ‖F̂ᵢ‖² = (1 − Δ⁻²) ‖F̂_j‖², Young's formula.
--
-- Proof of `norm-swap`.  Put h = F_j and g = Δ·σh − h, where σ = (x y).  By `Arithmetic.JucysMurphySwap.swapped-eigen`
-- g is an eigenvector with the contents of tᵢ, so Nᵢ g = ⟨g, Fᵢ⟩ Fᵢ.  At the word ρᵢ this reads
-- Nᵢ Δ c(j, j) = ⟨g, Fᵢ⟩ c(i, i), because h(ρᵢ) = 0 and (σh)(ρᵢ) = h(ρ_j) = c(j, j).  Pairing with g gives
-- Nᵢ ⟨g, g⟩ = ⟨g, Fᵢ⟩².  From ⟨g, h⟩ = 0 and ⟨σh, σh⟩ = N_j one gets ⟨g, g⟩ = (Δ² − 1) N_j.  Combine and cancel Nᵢ ≠ 0.
--
-- The order i < j matters: with the roles exchanged the equation is false (`examples/python/seminormal_gram.py`).
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605; G. E. Murphy, J. Algebra 69 (1981) 287–297
-- (not checked against the text).
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SeminormalSwap where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; _>_)
open import Data.Fin.Properties using (<-cmp)
open import Data.Fin.Induction using (>-wellFounded)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (tabulate-cong; lookup∘tabulate)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribˡ-sum)
open import Algebra.FinSumSupport R.+-monoid using (sum-zeros; sum-single)
open import Tensor.WordBasis using (Word; Perm; act; inner)
open import Tensor.WordPermutation using (inner-act)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.AdjacentSwap using (swap; swap-invol)
open import Arithmetic.JucysMurphyGroupAlgebra using (gen; jmE)
open import Arithmetic.FinPermExtension using (ext)
open import Arithmetic.PermWordAction using (_▷_; ▷-gen-ext)
open import Arithmetic.PolytabloidAction using (▷-span)
open import Arithmetic.SpechtVector using (rect; box-surjective; rowword)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_)
open import Arithmetic.SpechtLeading using (module PivotMatrix)
open import Tensor.InvariantReconstruct using (rho-cong)
import Arithmetic.SpechtStandardSort as Sort
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.ContentSeparation using (content-injective)
open import Arithmetic.JucysMurphyMatrix using (content)
open import Arithmetic.JucysMurphyEigenvector using (inner-cong; inner-comm; inner-combination; inner-definite; jm-self-adjoint)
open import Arithmetic.JucysMurphyEigenbasis using (module Eigenbasis)
import Arithmetic.JucysMurphySwap as Swap
open import Arithmetic.SeminormalGram using (module Gram)

------------------------------------------------------------------------
-- Linearity of the inner product in the first argument

module _ {a d : ℕ} where
  private T = Word a d → ℤ

  inner-linear : ∀ p q (x y z : T) → inner (λ w → p * x w + q * y w) z ≡ p * inner x z + q * inner y z
  inner-linear p q x y z = trans (inner-cong {x = λ w → p * x w + q * y w} {y = z} (λ w → cong (_+_ (p * x w)) (sym (Z.+-identityʳ (q * y w)))) (λ _ → refl))
    (trans (inner-combination {n = 2} coefficient vector z) (cong (_+_ (p * inner x z)) (Z.+-identityʳ (q * inner y z))))
    where
    coefficient : Fin 2 → ℤ
    coefficient zero = p
    coefficient (suc _) = q
    vector : Fin 2 → T
    vector zero = x
    vector (suc _) = y

  inner-scale : ∀ p (x z : T) → inner (λ w → p * x w) z ≡ p * inner x z
  inner-scale p x z = trans (inner-cong {x = λ w → p * x w} {y = z} (λ w → sym (Z.+-identityʳ (p * x w))) (λ _ → refl))
    (trans (inner-combination {n = 1} (λ _ → p) (λ _ → x) z) (Z.+-identityʳ (p * inner x z)))

-- The content of an entry depends only on its box.
content-place : ∀ {a k} (s t : Perm (size (rect a k))) {μ ν} → Perm.π⁻¹ s μ ≡ Perm.π⁻¹ t ν → content {a} {k} s μ ≡ content {a} {k} t ν
content-place {a} {k} s t = cong (λ b → + toℕ (proj₁ (box-surjective {a} k b)) - + toℕ (proj₁ (proj₂ (box-surjective {a} k b))))

-- N D e = p c,  N Q = p²,  Q = (D² − 1) M  ⇒  N ((D² − 1) M c²) = N (D² N e²)
private
  combine-equations : ∀ N M D c e p Q → N * (D * e) ≡ p * c → N * Q ≡ p * p → Q ≡ (D * D - + 1) * M →
    N * ((D * D - + 1) * M * (c * c)) ≡ N * (D * D * N * (e * e))
  combine-equations N M D c e p Q h₁ h₂ h₃ = trans (cong (λ z → N * (z * (c * c))) (sym h₃))
    (trans (solve 3 (λ N Q c → N :* (Q :* (c :* c)) := (N :* Q) :* (c :* c)) refl N Q c)
      (trans (cong (_* (c * c)) h₂)
        (trans (solve 2 (λ p c → (p :* p) :* (c :* c) := (p :* c) :* (p :* c)) refl p c)
          (trans (cong₂ _*_ (sym h₁) (sym h₁))
            (solve 3 (λ N D e → (N :* (D :* e)) :* (N :* (D :* e)) := N :* (D :* D :* N :* (e :* e))) refl N D e)))))
    where open +-*-Solver

module NormSwap (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete using (sorted; family; b; ρ; combination; spans) renaming (m to n)
  open Eigenbasis a k ts nodup complete using (coefficients; F; F-in-span; F-leading; F-eigen; F-nonzero)
  open Gram a k ts nodup complete using (norm)

  private
    d = size (rect a k)

    T = Word a d → ℤ

    standard : Fin n → StdTab a k
    standard = List.lookup sorted

    module Pivot = PivotMatrix a k n family (Sort.family-column-increasing a k ts nodup) (Sort.family-sorted a k ts nodup)

  c : Fin n → ℤ
  c i = coefficients i i

  contents : Fin n → Fin d → ℤ
  contents i = content {a} {k} (family i)

  -- Different positions have different contents.
  contents-injective : ∀ i l → (∀ μ → contents i μ ≡ contents l μ) → i ≡ l
  contents-injective i l h = Sort.family-ρ-injective a k ts nodup i l
    (rho-cong (standard i) (standard l) (content-injective (standard i) (standard l) h))

  ----------------------------------------------------------------------
  -- Values at the pivot words

  F-pivot : ∀ i → F i (ρ i) ≡ c i
  F-pivot i = trans (sum-single {n} (λ s → coefficients i s * b s (ρ i)) i (λ s ne → off s ne (<-cmp s i)))
    (trans (cong (c i *_) (Pivot.P-diag i)) (Z.*-identityʳ (c i)))
    where
    off : ∀ s → ¬ s ≡ i → Tri (s < i) (s ≡ i) (i < s) → coefficients i s * b s (ρ i) ≡ + 0
    off s ne (tri< s<i _ _) = trans (cong (_* b s (ρ i)) (proj₁ (F-leading i) s s<i)) (Z.*-zeroˡ (b s (ρ i)))
    off s ne (tri≈ _ e _) = ⊥-elim (ne e)
    off s ne (tri> _ _ i<s) = trans (cong (coefficients i s *_) (Pivot.P-upper i s i<s)) (Z.*-zeroʳ (coefficients i s))

  F-before : ∀ {i j} → i < j → F j (ρ i) ≡ + 0
  F-before {i} {j} i<j = sum-zeros {n} (λ s → coefficients j s * b s (ρ i)) (λ s → term s (<-cmp s j))
    where
    after : ∀ s → i < s → coefficients j s * b s (ρ i) ≡ + 0
    after s i<s = trans (cong (coefficients j s *_) (Pivot.P-upper i s i<s)) (Z.*-zeroʳ (coefficients j s))
    term : ∀ s → Tri (s < j) (s ≡ j) (j < s) → coefficients j s * b s (ρ i) ≡ + 0
    term s (tri< s<j _ _) = trans (cong (_* b s (ρ i)) (proj₁ (F-leading j) s s<j)) (Z.*-zeroˡ (b s (ρ i)))
    term s (tri≈ _ e _) = after s (subst (i <_) (sym e) i<j)
    term s (tri> _ _ j<s) = after s (NP.<-trans i<j j<s)

  ----------------------------------------------------------------------
  -- Only zero is orthogonal to all F_l

  Combination : T → Set
  Combination u = Σ (Fin n → ℤ) (λ e → ∀ w → u w ≡ combination e w)

  linear-combination : ∀ p q {u v} → Combination u → Combination v → Combination (λ w → p * u w + q * v w)
  linear-combination p q {u} {v} (e , eq) (f , fq) = (λ s → p * e s + q * f s) , λ w →
    trans (cong₂ (λ x y → p * x + q * y) (eq w) (fq w))
      (trans (cong₂ _+_ (*-distribˡ-sum p (λ s → e s * b s w)) (*-distribˡ-sum q (λ s → f s * b s w)))
        (trans (sym (∑-distrib-+ {n} (λ s → p * (e s * b s w)) (λ s → q * (f s * b s w))))
          (sum-cong-≋ {n} (λ s → solve 5 (λ p q e f b → p :* (e :* b) :+ q :* (f :* b) := (p :* e :+ q :* f) :* b) refl p q (e s) (f s) (b s w)))))
    where open +-*-Solver

  orthogonal⇒zero : ∀ {u} → Combination u → (∀ l → inner u (F l) ≡ + 0) → ∀ w → u w ≡ + 0
  orthogonal⇒zero {u} (e , eq) h = inner-definite u (trans (inner-cong {y = u} eq (λ _ → refl))
    (trans (inner-combination e b u) (sum-zeros {n} (λ s → e s * inner (b s) u) (λ s → trans (cong (e s *_) (basis s (>-wellFounded s))) (Z.*-zeroʳ (e s))))))
    where
    basis : ∀ s → Acc _>_ s → inner (b s) u ≡ + 0
    basis s (acc rs) = cancel (Z.i*j≡0⇒i≡0∨j≡0 (c s) (trans (sym single) (trans (sym (inner-combination (coefficients s) b u)) (trans (inner-comm (F s) u) (h s)))))
      where
      single : sum (λ r → coefficients s r * inner (b r) u) ≡ c s * inner (b s) u
      single = sum-single {n} (λ r → coefficients s r * inner (b r) u) s (λ r ne → off r ne (<-cmp r s))
        where
        off : ∀ r → ¬ r ≡ s → Tri (r < s) (r ≡ s) (s < r) → coefficients s r * inner (b r) u ≡ + 0
        off r ne (tri< r<s _ _) = trans (cong (_* inner (b r) u) (proj₁ (F-leading s) r r<s)) (Z.*-zeroˡ (inner (b r) u))
        off r ne (tri≈ _ q _) = ⊥-elim (ne q)
        off r ne (tri> _ _ s<r) = trans (cong (coefficients s r *_) (basis r (rs s<r))) (Z.*-zeroʳ (coefficients s r))
      cancel : _ → inner (b s) u ≡ + 0
      cancel (inj₁ z) = ⊥-elim (proj₂ (F-leading s) z)
      cancel (inj₂ z) = z

  ----------------------------------------------------------------------
  -- An eigenvector with the contents of tᵢ is proportional to Fᵢ

  Eigen : Fin n → T → Set
  Eigen i g = ∀ μ w → _▷_ a d (jmE (toℕ μ)) g w ≡ contents i μ * g w

  eigen-orthogonal : ∀ {i g} → Eigen i g → ∀ l → ¬ l ≡ i → inner g (F l) ≡ + 0
  eigen-orthogonal {i} {g} eig l ne = go (inner g (F l) Z.≟ + 0)
    where
    P = inner g (F l)
    both : ∀ μ → contents i μ * P ≡ contents l μ * P
    both μ = trans (sym (inner-scale (contents i μ) g (F l)))
      (trans (inner-cong {y = F l} (λ w → sym (eig μ w)) (λ _ → refl))
        (trans (jm-self-adjoint μ g (F l)) (trans (inner-comm g (_▷_ a d (jmE (toℕ μ)) (F l)))
          (trans (inner-cong {y = g} (F-eigen l μ) (λ _ → refl)) (trans (inner-scale (contents l μ) (F l) g) (cong (contents l μ *_) (inner-comm (F l) g)))))))
    go : Dec (P ≡ + 0) → P ≡ + 0
    go (yes z) = z
    go (no nz) = ⊥-elim (ne (sym (contents-injective i l (λ μ → Z.*-cancelʳ-≡ (contents i μ) (contents l μ) P {{ZB.≢-nonZero nz}} (both μ)))))

  multiplicity-one : ∀ {i g} → Combination g → Eigen i g → ∀ w → norm i * g w ≡ inner g (F i) * F i w
  multiplicity-one {i} {g} comb eig w = difference-zero (norm i * g w) (inner g (F i)) (F i w) (orthogonal⇒zero {u} in-span orth w)
    where
    q = - inner g (F i)
    u : T
    u v = norm i * g v + q * F i v
    in-span : Combination u
    in-span = linear-combination (norm i) q comb (coefficients i , λ _ → refl)
    orth : ∀ l → inner u (F l) ≡ + 0
    orth l = trans (inner-linear (norm i) q g (F i) (F l)) (go (<-cmp l i))
      where
      open +-*-Solver
      other : ¬ l ≡ i → norm i * inner g (F l) + q * inner (F i) (F l) ≡ + 0
      other ne = cong₂ _+_ (trans (cong (norm i *_) (eigen-orthogonal eig l ne)) (Z.*-zeroʳ (norm i)))
        (trans (cong (q *_) (eigen-orthogonal {i} {F i} (F-eigen i) l ne)) (Z.*-zeroʳ q))
      go : Tri (l < i) (l ≡ i) (i < l) → norm i * inner g (F l) + q * inner (F i) (F l) ≡ + 0
      go (tri< _ ne _) = other ne
      go (tri> _ ne _) = other ne
      go (tri≈ _ refl _) = solve 2 (λ N P → N :* P :+ (:- P) :* N := con (+ 0)) refl (norm i) (inner g (F i))
    difference-zero : ∀ x p f → x + - p * f ≡ + 0 → x ≡ p * f
    difference-zero x p f z = trans (solve 3 (λ x p f → x := (x :+ (:- p) :* f) :+ p :* f) refl x p f) (trans (cong (_+ p * f) z) (Z.+-identityˡ (p * f)))
      where open +-*-Solver

  ----------------------------------------------------------------------
  -- The exchange of consecutive entries

  -- t_j is tᵢ with the entries x and y = x + 1 exchanged.
  record Exchanged (i j : Fin n) : Set where
    field
      x y     : Fin d
      next    : toℕ y ≡ suc (toℕ x)
      entries : ∀ q → Perm.π (family j) q ≡ swap x y (Perm.π (family i) q)

  module _ {i j : Fin n} (i<j : i < j) (E : Exchanged i j) where
    open Exchanged E

    -- The difference of the contents of x + 1 and x in t_j.
    axial : ℤ
    axial = contents j y - contents j x

    private
      open Swap.Exchange a {d} {x} {y} next using (σ; swapped; intertwined; swapped-eigen)

      Δ : ℤ
      Δ = axial

      h g : T
      h = F j
      g = intertwined h (contents j) (F-eigen j)

      i≢j : ¬ j ≡ i
      i≢j e = NP.<-irrefl (cong toℕ (sym e)) i<j

      -- The entry σ(μ) of t_j lies in the box of the entry μ of tᵢ.
      place : ∀ μ → Perm.π⁻¹ (family j) (swap x y μ) ≡ Perm.π⁻¹ (family i) μ
      place μ = trans (cong (Perm.π⁻¹ (family j)) (sym (trans (entries q) (cong (swap x y) (Perm.ππ⁻¹ (family i) μ))))) (Perm.π⁻¹π (family j) q)
        where q = Perm.π⁻¹ (family i) μ

      word : act σ (ρ i) ≡ ρ j
      word = tabulate-cong (λ e → trans (lookup∘tabulate (λ l → lookup (rowword a k) (Perm.π⁻¹ (family i) l)) (swap x y e))
        (cong (lookup (rowword a k)) (trans (sym (place (swap x y e))) (cong (Perm.π⁻¹ (family j)) (swap-invol next e)))))

      g-eigen : Eigen i g
      g-eigen μ w = trans (swapped-eigen h (contents j) (F-eigen j) μ w) (cong (_* g w) (content-place {a} {k} (family j) (family i) (place μ)))

      swapped-span : Combination (swapped h)
      swapped-span = proj₁ s , λ w → trans (sym (▷-gen-ext a d σ h w)) (proj₂ s w)
        where
        s : Combination (_▷_ a d (gen (ext σ)) h)
        s = spans (▷-span a k {gen (ext σ)} {h} ((σ , λ _ → refl) ∷ []) (F-in-span j))

      g-span : Combination g
      g-span = linear-combination Δ (-[1+ 0 ]) swapped-span (coefficients j , λ _ → refl)

      p : ℤ
      p = inner g (F i)

      at-pivot : norm i * (Δ * c j) ≡ p * c i
      at-pivot = trans (cong (norm i *_) (sym value)) (trans (multiplicity-one g-span g-eigen (ρ i)) (cong (p *_) (F-pivot i)))
        where
        value : g (ρ i) ≡ Δ * c j
        value = trans (cong₂ (λ u v → Δ * u + -[1+ 0 ] * v) (trans (cong h word) (F-pivot j)) (F-before i<j)) (Z.+-identityʳ (Δ * c j))

      paired : norm i * inner g g ≡ p * p
      paired = trans (sym (inner-scale (norm i) g g)) (trans (inner-cong {y = g} (multiplicity-one g-span g-eigen) (λ _ → refl))
        (trans (inner-scale p (F i) g) (cong (p *_) (inner-comm (F i) g))))

      S : ℤ
      S = inner (swapped h) h

      vanishing : Δ * S + -[1+ 0 ] * norm j ≡ + 0
      vanishing = trans (sym (inner-linear Δ (-[1+ 0 ]) (swapped h) h h)) (eigen-orthogonal g-eigen j i≢j)

      g-norm : inner g g ≡ (Δ * Δ - + 1) * norm j
      g-norm = trans (inner-linear Δ (-[1+ 0 ]) (swapped h) h g)
        (trans (cong₂ (λ u v → Δ * u + -[1+ 0 ] * v) first (trans (inner-comm h g) (eigen-orthogonal g-eigen j i≢j)))
          (trans (solve 3 (λ D M S → D :* (D :* M :+ con (-[1+ 0 ]) :* S) :+ con (-[1+ 0 ]) :* con (+ 0)
                := (D :* D :- con (+ 1)) :* M :- (D :* S :+ con (-[1+ 0 ]) :* M)) refl Δ (norm j) S)
            (trans (cong (λ z → (Δ * Δ - + 1) * norm j - z) vanishing) (Z.+-identityʳ ((Δ * Δ - + 1) * norm j)))))
        where
        open +-*-Solver
        first : inner (swapped h) g ≡ Δ * norm j + -[1+ 0 ] * S
        first = trans (inner-comm (swapped h) g) (trans (inner-linear Δ (-[1+ 0 ]) (swapped h) h (swapped h))
          (cong₂ (λ u v → Δ * u + -[1+ 0 ] * v) (inner-act σ h h) (inner-comm h (swapped h))))

    norm-swap : (axial * axial - + 1) * norm j * (c i * c i) ≡ axial * axial * norm i * (c j * c j)
    norm-swap = Z.*-cancelˡ-≡ (norm i) _ _ {{ZB.≢-nonZero (F-nonzero i)}}
      (combine-equations (norm i) (norm j) Δ (c i) (c j) p (inner g g) at-pivot paired g-norm)

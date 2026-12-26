{-# OPTIONS --safe --without-K #-}
-- An orthogonal family of common eigenvectors of the Jucys–Murphy elements, one for every standard tableau.
--
-- Shape a × k; b₀, …, b_{n−1} are the standard polytabloids in increasing lex order of their words.
--
-- Theorem (`module Eigenbasis`). There are integer tensors F₀, …, F_{n−1} in the Specht lattice with
--   * `F-leading`:    Fᵢ = Σ_{s≥i} c(i, s) bₛ, where c(i, i) ≠ 0;
--   * `F-eigen`:      X_μ ▷ Fᵢ = content_{tᵢ}(μ) · Fᵢ for every entry μ;
--   * `F-orthogonal`: ⟨Fᵢ, Fⱼ⟩ = 0 for i < j;
--   * `F-nonzero`:    ⟨Fᵢ, Fᵢ⟩ ≠ 0.
-- By the triangular shape and c(i, i) ≠ 0 they form a basis over ℚ of the span of the polytabloids. Up to scalars it is
-- Young's seminormal basis.
--
-- Construction (`orthogonalised`). This is Gram–Schmidt from the last vector to the first, without division. Suppose f is
-- orthogonal to b_{m+1}, …, b_{n−1}, and let F_m be constructed already, with p = ⟨F_m, b_m⟩ and q = ⟨f, b_m⟩. Then
-- p f − q F_m is orthogonal to b_m, …, b_{n−1}. Here p ≠ 0, because ⟨F_m, F_m⟩ = c(m, m) p and F_m ≠ 0. Start with f = bᵢ
-- and repeat for m = n−1, …, i+1.
-- The norms ⟨Fᵢ, Fᵢ⟩ depend on the scalars introduced and are not computed here.
-- References: G. E. Murphy, J. Algebra 69 (1981) 287–297; A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605.
module Arithmetic.JucysMurphyEigenbasis where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; _<_; _>_)
open import Data.Fin.Properties using (<-cmp; toℕ<n; toℕ-fromℕ<; toℕ-injective)
open import Data.Fin.Induction using (>-wellFounded)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -_; _+_; _*_)
import Data.Integer.Properties as Z
open import Induction.WellFounded using (Acc; acc)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribˡ-sum)
open import Algebra.FinSumSupport R.+-monoid using (sum-zeros)
open import Matrix.Base R.semiring using (I)
open import Matrix.IdentityBlocks R.semiring using (I-same; I-off)
open import Tensor.WordBasis using (Word; inner)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE)
open import Arithmetic.PermWordAction using (_▷_)
open import Arithmetic.SpechtVector using (rect)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (InSpan; module Basis)
open import Arithmetic.JucysMurphyMatrix using (content)
open import Arithmetic.JucysMurphyEigenvector using (inner-comm; inner-combination; inner-definite; module Eigenvector)

module Eigenbasis (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete using (family; b; ρ; combination; combination-in-span; coordinates-unique) renaming (m to n)
  open Eigenvector a k ts nodup complete using (Orthogonalised; orthogonal; jm-eigenvector)
  open Orthogonalised

  private
    d = size (rect a k)

  Leading : Fin n → (Fin n → ℤ) → Set
  Leading i c = Orthogonalised i c × ¬ c i ≡ + 0

  private
    -- The bₛ are independent.
    combination-zero : ∀ c → (∀ w → combination c w ≡ + 0) → ∀ i → c i ≡ + 0
    combination-zero c z i = trans (coordinates-unique c (λ _ → + 0) (λ s → sym (z (ρ s))) i)
      (sym (coordinates-unique (λ _ → + 0) (λ _ → + 0) (λ s → sym (sum-zeros {n} (λ l → + 0 * b l (ρ s)) (λ l → Z.*-zeroˡ (b l (ρ s))))) i))

    -- ⟨f, f⟩ and ⟨f, bᵢ⟩ do not vanish.
    norm≢0 : ∀ {i c} → Leading i c → ¬ inner (combination c) (combination c) ≡ + 0
    norm≢0 {i} {c} (_ , ne) z = ne (combination-zero c (inner-definite (combination c) z) i)

    pivot≢0 : ∀ {i c} → Leading i c → ¬ inner (combination c) (b i) ≡ + 0
    pivot≢0 {i} {c} l@(o , _) z = norm≢0 l (trans (inner-combination c b f) (sum-zeros {n} (λ s → c s * inner (b s) f) (λ s → term s (<-cmp s i))))
      where
      f : Word a d → ℤ
      f = combination c
      right : ∀ s → inner f (b s) ≡ + 0 → c s * inner (b s) f ≡ + 0
      right s e = trans (cong (c s *_) (trans (inner-comm (b s) f) e)) (Z.*-zeroʳ (c s))
      term : ∀ s → Tri (s < i) (s ≡ i) (i < s) → c s * inner (b s) f ≡ + 0
      term s (tri< s<i _ _) = trans (cong (_* inner (b s) f) (before o s s<i)) (Z.*-zeroˡ (inner (b s) f))
      term s (tri≈ _ refl _) = right s z
      term s (tri> _ _ i<s) = right s (after o s i<s)

    -- ⟨p f − q g, y⟩ = p ⟨f, y⟩ − q ⟨g, y⟩ in coordinates
    mix : ℤ → ℤ → (c e : Fin n → ℤ) → Fin n → ℤ
    mix p q c e s = p * c s + - q * e s

    inner-mix : ∀ p q c e y → inner (combination (mix p q c e)) y ≡ p * inner (combination c) y + - q * inner (combination e) y
    inner-mix p q c e y = trans (inner-combination (mix p q c e) b y)
      (trans (sum-cong-≋ {n} (λ s → trans (Z.*-distribʳ-+ (inner (b s) y) (p * c s) (- q * e s))
          (cong₂ _+_ (Z.*-assoc p (c s) (inner (b s) y)) (Z.*-assoc (- q) (e s) (inner (b s) y)))))
        (trans (∑-distrib-+ {n} (λ s → p * (c s * inner (b s) y)) (λ s → - q * (e s * inner (b s) y)))
          (cong₂ _+_ (part p c) (part (- q) e))))
      where
      part : ∀ r c → sum (λ s → r * (c s * inner (b s) y)) ≡ r * inner (combination c) y
      part r c = trans (sym (*-distribˡ-sum r (λ s → c s * inner (b s) y))) (cong (r *_) (sym (inner-combination c b y)))

    -- Orthogonal to bₛ for s ≥ m only.
    record Partial (i : Fin n) (m : ℕ) (c : Fin n → ℤ) : Set where
      field
        lower   : ∀ s → s < i → c s ≡ + 0
        upper   : ∀ s → m ℕ.≤ toℕ s → inner (combination c) (b s) ≡ + 0
        leading : ¬ c i ≡ + 0
    open Partial

    start : ∀ i → Partial i n (I i)
    start i = record
      { lower = λ s s<i → I-off i s (λ e → NP.<-irrefl (cong toℕ (sym e)) s<i)
      ; upper = λ s n≤s → ⊥-elim (NP.<⇒≱ (toℕ<n s) n≤s)
      ; leading = λ z → one≢0 (trans (sym (I-same i)) z) }
      where
      one≢0 : ¬ + 1 ≡ + 0
      one≢0 ()

    improve : ∀ {i j c e} → i < j → Leading j e → Partial i (suc (toℕ j)) c → Σ (Fin n → ℤ) (Partial i (toℕ j))
    improve {i} {j} {c} {e} i<j lj@(oe , _) h = mix p q c e , record
      { lower = λ s s<i → zeros (lower h s s<i) (before oe s (NP.<-trans s<i i<j))
      ; upper = λ s j≤s → trans (inner-mix p q c e (b s)) (above s (NP.m≤n⇒m<n∨m≡n j≤s))
      ; leading = λ z → [ pivot≢0 lj , leading h ]′ (Z.i*j≡0⇒i≡0∨j≡0 p (trans (sym at-i) z)) }
      where
      p q : ℤ
      p = inner (combination e) (b j)
      q = inner (combination c) (b j)
      zeros : ∀ {x y} → x ≡ + 0 → y ≡ + 0 → p * x + - q * y ≡ + 0
      zeros x0 y0 = cong₂ _+_ (trans (cong (p *_) x0) (Z.*-zeroʳ p)) (trans (cong (- q *_) y0) (Z.*-zeroʳ (- q)))
      above : ∀ s → toℕ j ℕ.< toℕ s ⊎ toℕ j ≡ toℕ s →
        p * inner (combination c) (b s) + - q * inner (combination e) (b s) ≡ + 0
      above s (inj₁ j<s) = zeros (upper h s j<s) (after oe s j<s)
      above s (inj₂ eq) = subst (λ r → p * inner (combination c) (b r) + - q * inner (combination e) (b r) ≡ + 0) (toℕ-injective eq)
        (trans (cong (_+_ (p * q)) (trans (sym (Z.neg-distribˡ-* q p)) (cong -_ (Z.*-comm q p)))) (Z.+-inverseʳ (p * q)))
      at-i : mix p q c e i ≡ p * c i
      at-i = trans (cong (_+_ (p * c i)) (trans (cong (- q *_) (before oe i i<j)) (Z.*-zeroʳ (- q)))) (Z.+-identityʳ (p * c i))

    descend : ∀ i → (∀ j → i < j → Σ (Fin n → ℤ) (Leading j)) → ∀ r m → m ℕ.+ r ≡ n → toℕ i ℕ.< m → Σ (Fin n → ℤ) (Partial i m)
    descend i later zero m eq _ = I i , subst (λ z → Partial i z (I i)) (trans (sym eq) (NP.+-identityʳ m)) (start i)
    descend i later (suc r) m eq i<m = subst (λ z → Σ (Fin n → ℤ) (Partial i z)) (toℕ-fromℕ< m<n)
      (improve {i} {j} i<j (proj₂ (later j i<j)) (subst (λ z → Partial i (suc z) (proj₁ rest)) (sym (toℕ-fromℕ< m<n)) (proj₂ rest)))
      where
      rest = descend i later r (suc m) (trans (sym (NP.+-suc m r)) eq) (NP.<-trans i<m (NP.n<1+n m))
      m<n : m ℕ.< n
      m<n = subst (m ℕ.<_) eq (NP.m<m+n m (ℕ.s≤s ℕ.z≤n))
      j : Fin n
      j = fromℕ< m<n
      i<j : i < j
      i<j = subst (toℕ i ℕ.<_) (sym (toℕ-fromℕ< m<n)) i<m

    build : ∀ i → Acc _>_ i → Σ (Fin n → ℤ) (Leading i)
    build i (acc rs) = proj₁ result , (record { before = lower (proj₂ result) ; after = upper (proj₂ result) }) , leading (proj₂ result)
      where
      result : Σ (Fin n → ℤ) (Partial i (suc (toℕ i)))
      result = descend i (λ j i<j → build j (rs i<j)) (n ℕ.∸ suc (toℕ i)) (suc (toℕ i)) (NP.m+[n∸m]≡n (toℕ<n i)) (NP.n<1+n (toℕ i))

  orthogonalised : ∀ i → Σ (Fin n → ℤ) (Leading i)
  orthogonalised i = build i (>-wellFounded i)

  coefficients : Fin n → Fin n → ℤ
  coefficients i = proj₁ (orthogonalised i)

  F : Fin n → Word a d → ℤ
  F i = combination (coefficients i)

  F-in-span : ∀ i → InSpan a k (F i)
  F-in-span i = combination-in-span (coefficients i)

  F-leading : ∀ i → (∀ s → s < i → coefficients i s ≡ + 0) × ¬ coefficients i i ≡ + 0
  F-leading i = before (proj₁ (proj₂ (orthogonalised i))) , proj₂ (proj₂ (orthogonalised i))

  F-eigen : ∀ i μ w → _▷_ a d (jmE (toℕ μ)) (F i) w ≡ content {a} {k} (family i) μ * F i w
  F-eigen i = jm-eigenvector (proj₁ (proj₂ (orthogonalised i)))

  F-orthogonal : ∀ i j → i < j → inner (F i) (F j) ≡ + 0
  F-orthogonal i j = orthogonal (proj₁ (proj₂ (orthogonalised i))) (proj₁ (proj₂ (orthogonalised j)))

  F-nonzero : ∀ i → ¬ inner (F i) (F i) ≡ + 0
  F-nonzero i = norm≢0 (proj₂ (orthogonalised i))

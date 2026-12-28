{-# OPTIONS --safe --without-K #-}

-- Young's seminormal vectors in the rational span of the standard polytabloids.
--
-- Rational functions on tabloids carry the operators
-- (X_m g)(r) = Σ_{j < m} g (r ∘ (j m)) (`rationalJucysMurphy`), which extend the Jucys-Murphy
-- elements of the integral tabloid module (`rationalJucysMurphy-ι`).  For a standard tableau t of
-- partition shape there is a vector
--     v_t = e_t + Σ_k q_k e_{s_k},   q_k ∈ ℚ, s_k standard, {s_k} strictly below {t},
-- with X_m v_t = c_m(t) v_t for every m, where c_m(t) = column − row of m (`seminormal-vector`).
-- It is unique as a function (`seminormal-unique`).
--
-- Proof.  Existence: divide the integral eigenvector N e_t + Σ a_k e_{s_k} of
-- `Arithmetic.JucysMurphyCommonEigenvector` by N.  Uniqueness: a common denominator D of the
-- coefficients of a difference u of two solutions makes D u an integral combination of lower terms
-- with the eigenvalues of t, which is 0.
--
-- References: G. E. Murphy, A new construction of Young's seminormal representation of the
-- symmetric groups, J. Algebra 69 (1981), 287-297 (not checked against the text); A. Okounkov, A. Vershik, A new approach to
-- representation theory of symmetric groups, Selecta Math. 2 (1996), 581-605.

module Arithmetic.SeminormalVector where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.CommutativeMonoid.Sum as Sum
import Algebra.Properties.Semiring.Sum as SemiringSum
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; 1/_; ↥_; ↧_; ≢-nonZero)
import Data.Rational.Properties as QP
open import Data.Sum.Base using ([_,_]′)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.DecidableCount using (when)
open import Arithmetic.DyadicRound using (ι-↥)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo; injective)
open import Arithmetic.JucysMurphyCommonEigenvector
  using (LowerTerms; integral-eigenvector; lower-eigenvector-zero)
open import Arithmetic.JucysMurphyTabloid using (jucysMurphy; jucysMurphy-coordinate)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf; contentOf)
open import Arithmetic.RowDescent using (Partition)
open import Arithmetic.StandardPolytabloidBasis using (polytabloidOf; combination)
open import Arithmetic.TabloidDominance using (Tabloid; _◁_)
import Arithmetic.TabloidModule as TM

private
  module Z = Sum ZP.+-0-commutativeMonoid
  module Q = Sum QP.+-0-commutativeMonoid
  module QS = SemiringSum (CommutativeRing.semiring QP.+-*-commutativeRing)

  whenℚ : ∀ {A : Set} → Dec A → ℚ → ℚ
  whenℚ (yes _) x = x
  whenℚ (no _)  x = 0ℚ

  whenℚ-ι : ∀ {A : Set} (d : Dec A) x → ι (when d x) ≡ whenℚ d (ι x)
  whenℚ-ι (yes _) x = refl
  whenℚ-ι (no _)  x = refl

  whenℚ-+ : ∀ {A : Set} (d : Dec A) x y → whenℚ d (x ℚ.+ y) ≡ whenℚ d x ℚ.+ whenℚ d y
  whenℚ-+ (yes _) x y = refl
  whenℚ-+ (no _)  x y = sym (QP.+-identityˡ 0ℚ)

  whenℚ-* : ∀ {A : Set} (d : Dec A) c x → whenℚ d (c ℚ.* x) ≡ c ℚ.* whenℚ d x
  whenℚ-* (yes _) c x = refl
  whenℚ-* (no _)  c x = sym (QP.*-zeroʳ c)

  ι-sum : ∀ {k} (f : Fin k → ℤ) → ι (Z.sum f) ≡ Q.sum (ι ∘ f)
  ι-sum {ℕ.zero}  f = refl
  ι-sum {ℕ.suc _} f = trans (+-homo (f zero) (Z.sum (f ∘ suc))) (cong (λ z → ι (f zero) ℚ.+ z) (ι-sum (f ∘ suc)))

------------------------------------------------------------------------
-- The operators on rational functions

module _ {ℓ n : ℕ} where

  -- (X_m g)(r) = Σ_{j < m} g (r ∘ (j m))
  rationalJucysMurphy : Fin n → (Tabloid ℓ n → ℚ) → Tabloid ℓ n → ℚ
  rationalJucysMurphy m g r = Q.sum (λ j → whenℚ (j FinP.<? m) (g (r ∘ PC.transpose j m)))

  rationalJucysMurphy-cong : ∀ m {f g : Tabloid ℓ n → ℚ} → (∀ r → f r ≡ g r) →
    ∀ r → rationalJucysMurphy m f r ≡ rationalJucysMurphy m g r
  rationalJucysMurphy-cong m e r = Q.sum-cong-≗ (λ j → cong (whenℚ (j FinP.<? m)) (e (r ∘ PC.transpose j m)))

  rationalJucysMurphy-+ : ∀ m (f g : Tabloid ℓ n → ℚ) r →
    rationalJucysMurphy m (λ s → f s ℚ.+ g s) r ≡ rationalJucysMurphy m f r ℚ.+ rationalJucysMurphy m g r
  rationalJucysMurphy-+ m f g r = trans
    (Q.sum-cong-≗ (λ j → whenℚ-+ (j FinP.<? m) (f (r ∘ PC.transpose j m)) (g (r ∘ PC.transpose j m))))
    (Q.∑-distrib-+ (λ j → whenℚ (j FinP.<? m) (f (r ∘ PC.transpose j m)))
      (λ j → whenℚ (j FinP.<? m) (g (r ∘ PC.transpose j m))))

  rationalJucysMurphy-* : ∀ m c (f : Tabloid ℓ n → ℚ) r →
    rationalJucysMurphy m (λ s → c ℚ.* f s) r ≡ c ℚ.* rationalJucysMurphy m f r
  rationalJucysMurphy-* m c f r = trans
    (Q.sum-cong-≗ (λ j → whenℚ-* (j FinP.<? m) c (f (r ∘ PC.transpose j m))))
    (sym (QS.*-distribˡ-sum c (λ j → whenℚ (j FinP.<? m) (f (r ∘ PC.transpose j m)))))

  -- on integer functions it is the Jucys-Murphy element of the tabloid module
  rationalJucysMurphy-ι : ∀ m (f : TM.Vector n ℓ) r →
    ι (proj₁ (jucysMurphy (TM.tabloidModule n ℓ) m f) r) ≡ rationalJucysMurphy m (ι ∘ proj₁ f) r
  rationalJucysMurphy-ι m f r = trans (cong ι (jucysMurphy-coordinate m f r))
    (trans (ι-sum (λ j → when (j FinP.<? m) (proj₁ f (r ∘ PC.transpose j m))))
      (Q.sum-cong-≗ (λ j → whenℚ-ι (j FinP.<? m) (proj₁ f (r ∘ PC.transpose j m)))))

------------------------------------------------------------------------
-- The seminormal vector

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0

    X : Fin n → (Tabloid ℓ n → ℚ) → Tabloid ℓ n → ℚ
    X = rationalJucysMurphy

    e : CT → Tabloid ℓ n → ℚ
    e t r = ι (proj₁ (polytabloidOf cs P t) r)

  -- Σ_k q_k e_{s_k}
  rationalCombination : List (ℚ × CT) → Tabloid ℓ n → ℚ
  rationalCombination []            r = 0ℚ
  rationalCombination ((q , s) ∷ l) r = q ℚ.* ι (proj₁ (polytabloidOf cs P s) r) ℚ.+ rationalCombination l r

  -- s_k standard and {s_k} strictly below {t}
  RationalLowerTerms : CT → List (ℚ × CT) → Set
  RationalLowerTerms t l = All (λ p → Standard (proj₁ (proj₂ p))) l ×
                           All (λ p → tabloidOf cs P (proj₂ p) ◁ tabloidOf cs P t) l

  -- e_t + Σ_k q_k e_{s_k}
  monic : CT → List (ℚ × CT) → Tabloid ℓ n → ℚ
  monic t l r = ι (proj₁ (polytabloidOf cs P t) r) ℚ.+ rationalCombination l r

  Seminormal : CT → List (ℚ × CT) → Set
  Seminormal t l = RationalLowerTerms t l ×
    (∀ m r → rationalJucysMurphy m (monic t l) r ≡ ι (contentOf cs P t m) ℚ.* monic t l r)

  private
    -- multiply the coefficients by q
    rescale : ℚ → List (ℤ × CT) → List (ℚ × CT)
    rescale q = map (λ p → q ℚ.* ι (proj₁ p) , proj₂ p)

    rescale-value : ∀ q l r → rationalCombination (rescale q l) r ≡ q ℚ.* ι (proj₁ (combination cs P l) r)
    rescale-value q []            r = sym (QP.*-zeroʳ q)
    rescale-value q ((a , s) ∷ l) r = begin
      (q ℚ.* ι a) ℚ.* e s r ℚ.+ rationalCombination (rescale q l) r
        ≡⟨ cong₂ ℚ._+_ (QP.*-assoc q (ι a) (e s r)) (rescale-value q l r) ⟩
      q ℚ.* (ι a ℚ.* e s r) ℚ.+ q ℚ.* ι (proj₁ (combination cs P l) r)
        ≡⟨ QP.*-distribˡ-+ q (ι a ℚ.* e s r) (ι (proj₁ (combination cs P l) r)) ⟨
      q ℚ.* (ι a ℚ.* e s r ℚ.+ ι (proj₁ (combination cs P l) r))
        ≡⟨ cong (λ z → q ℚ.* (z ℚ.+ ι (proj₁ (combination cs P l) r))) (*-homo a (proj₁ (polytabloidOf cs P s) r)) ⟨
      q ℚ.* (ι (a ℤ.* proj₁ (polytabloidOf cs P s) r) ℚ.+ ι (proj₁ (combination cs P l) r))
        ≡⟨ cong (q ℚ.*_) (+-homo (a ℤ.* proj₁ (polytabloidOf cs P s) r) (proj₁ (combination cs P l) r)) ⟨
      q ℚ.* ι (proj₁ (combination cs P ((a , s) ∷ l)) r) ∎
      where open ≡-Reasoning

    swap-* : ∀ a b x → a ℚ.* (b ℚ.* x) ≡ b ℚ.* (a ℚ.* x)
    swap-* a b x = trans (sym (QP.*-assoc a b x)) (trans (cong (ℚ._* x) (QP.*-comm a b)) (QP.*-assoc b a x))

  seminormal-vector : ∀ t → Standard (proj₁ t) → ∃ λ l → Seminormal t l
  seminormal-vector t st = build (integral-eigenvector cs P t st)
    where
    build : _ → ∃ λ l → Seminormal t l
    build (N , nz , l , (std , below) , eigen) = rescale q l , (AllP.map⁺ std , AllP.map⁺ below) , equation
      where
      instance
        N-nonzero : ℚ.NonZero (ι N)
        N-nonzero = ≢-nonZero (λ z → nz (injective z))
      q : ℚ
      q = 1/ ι N
      et = polytabloidOf cs P t
      v : TM.Vector n ℓ
      v = (λ r → N ℤ.* proj₁ et r ℤ.+ proj₁ (combination cs P l) r) ,
        λ h → cong₂ ℤ._+_ (cong (N ℤ.*_) (proj₂ et h)) (proj₂ (combination cs P l) h)

      -- v_t = v / N
      divided : ∀ r → monic t (rescale q l) r ≡ q ℚ.* ι (proj₁ v r)
      divided r = begin
        e t r ℚ.+ rationalCombination (rescale q l) r
          ≡⟨ cong₂ ℚ._+_ (sym unit) (rescale-value q l r) ⟩
        q ℚ.* (ι N ℚ.* e t r) ℚ.+ q ℚ.* w
          ≡⟨ QP.*-distribˡ-+ q (ι N ℚ.* e t r) w ⟨
        q ℚ.* (ι N ℚ.* e t r ℚ.+ w)
          ≡⟨ cong (λ z → q ℚ.* (z ℚ.+ w)) (*-homo N (proj₁ et r)) ⟨
        q ℚ.* (ι (N ℤ.* proj₁ et r) ℚ.+ w)
          ≡⟨ cong (q ℚ.*_) (+-homo (N ℤ.* proj₁ et r) (proj₁ (combination cs P l) r)) ⟨
        q ℚ.* ι (proj₁ v r) ∎
        where
        open ≡-Reasoning
        w = ι (proj₁ (combination cs P l) r)
        unit : q ℚ.* (ι N ℚ.* e t r) ≡ e t r
        unit = trans (sym (QP.*-assoc q (ι N) (e t r)))
          (trans (cong (ℚ._* e t r) (QP.*-inverseˡ (ι N))) (QP.*-identityˡ (e t r)))

      equation : ∀ m r → X m (monic t (rescale q l)) r ≡ ι (contentOf cs P t m) ℚ.* monic t (rescale q l) r
      equation m r = begin
        X m (monic t (rescale q l)) r          ≡⟨ rationalJucysMurphy-cong m divided r ⟩
        X m (λ s → q ℚ.* ι (proj₁ v s)) r      ≡⟨ rationalJucysMurphy-* m q (ι ∘ proj₁ v) r ⟩
        q ℚ.* X m (ι ∘ proj₁ v) r              ≡⟨ cong (q ℚ.*_) (rationalJucysMurphy-ι m v r) ⟨
        q ℚ.* ι (proj₁ (jucysMurphy (TM.tabloidModule n ℓ) m v) r)
                                               ≡⟨ cong (λ z → q ℚ.* ι z) (eigen m r) ⟩
        q ℚ.* ι (c ℤ.* proj₁ v r)              ≡⟨ cong (q ℚ.*_) (*-homo c (proj₁ v r)) ⟩
        q ℚ.* (ι c ℚ.* ι (proj₁ v r))          ≡⟨ swap-* q (ι c) (ι (proj₁ v r)) ⟩
        ι c ℚ.* (q ℚ.* ι (proj₁ v r))          ≡⟨ cong (ι c ℚ.*_) (divided r) ⟨
        ι c ℚ.* monic t (rescale q l) r        ∎
        where
        open ≡-Reasoning
        c = contentOf cs P t m

  ----------------------------------------------------------------------
  -- Uniqueness

  private
    nonzero-* : ∀ {i j} → i ≢ + 0 → j ≢ + 0 → i ℤ.* j ≢ + 0
    nonzero-* {i} ni nj h = [ ni , nj ]′ (ZP.i*j≡0⇒i≡0∨j≡0 i h)

    ι-nonzero : ∀ {D} → D ≢ + 0 → ι D ≢ 0ℚ
    ι-nonzero nz z = nz (injective z)

    cancel : ∀ {D} → D ≢ + 0 → ∀ {x y} → ι D ℚ.* x ≡ ι D ℚ.* y → x ≡ y
    cancel {D} nz {x} {y} h = trans (sym (unit x)) (trans (cong (1/ ι D ℚ.*_) h) (unit y))
      where
      instance
        D-nonzero : ℚ.NonZero (ι D)
        D-nonzero = ≢-nonZero (ι-nonzero nz)
      unit : ∀ z → 1/ ι D ℚ.* (ι D ℚ.* z) ≡ z
      unit z = trans (sym (QP.*-assoc (1/ ι D) (ι D) z))
        (trans (cong (ℚ._* z) (QP.*-inverseˡ (ι D))) (QP.*-identityˡ z))

    -- a common denominator of the coefficients
    Cleared : CT → List (ℚ × CT) → Set
    Cleared t l = ∃ λ D → D ≢ + 0 × ∃ λ l′ → LowerTerms cs P t l′ ×
      (∀ r → ι (proj₁ (combination cs P l′) r) ≡ ι D ℚ.* rationalCombination l r)

    clear : ∀ t l → RationalLowerTerms t l → Cleared t l
    clear t []            ([] , [])             = + 1 , (λ ()) , [] , ([] , []) , λ r → sym (QP.*-zeroʳ (ι (+ 1)))
    clear t ((q , s) ∷ l) (ss ∷ std , lt ∷ below) = step (clear t l (std , below))
      where
      step : Cleared t l → Cleared t ((q , s) ∷ l)
      step (D , nz , l′ , (std′ , below′) , eq) =
        ↧ q ℤ.* D , nonzero-* {↧ q} (λ ()) nz ,
        ((D ℤ.* ↥ q) , s) ∷ map (λ p → ↧ q ℤ.* proj₁ p , proj₂ p) l′ ,
        (ss ∷ AllP.map⁺ std′ , lt ∷ AllP.map⁺ below′) , value
        where
        scaled : ∀ k l r → proj₁ (combination cs P (map (λ p → k ℤ.* proj₁ p , proj₂ p) l)) r ≡
          k ℤ.* proj₁ (combination cs P l) r
        scaled k []            r = sym (ZP.*-zeroʳ k)
        scaled k ((a , u) ∷ l) r = trans (cong₂ ℤ._+_ (ZP.*-assoc k a (proj₁ (polytabloidOf cs P u) r)) (scaled k l r))
          (sym (ZP.*-distribˡ-+ k (a ℤ.* proj₁ (polytabloidOf cs P u) r) (proj₁ (combination cs P l) r)))

        value : ∀ r → _ ≡ _
        value r = begin
          ι ((D ℤ.* ↥ q) ℤ.* E ℤ.+ proj₁ (combination cs P (map (λ p → ↧ q ℤ.* proj₁ p , proj₂ p) l′)) r)
            ≡⟨ cong (λ z → ι ((D ℤ.* ↥ q) ℤ.* E ℤ.+ z)) (scaled (↧ q) l′ r) ⟩
          ι ((D ℤ.* ↥ q) ℤ.* E ℤ.+ ↧ q ℤ.* C)
            ≡⟨ trans (+-homo ((D ℤ.* ↥ q) ℤ.* E) (↧ q ℤ.* C)) (cong₂ ℚ._+_ first second) ⟩
          (ι (↧ q) ℚ.* ι D) ℚ.* (q ℚ.* ι E) ℚ.+ (ι (↧ q) ℚ.* ι D) ℚ.* R
            ≡⟨ QP.*-distribˡ-+ (ι (↧ q) ℚ.* ι D) (q ℚ.* ι E) R ⟨
          (ι (↧ q) ℚ.* ι D) ℚ.* (q ℚ.* ι E ℚ.+ R)
            ≡⟨ cong (ℚ._* (q ℚ.* ι E ℚ.+ R)) (*-homo (↧ q) D) ⟨
          ι (↧ q ℤ.* D) ℚ.* (q ℚ.* ι E ℚ.+ R) ∎
          where
          open ≡-Reasoning
          E = proj₁ (polytabloidOf cs P s) r
          C = proj₁ (combination cs P l′) r
          R = rationalCombination l r
          second : ι (↧ q ℤ.* C) ≡ (ι (↧ q) ℚ.* ι D) ℚ.* R
          second = trans (*-homo (↧ q) C) (trans (cong (ι (↧ q) ℚ.*_) (eq r)) (sym (QP.*-assoc (ι (↧ q)) (ι D) R)))
          first : ι ((D ℤ.* ↥ q) ℤ.* E) ≡ (ι (↧ q) ℚ.* ι D) ℚ.* (q ℚ.* ι E)
          first = begin
            ι ((D ℤ.* ↥ q) ℤ.* E)                 ≡⟨ trans (*-homo (D ℤ.* ↥ q) E) (cong (ℚ._* ι E) (*-homo D (↥ q))) ⟩
            (ι D ℚ.* ι (↥ q)) ℚ.* ι E             ≡⟨ cong (λ z → (ι D ℚ.* z) ℚ.* ι E) (trans (ι-↥ q) (QP.*-comm q (ι (↧ q)))) ⟩
            (ι D ℚ.* (ι (↧ q) ℚ.* q)) ℚ.* ι E     ≡⟨ cong (ℚ._* ι E) (sym (QP.*-assoc (ι D) (ι (↧ q)) q)) ⟩
            ((ι D ℚ.* ι (↧ q)) ℚ.* q) ℚ.* ι E     ≡⟨ QP.*-assoc (ι D ℚ.* ι (↧ q)) q (ι E) ⟩
            (ι D ℚ.* ι (↧ q)) ℚ.* (q ℚ.* ι E)     ≡⟨ cong (ℚ._* (q ℚ.* ι E)) (QP.*-comm (ι D) (ι (↧ q))) ⟩
            (ι (↧ q) ℚ.* ι D) ℚ.* (q ℚ.* ι E)     ∎

  -- a rational combination of lower terms with the eigenvalues of t is 0
  rational-lower-zero : ∀ t → Standard (proj₁ t) → ∀ l → RationalLowerTerms t l →
    (∀ m r → X m (rationalCombination l) r ≡ ι (contentOf cs P t m) ℚ.* rationalCombination l r) →
    ∀ r → rationalCombination l r ≡ 0ℚ
  rational-lower-zero t st l low h = conclude (clear t l low)
    where
    conclude : Cleared t l → ∀ r → rationalCombination l r ≡ 0ℚ
    conclude (D , nz , l′ , low′ , eq) r = cancel nz
      (trans (sym (eq r)) (trans (cong ι (lower-eigenvector-zero cs P t st l′ low′ eigen r)) (sym (QP.*-zeroʳ (ι D)))))
      where
      u = combination cs P l′
      eigen : ∀ m s → proj₁ (jucysMurphy (TM.tabloidModule n ℓ) m u) s ≡ contentOf cs P t m ℤ.* proj₁ u s
      eigen m s = injective (begin
        ι (proj₁ (jucysMurphy (TM.tabloidModule n ℓ) m u) s)  ≡⟨ rationalJucysMurphy-ι m u s ⟩
        X m (ι ∘ proj₁ u) s                                  ≡⟨ rationalJucysMurphy-cong m eq s ⟩
        X m (λ x → ι D ℚ.* rationalCombination l x) s         ≡⟨ rationalJucysMurphy-* m (ι D) (rationalCombination l) s ⟩
        ι D ℚ.* X m (rationalCombination l) s                 ≡⟨ cong (ι D ℚ.*_) (h m s) ⟩
        ι D ℚ.* (ι c ℚ.* rationalCombination l s)             ≡⟨ swap-* (ι D) (ι c) (rationalCombination l s) ⟩
        ι c ℚ.* (ι D ℚ.* rationalCombination l s)             ≡⟨ cong (ι c ℚ.*_) (eq s) ⟨
        ι c ℚ.* ι (proj₁ u s)                                 ≡⟨ *-homo c (proj₁ u s) ⟨
        ι (c ℤ.* proj₁ u s)                                   ∎)
        where
        open ≡-Reasoning
        c = contentOf cs P t m

  private
    -1ℚ : ℚ
    -1ℚ = ℚ.- 1ℚ

    negate : List (ℚ × CT) → List (ℚ × CT)
    negate = map (λ p → -1ℚ ℚ.* proj₁ p , proj₂ p)

    difference-value : ∀ l k r → rationalCombination (l ++ negate k) r ≡
      rationalCombination l r ℚ.+ -1ℚ ℚ.* rationalCombination k r
    difference-value []            []            r = refl
    difference-value []            ((q , s) ∷ k) r = trans
      (cong₂ ℚ._+_ (QP.*-assoc -1ℚ q (e s r)) (trans (difference-value [] k r) (QP.+-identityˡ _)))
      (trans (sym (QP.*-distribˡ-+ -1ℚ (q ℚ.* e s r) (rationalCombination k r))) (sym (QP.+-identityˡ _)))
    difference-value ((q , s) ∷ l) k             r = trans
      (cong (λ z → q ℚ.* e s r ℚ.+ z) (difference-value l k r))
      (sym (QP.+-assoc (q ℚ.* e s r) (rationalCombination l r) (-1ℚ ℚ.* rationalCombination k r)))

  -- two seminormal vectors of t are equal
  seminormal-unique : ∀ t → Standard (proj₁ t) → ∀ l k → Seminormal t l → Seminormal t k →
    ∀ r → monic t l r ≡ monic t k r
  seminormal-unique t st l k ((sl , bl) , el) ((sk , bk) , ek) r = begin
    monic t l r                                          ≡⟨ split r ⟩
    d r ℚ.+ monic t k r                                  ≡⟨ cong (ℚ._+ monic t k r) (rational-lower-zero t st (l ++ negate k)
                                                             (AllP.++⁺ sl (AllP.map⁺ sk) , AllP.++⁺ bl (AllP.map⁺ bk)) eigen r) ⟩
    0ℚ ℚ.+ monic t k r                                   ≡⟨ QP.+-identityˡ (monic t k r) ⟩
    monic t k r                                          ∎
    where
    open ≡-Reasoning
    d : Tabloid ℓ n → ℚ
    d = rationalCombination (l ++ negate k)

    minus : ∀ x → -1ℚ ℚ.* x ≡ ℚ.- x
    minus x = trans (sym (QP.neg-distribˡ-* 1ℚ x)) (cong ℚ.-_ (QP.*-identityˡ x))

    -- monic t l = d + monic t k
    split : ∀ s → monic t l s ≡ d s ℚ.+ monic t k s
    split s = sym (begin
      d s ℚ.+ (E ℚ.+ K)                    ≡⟨ cong₂ ℚ._+_ (trans (difference-value l k s) (cong (L ℚ.+_) (minus K))) (QP.+-comm E K) ⟩
      (L ℚ.+ ℚ.- K) ℚ.+ (K ℚ.+ E)          ≡⟨ QP.+-assoc L (ℚ.- K) (K ℚ.+ E) ⟩
      L ℚ.+ (ℚ.- K ℚ.+ (K ℚ.+ E))          ≡⟨ cong (L ℚ.+_) (QP.+-assoc (ℚ.- K) K E) ⟨
      L ℚ.+ ((ℚ.- K ℚ.+ K) ℚ.+ E)          ≡⟨ cong (λ z → L ℚ.+ (z ℚ.+ E)) (QP.+-inverseˡ K) ⟩
      L ℚ.+ (0ℚ ℚ.+ E)                     ≡⟨ cong (L ℚ.+_) (QP.+-identityˡ E) ⟩
      L ℚ.+ E                              ≡⟨ QP.+-comm L E ⟩
      E ℚ.+ L                              ∎)
      where
      E = e t s
      L = rationalCombination l s
      K = rationalCombination k s

    cancelʳ : ∀ x y z → x ℚ.+ z ≡ y ℚ.+ z → x ≡ y
    cancelʳ x y z h = trans (sym (drop x)) (trans (cong (ℚ._+ ℚ.- z) h) (drop y))
      where
      drop : ∀ w → (w ℚ.+ z) ℚ.+ ℚ.- z ≡ w
      drop w = trans (QP.+-assoc w z (ℚ.- z)) (trans (cong (w ℚ.+_) (QP.+-inverseʳ z)) (QP.+-identityʳ w))

    eigen : ∀ m s → X m d s ≡ ι (contentOf cs P t m) ℚ.* d s
    eigen m s = cancelʳ (X m d s) (c ℚ.* d s) (c ℚ.* monic t k s) (begin
      X m d s ℚ.+ c ℚ.* monic t k s         ≡⟨ cong (X m d s ℚ.+_) (ek m s) ⟨
      X m d s ℚ.+ X m (monic t k) s         ≡⟨ rationalJucysMurphy-+ m d (monic t k) s ⟨
      X m (λ x → d x ℚ.+ monic t k x) s     ≡⟨ rationalJucysMurphy-cong m split s ⟨
      X m (monic t l) s                     ≡⟨ el m s ⟩
      c ℚ.* monic t l s                     ≡⟨ cong (c ℚ.*_) (split s) ⟩
      c ℚ.* (d s ℚ.+ monic t k s)           ≡⟨ QP.*-distribˡ-+ c (d s) (monic t k s) ⟩
      c ℚ.* d s ℚ.+ c ℚ.* monic t k s       ∎)
      where c = ι (contentOf cs P t m)

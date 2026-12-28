{-# OPTIONS --safe --without-K #-}

-- The Jucys-Murphy elements are triangular on the standard polytabloids.
--
-- Let cs be a partition shape (column lengths), t a standard tableau of shape cs, m an entry,
-- X_m = Σ_{i < m} (i m), and c_m(t) = column − row of the cell of m in t.  In the permutation
-- module on tabloids (integer coefficients)
--
--     X_m e_t = c_m(t) e_t + Σ_k a_k e_{s_k},
--
-- with every s_k standard and {s_k} strictly below {t} in the dominance order of tabloids
-- (`jucysMurphy-triangular`).  With `Arithmetic.StandardPolytabloidBasis` this says that the matrix
-- of X_m in the basis of standard polytabloids is triangular with the contents on the diagonal.
--
-- Proof.  Each (i m)·e_t is ± the polytabloid of a column-standard tableau, so X_m e_t − c_m(t) e_t
-- is a combination of standard polytabloids.  Its support lies strictly below {t}
-- (`Arithmetic.JucysMurphyTabloid.content-support`), and `Arithmetic.StandardExpansionBound` bounds
-- the tableaux.  No dominance bound for the Garnir straightening is used.
--
-- References: G. D. James, The Representation Theory of the Symmetric Groups, LNM 682 (1978),
-- §7-8; G. E. Murphy, A new construction of Young's seminormal representation of the symmetric
-- groups, J. Algebra 69 (1981), 287-297; A. Okounkov, A. Vershik, A new approach to
-- representation theory of symmetric groups, Selecta Math. 2 (1996), 581-605.
-- `examples/python/jucys_murphy_triangular_check.py` checks the statement for all partitions of
-- n ≤ 6.

module Arithmetic.PolytabloidContentTriangular where

open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ; _≤_; _∸_) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.ColumnGroup using (ColumnGroup)
open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.DecidableCount using (when)
open import Arithmetic.GarnirConjFixes using (conj-fixes-colstd)
open import Arithmetic.GarnirTableau using (rowOf; colOf)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.JucysMurphyTabloid
  using (jucysMurphy; jucysMurphy-term; jucysMurphy-coordinate; content; content-support)
open import Arithmetic.PolytabloidBoxExchange using (Filled)
open import Arithmetic.PolytabloidConjugation using (conj-fixes-step)
open import Arithmetic.PolytabloidTriangular using (coef)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound; cellAt; cell-cellAt)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedPermutationAction using (SPerm; transposition)
open import Arithmetic.SignedRepresentation using (module Representation)
open import Arithmetic.StandardExpansionBound using (below; below-◁; below-standard; standard-expansion-below)
open import Arithmetic.StandardPolytabloidBasis
  using (M; polytabloidOf; polytabloid-coordinate; standard-spans; tableaux; combination; combination-coordinate)
open import Arithmetic.StandardPolytabloidIndependence using (comb; colstd-rows)
open import Arithmetic.StraighteningSetoid using (ZModuleₛ; scale; ⟦++⟧; ⟦scale⟧)
open import Arithmetic.TableauBlocks using (cell-inj)
open import Arithmetic.TableauColumnStandardise using (colstd; colstd-ColumnStandard)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid; _◁_)
import Arithmetic.TabloidModule as TM
open import Arithmetic.TabloidSwapDominance using (RowIncreasing)
open import Arithmetic.ZActionModule using (ZAction)

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    pos : Tableau → Fin n → Fin ℓ × ℕ
    pos = TPB.pos (cell cs) rowBound (cell-inj cs)

    at : Tableau → Fin n → Fin n
    at = TPB.at (cell cs) rowBound (cell-inj cs)

    at-entry : ∀ t x → entry t (at t x) ≡ x
    at-entry = TPB.at-entry (cell cs) rowBound (cell-inj cs)

    toℕ-row : ∀ t x → toℕ (rowOf (pos t) x) ≡ row (at t x)
    toℕ-row t x = FinP.toℕ-fromℕ< (rowBound (at t x))

    module T = TM n ℓ

  -- the tabloid of a tableau
  tabloidOf : CT → Tabloid ℓ n
  tabloidOf t = rowOf (pos (proj₁ t))

  -- column − row of the cell of the entry x
  contentOf : CT → Fin n → ℤ
  contentOf t x = + col (at (proj₁ t) x) ℤ.- + row (at (proj₁ t) x)

  private
    ----------------------------------------------------------------------
    -- Positions in a tableau of partition shape

    filled : ∀ t → Filled (pos t) (colLen cs)
    filled t = record
      { bounded   = λ x → subst (_<ℕ colLen cs (col (at t x))) (sym (toℕ-row t x)) (cell-bound cs (at t x))
      ; filled    = λ j i lt → entry t (cellAt cs j i lt) , at-cell j i lt
      ; injective = TPB.pos-inj (cell cs) rowBound (cell-inj cs) t }
      where
      at-cell : ∀ j i (lt : i <ℕ colLen cs j) → colOf (pos t) (entry t (cellAt cs j i lt)) ≡ j ×
        toℕ (rowOf (pos t) (entry t (cellAt cs j i lt))) ≡ i
      at-cell j i lt = trans (cong col there) (cong proj₁ (cell-cellAt cs j i lt)) ,
        trans (toℕ-row t (entry t (cellAt cs j i lt))) (trans (cong row there) (cong proj₂ (cell-cellAt cs j i lt)))
        where
        there : at t (entry t (cellAt cs j i lt)) ≡ cellAt cs j i lt
        there = TPB.at-unique (cell cs) rowBound (cell-inj cs) t (cellAt cs j i lt) (entry t (cellAt cs j i lt)) refl

    antitone : ∀ {i j} → i ≤ j → colLen cs j ≤ colLen cs i
    antitone {i} {j} le = subst (λ k → colLen cs k ≤ colLen cs i) (ℕP.m+[n∸m]≡n le) (colLen-mono cs P i (j ∸ i))

    increasing : ∀ t → RowStandard t → RowIncreasing (pos t)
    increasing t rs x y same lt = subst₂ Fin._<_ (at-entry t x) (at-entry t y)
      (rs (at t x) (at t y) (trans (sym (toℕ-row t x)) (trans (cong toℕ same) (toℕ-row t y))) lt)

    ----------------------------------------------------------------------
    -- The span of the standard polytabloids

    open ZModuleₛ (M cs P) using (V; _≈_; _⊕_; 0v; _∙_)
    module V = ZModuleₛ (M cs P)

    StandardTerm : ℤ × CT → Set
    StandardTerm p = Standard (proj₁ (proj₂ p))

    InSpan : V → Set
    InSpan v = ∃ λ l → All StandardTerm l × v ≈ combination cs P l

    span-≈ : ∀ {v w} → v ≈ w → InSpan w → InSpan v
    span-≈ {v} {w} e (l , std , eq) = l , std , V.trans {v} {w} {combination cs P l} e eq

    span-0 : InSpan 0v
    span-0 = [] , [] , V.refl {0v}

    span-⊕ : ∀ v w → InSpan v → InSpan w → InSpan (v ⊕ w)
    span-⊕ v w (a , sa , ea) (b , sb , eb) = a ++ b , AllP.++⁺ sa sb ,
      λ r → trans (cong₂ ℤ._+_ (ea r) (eb r)) (sym (⟦++⟧ (M cs P) (polytabloidOf cs P) a b r))

    span-∙ : ∀ c v → InSpan v → InSpan (c ∙ v)
    span-∙ c v (l , std , e) = scale (M cs P) (polytabloidOf cs P) c l , AllP.map⁺ std ,
      λ r → trans (cong (c ℤ.*_) (e r)) (sym (⟦scale⟧ (M cs P) (polytabloidOf cs P) c l r))

    span-sum : ∀ {k} (g : Fin k → V) → (∀ i → InSpan (g i)) →
      InSpan (Sum.sum (AbelianGroup.commutativeMonoid T.group) g)
    span-sum {ℕ.zero}  g h = span-0
    span-sum {ℕ.suc _} g h = span-⊕ (g zero) (Sum.sum (AbelianGroup.commutativeMonoid T.group) (g ∘ suc))
      (h zero) (span-sum (g ∘ suc) (h ∘ suc))

    span-sign : ∀ b v → InSpan v → InSpan (Signed.sg T.group b v)
    span-sign false v h = h
    span-sign true  v h = span-≈ {Signed.sg T.group true v} { -[1+ 0 ] ∙ v}
      (λ r → sym (ZAction.·-neg T.scalars v r)) (span-∙ -[1+ 0 ] v h)

    -- a permutation maps e_t to ± the polytabloid of a column-standard tableau
    span-act : ∀ (σ : SPerm (Fin n)) (t : CT) →
      InSpan (Representation._·_ T.tabloidModule σ (polytabloidOf cs P t))
    span-act σ t′@(t , cst) = go (conj-fixes-colstd cs rowBound T.tabloidModule T.tabloidVectors t σt σ refl)
      where
      σt : Tableau
      σt = TPB.act (cell cs) rowBound (cell-inj cs) σ t
      u : CT
      u = colstd cs σt , colstd-ColumnStandard cs σt
      go : _ → _
      go (b , fixes) = span-≈ {Representation._·_ T.tabloidModule σ (polytabloidOf cs P t′)} {Signed.sg T.group b (polytabloidOf cs P u)}
        (conj-fixes-step T.tabloidModule T.tabloidVectors (pos t) (ColumnGroup ℕP._≟_ (pos t)) {σ} {b}
          {polytabloidOf cs P u} fixes)
        (span-sign b (polytabloidOf cs P u) (standard-spans cs P u))

    span-jucysMurphy : ∀ m t → InSpan (jucysMurphy T.tabloidModule m (polytabloidOf cs P t))
    span-jucysMurphy m t = span-sum _ (λ i → term i (i FinP.<? m))
      where
      term : ∀ i (d : Dec (i Fin.< m)) → InSpan (jucysMurphy-term T.tabloidModule m (polytabloidOf cs P t) i d)
      term i (yes p) = span-act (transposition i m (FinP.<⇒≢ p)) t
      term i (no _)  = span-0

    -- add the proofs of column-standardness
    lift : ∀ l → All (λ p → Standard (proj₂ p)) l → ∃ λ l′ → tableaux cs P l′ ≡ l
    lift []            []         = [] , refl
    lift ((c , t) ∷ l) (st ∷ sts) = (c , t , proj₁ st) ∷ proj₁ (lift l sts) , cong ((c , t) ∷_) (proj₂ (lift l sts))

  -- X_m e_t = c_m(t) e_t + Σ_k a_k e_{s_k}, s_k standard, {s_k} strictly below {t}
  jucysMurphy-triangular : ∀ (t : CT) → Standard (proj₁ t) → ∀ (m : Fin n) →
    ∃ λ (l : List (ℤ × CT)) →
      All (λ p → Standard (proj₁ (proj₂ p))) l ×
      All (λ p → tabloidOf (proj₂ p) ◁ tabloidOf t) l ×
      ZModuleₛ._≈_ (M cs P) (jucysMurphy (TM.tabloidModule n ℓ) m (polytabloidOf cs P t))
        (ZModuleₛ._⊕_ (M cs P) (ZModuleₛ._∙_ (M cs P) (contentOf t m) (polytabloidOf cs P t))
          (combination cs P l))
  jucysMurphy-triangular t st m = finish (span-⊕ Xe ((- c) ∙ e) (span-jucysMurphy m t) (span-∙ (- c) e (standard-spans cs P t)))
    where
    e Xe : V
    e  = polytabloidOf cs P t
    Xe = jucysMurphy T.tabloidModule m e

    c : ℤ
    c = contentOf t m

    q : Tabloid ℓ n → ℤ
    q = coef (pos (proj₁ t))

    c-content : content (pos (proj₁ t)) m ≡ c
    c-content = cong (λ k → + col (at (proj₁ t) m) ℤ.- + k) (toℕ-row (proj₁ t) m)

    e-coordinate : ∀ r → proj₁ e r ≡ q r
    e-coordinate = polytabloid-coordinate (pos (proj₁ t))

    cancel : ∀ x y → (x ℤ.+ (- c) ℤ.* y) ℤ.+ c ℤ.* y ≡ x
    cancel x y = trans (ZP.+-assoc x ((- c) ℤ.* y) (c ℤ.* y))
      (trans (cong (λ z → x ℤ.+ z) (trans (sym (ZP.*-distribʳ-+ y (- c) c))
          (trans (cong (ℤ._* y) (ZP.+-inverseˡ c)) (ZP.*-zeroˡ y))))
        (ZP.+-identityʳ x))

    -- the support of X_m e_t − c e_t
    support : ∀ r → proj₁ Xe r ℤ.+ (- c) ℤ.* proj₁ e r ≢ + 0 → r ◁ tabloidOf t
    support r nz = content-support (pos (proj₁ t)) (filled (proj₁ t)) antitone
      (colstd-rows (cell cs) rowBound (cell-inj cs) (proj₁ t) (proj₁ st))
      (increasing (proj₁ t) (proj₂ st)) m r
      (λ eq → nz (trans (cong₂ ℤ._+_
          (trans (jucysMurphy-coordinate m e r)
            (trans (Sum.sum-cong-≗ ZP.+-0-commutativeMonoid
                {n} {λ i → when (i FinP.<? m) (proj₁ e (r ∘ PC.transpose i m))}
                {λ i → when (i FinP.<? m) (q (r ∘ PC.transpose i m))}
                (λ i → cong (when (i FinP.<? m)) (e-coordinate (r ∘ PC.transpose i m))))
              (trans eq (cong (ℤ._* q r) c-content))))
          (trans (cong ((- c) ℤ.*_) (e-coordinate r)) (sym (ZP.neg-distribˡ-* c (q r)))))
        (ZP.+-inverseʳ (c ℤ.* q r))))

    finish : InSpan (Xe ⊕ ((- c) ∙ e)) → _
    finish (l , std , eq) = l′ , AllP.map⁻ (subst (All (λ p → Standard (proj₂ p))) (sym l′-eq) lower-std) ,
        AllP.map⁻ (subst (All (λ p → rowOf (pos (proj₂ p)) ◁ tabloidOf t)) (sym l′-eq)
          (below-◁ cs rowBound (tabloidOf t) (tableaux cs P l))) ,
        final
      where
      sumOf : List (ℤ × Tableau) → Tabloid ℓ n → ℤ
      sumOf = comb (cell cs) rowBound (cell-inj cs)
      lower : List (ℤ × Tableau)
      lower = below cs rowBound (tabloidOf t) (tableaux cs P l)
      lower-std : All (λ p → Standard (proj₂ p)) lower
      lower-std = below-standard cs rowBound (tabloidOf t) (tableaux cs P l) (AllP.map⁺ std)
      l′ : List (ℤ × CT)
      l′ = proj₁ (lift lower lower-std)
      l′-eq : tableaux cs P l′ ≡ lower
      l′-eq = proj₂ (lift lower lower-std)

      difference : ∀ r → proj₁ Xe r ℤ.+ (- c) ℤ.* proj₁ e r ≡ sumOf (tableaux cs P l) r
      difference r = trans (eq r) (combination-coordinate cs P l r)

      lower-sum : ∀ r → sumOf (tableaux cs P l) r ≡ proj₁ (combination cs P l′) r
      lower-sum r = trans (standard-expansion-below cs rowBound (tabloidOf t) (tableaux cs P l) (AllP.map⁺ std)
          (λ s nz → support s (λ z → nz (trans (sym (difference s)) z))) r)
        (trans (cong (λ k → sumOf k r) (sym l′-eq)) (sym (combination-coordinate cs P l′ r)))

      final : ∀ r → proj₁ Xe r ≡ c ℤ.* proj₁ e r ℤ.+ proj₁ (combination cs P l′) r
      final r = trans (sym (cancel (proj₁ Xe r) (proj₁ e r)))
        (trans (ZP.+-comm (proj₁ Xe r ℤ.+ (- c) ℤ.* proj₁ e r) (c ℤ.* proj₁ e r))
          (cong (λ z → c ℤ.* proj₁ e r ℤ.+ z) (trans (difference r) (lower-sum r))))

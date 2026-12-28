{-# OPTIONS --safe --without-K #-}

-- Common eigenvectors of the Jucys-Murphy elements in the span of the standard polytabloids.
--
-- Let t be a standard tableau of partition shape and c_m(t) = column − row of the entry m.  In
-- the permutation module on tabloids with integer coefficients:
--   * `integral-eigenvector`: some v = N e_t + Σ_k a_k e_{s_k}, with N ≠ 0, s_k standard and
--     {s_k} strictly below {t} in dominance, satisfies X_m v = c_m(t) v for every m;
--   * `lower-eigenvector-zero`: if Σ_k a_k e_{s_k}, with such s_k, satisfies the same equations,
--     it is 0.  So v is determined by N.
--
-- Proof.  Apply `Arithmetic.TriangularEigenvector`.  The X_m commute, they are triangular on the
-- standard polytabloids, strict dominance is well founded, and standard tableaux with different
-- tabloids have different content vectors.
--
-- References: G. E. Murphy, A new construction of Young's seminormal representation of the
-- symmetric groups, J. Algebra 69 (1981), 287-297; A. Okounkov, A. Vershik, A new approach to
-- representation theory of symmetric groups, Selecta Math. 2 (1996), 581-605.

module Arithmetic.JucysMurphyCommonEigenvector where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Data.Vec.Base using (lookup)
import Induction.WellFounded as WF
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
import Relation.Binary.Construct.On as On

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.JucysMurphyTabloid using (jucysMurphy)
open import Arithmetic.JucysMurphyTabloidCommute
  using (jucysMurphy-cong; jucysMurphy-⊕; jucysMurphy-∙; jucysMurphy-commute)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf; contentOf; jucysMurphy-triangular)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.StandardContentInjective using (contentOf-separates)
open import Arithmetic.StandardPolytabloidBasis using (M; polytabloidOf; combination)
open import Arithmetic.StraighteningSetoid using (ZModuleₛ)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (_◁_; ◁-trans; ◁-irrefl; ◁-cong)
open import Arithmetic.TabloidDominanceWellFounded using (◁-wellFounded)
import Arithmetic.TabloidModule as TM
import Arithmetic.TriangularEigenvector as TE

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)
  open ZModuleₛ (M cs P) using (V; _≈_; _⊕_; 0v; _∙_)

  private
    n = size cs
    ℓ = colLen cs 0

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    X : Fin n → V → V
    X = jucysMurphy (TM.tabloidModule n ℓ)

  -- a combination of standard polytabloids with tabloids strictly below {t}
  LowerTerms : CT → List (ℤ × CT) → Set
  LowerTerms t l = All (λ p → Standard (proj₁ (proj₂ p))) l ×
                   All (λ p → tabloidOf cs P (proj₂ p) ◁ tabloidOf cs P t) l

  -- tableaux with the same word have the same tabloid
  tabloidOf-word : ∀ (s t : CT) → word (proj₁ s) ≡ word (proj₁ t) →
    ∀ x → tabloidOf cs P s x ≡ tabloidOf cs P t x
  tabloidOf-word (s , _) (t , _) e x = cong proj₁ (TPB.pos-cong (cell cs) rowBound (cell-inj cs) s t (sym same))
    where
    at : Tableau → Fin n → Fin n
    at = TPB.at (cell cs) rowBound (cell-inj cs)
    same : at t x ≡ at s x
    same = TPB.at-unique (cell cs) rowBound (cell-inj cs) t (at s x) x
      (trans (cong (λ w → lookup w (at s x)) (sym e)) (TPB.at-entry (cell cs) rowBound (cell-inj cs) s x))

  -- the contents separate standard tableaux that are comparable in dominance
  dominance-separates : ∀ (s t : CT) → Standard (proj₁ s) → Standard (proj₁ t) →
    tabloidOf cs P s ◁ tabloidOf cs P t → ∃ λ m → contentOf cs P s m ≢ contentOf cs P t m
  dominance-separates s t ss st lt = contentOf-separates cs P s t ss st
    (λ e → ◁-irrefl (◁-cong (tabloidOf-word s t e) (λ _ → refl) lt))

  private
    ⊕-comm : ∀ x y → (x ⊕ y) ≈ (y ⊕ x)
    ⊕-comm x y r = ZP.+-comm (proj₁ x r) (proj₁ y r)

    ∙-distribʳ : ∀ c d x → ((c ℤ.+ d) ∙ x) ≈ ((c ∙ x) ⊕ (d ∙ x))
    ∙-distribʳ c d x r = ZP.*-distribʳ-+ (proj₁ x r) c d

    ∙-zeroˡ : ∀ x → ((+ 0) ∙ x) ≈ 0v
    ∙-zeroˡ x r = ZP.*-zeroˡ (proj₁ x r)

    X-linear : ∀ m → TE.Linear (M cs P) ⊕-comm ∙-distribʳ ∙-zeroˡ (X m)
    X-linear m = record
      { cong-≈ = λ {f} {g} → jucysMurphy-cong m {f} {g}
      ; add    = jucysMurphy-⊕ m
      ; mul    = jucysMurphy-∙ m }

    _◁CT_ : CT → CT → Set
    s ◁CT t = tabloidOf cs P s ◁ tabloidOf cs P t

    ◁CT-wellFounded : WF.WellFounded _◁CT_
    ◁CT-wellFounded = On.wellFounded (tabloidOf cs P) ◁-wellFounded

    triangular : ∀ t → Standard (proj₁ t) → ∀ m → ∃ λ l → LowerTerms t l ×
      X m (polytabloidOf cs P t) ≈ ((contentOf cs P t m ∙ polytabloidOf cs P t) ⊕ combination cs P l)
    triangular t st m = regroup (jucysMurphy-triangular cs P t st m)
      where
      regroup : _ → _
      regroup (l , std , below , e) = l , (std , below) , e

  -- N e_t + Σ_k a_k e_{s_k} with X_m v = c_m(t) v for every m
  integral-eigenvector : ∀ t → Standard (proj₁ t) → ∃ λ N → N ≢ + 0 × ∃ λ l → LowerTerms t l ×
    (∀ m → X m ((N ∙ polytabloidOf cs P t) ⊕ combination cs P l) ≈
           (contentOf cs P t m ∙ ((N ∙ polytabloidOf cs P t) ⊕ combination cs P l)))
  integral-eigenvector = TE.eigenvector (M cs P) ⊕-comm ∙-distribʳ ∙-zeroˡ X X-linear jucysMurphy-commute
    (polytabloidOf cs P) (λ t → Standard (proj₁ t)) _◁CT_ ◁CT-wellFounded ◁-trans (contentOf cs P)
    triangular dominance-separates

  -- a combination of lower terms with the eigenvalues of t is 0
  lower-eigenvector-zero : ∀ t → Standard (proj₁ t) → ∀ l → LowerTerms t l →
    (∀ m → X m (combination cs P l) ≈ (contentOf cs P t m ∙ combination cs P l)) → combination cs P l ≈ 0v
  lower-eigenvector-zero t st l low h = cancel
    (TE.eigenvector-unique (M cs P) ⊕-comm ∙-distribʳ ∙-zeroˡ X X-linear jucysMurphy-commute
      (polytabloidOf cs P) (λ t → Standard (proj₁ t)) _◁CT_ ◁CT-wellFounded ◁-trans (contentOf cs P)
      triangular dominance-separates t st l low h)
    where
    cancel : (∃ λ N → N ≢ + 0 × (N ∙ combination cs P l) ≈ 0v) → combination cs P l ≈ 0v
    cancel (N , nz , e) r = [ (λ z → ⊥-elim (nz z)) , (λ z → z) ]′ (ZP.i*j≡0⇒i≡0∨j≡0 N (e r))

{-# OPTIONS --safe --without-K #-}
-- A standard tableau is determined by the contents of its entries.
--
-- Shape a × k; content_t(μ) = column − row of the box of t that holds the entry μ.
--
-- Theorem (`content-injective`).  If content_s(μ) = content_t(μ) for every entry μ, then s and t have the same entries.
-- Proof.  Induction on μ: assume that every e < μ lies in the same box of s and t.  Let μ lie in the box (c, r) of s and in
-- (c′, r′) of t, where c − r = c′ − r′.  If r < r′, then also c < c′, so e = t(c, r) < t(c′, r′) = μ.  By induction e lies in
-- the box (c, r) of s, which holds μ, a contradiction.  The case r′ < r is symmetric, and r = r′ gives c = c′.
-- So the joint eigenvalues of the Jucys–Murphy elements separate the standard tableaux.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, §§5–6; G. E. Murphy, J. Algebra 69 (1981) 287–297.
module Arithmetic.ContentSeparation where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; _<_)
open import Data.Fin.Properties using (<-cmp; toℕ-injective)
open import Data.Fin.Induction using (<-wellFounded)
open import Data.Integer.Base as ZB using (ℤ; +_; _+_; _-_; -_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Empty using (⊥-elim)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Tensor.WordBasis using (Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using (rect; box)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc; _≈π_)
open import Arithmetic.JucysMurphyMatrix using (column-of; row-of; entry-of; content)

-- c − r = c′ − r′ in ℤ is c + r′ = c′ + r in ℕ.
difference : ∀ c r c′ r′ → + c - + r ≡ + c′ - + r′ → c ℕ.+ r′ ≡ c′ ℕ.+ r
difference c r c′ r′ e = Z.+-injective (trans (Z.pos-+ c r′)
  (trans (left (+ c) (+ r) (+ r′)) (trans (cong (λ z → z + (+ r + + r′)) e) (trans (right (+ c′) (+ r) (+ r′)) (sym (Z.pos-+ c′ r))))))
  where
  open +-*-Solver
  left : ∀ c r r′ → c + r′ ≡ (c - r) + (r + r′)
  left = solve 3 (λ c r r′ → c :+ r′ := (c :- r) :+ (r :+ r′)) refl
  right : ∀ c′ r r′ → (c′ - r′) + (r + r′) ≡ c′ + r
  right = solve 3 (λ c′ r r′ → (c′ :- r′) :+ (r :+ r′) := c′ :+ r) refl

module _ {a k : ℕ} where
  private
    d = size (rect a k)

    place : StdTab a k → Fin d → Fin d
    place t = Perm.π⁻¹ (tab t)

    col : StdTab a k → Fin d → Fin k
    col t = column-of {a} {k} (tab t)

    row : StdTab a k → Fin d → Fin a
    row t = row-of {a} {k} (tab t)

    holds : ∀ t μ → box (col t μ) (row t μ) ≡ place t μ
    holds t μ = trans (sym (Perm.π⁻¹π (tab t) _)) (cong (place t) (entry-of {a} {k} (tab t) μ))

    -- If the smaller entries agree, μ is not strictly further down and to the right in t.
    no-shift : ∀ s t μ → (∀ e → e < μ → place s e ≡ place t e) → row s μ < row t μ → ¬ col s μ < col t μ
    no-shift s t μ ih r<r′ c<c′ = NP.<-irrefl (cong toℕ same) e<μ
      where
      b = box (col s μ) (row s μ)
      e : Fin d
      e = Perm.π (tab t) b
      e<μ : e < μ
      e<μ = NP.<-trans (row-inc t (row s μ) (col s μ) (col t μ) c<c′)
        (subst (Perm.π (tab t) (box (col t μ) (row s μ)) <_) (entry-of {a} {k} (tab t) μ) (col-inc t (col t μ) (row s μ) (row t μ) r<r′))
      same : e ≡ μ
      same = trans (sym (Perm.ππ⁻¹ (tab s) e)) (trans (cong (Perm.π (tab s)) (trans (ih e e<μ) (Perm.π⁻¹π (tab t) b))) (entry-of {a} {k} (tab s) μ))

    Same : StdTab a k → StdTab a k → Set
    Same s t = ∀ μ → content {a} {k} (tab s) μ ≡ content {a} {k} (tab t) μ

    balance : ∀ {s t} → Same s t → ∀ μ → toℕ (col s μ) ℕ.+ toℕ (row t μ) ≡ toℕ (col t μ) ℕ.+ toℕ (row s μ)
    balance {s} {t} h μ = difference (toℕ (col s μ)) (toℕ (row s μ)) (toℕ (col t μ)) (toℕ (row t μ)) (h μ)

    -- With equal contents, a lower row means a later column.
    right-of : ∀ {c r c′ r′} → c ℕ.+ r′ ≡ c′ ℕ.+ r → r ℕ.< r′ → c ℕ.< c′
    right-of {c} {r} {c′} {r′} e r<r′ = NP.+-cancelʳ-< r c c′ (subst (c ℕ.+ r ℕ.<_) e (NP.+-monoʳ-< c r<r′))

    step : ∀ s t → Same s t → ∀ μ → (∀ e → e < μ → place s e ≡ place t e) → Tri (row s μ < row t μ) (row s μ ≡ row t μ) (row t μ < row s μ) →
      place s μ ≡ place t μ
    step s t h μ ih (tri< lt _ _) = ⊥-elim (no-shift s t μ ih lt (right-of (balance {s} {t} h μ) lt))
    step s t h μ ih (tri> _ _ gt) = ⊥-elim (no-shift t s μ (λ e lt → sym (ih e lt)) gt (right-of (sym (balance {s} {t} h μ)) gt))
    step s t h μ ih (tri≈ _ e _) = trans (sym (holds s μ)) (trans (cong₂ box same-column e) (holds t μ))
      where
      same-column : col s μ ≡ col t μ
      same-column = toℕ-injective (NP.+-cancelʳ-≡ (toℕ (row s μ)) (toℕ (col s μ)) (toℕ (col t μ))
        (trans (cong (λ r → toℕ (col s μ) ℕ.+ toℕ r) e) (balance {s} {t} h μ)))

    same-place : ∀ s t → Same s t → ∀ μ → Acc _<_ μ → place s μ ≡ place t μ
    same-place s t h μ (acc rs) = step s t h μ (λ e e<μ → same-place s t h e (rs e<μ)) (<-cmp (row s μ) (row t μ))

  content-injective : ∀ s t → (∀ μ → content {a} {k} (tab s) μ ≡ content {a} {k} (tab t) μ) → s ≈π t
  content-injective s t h b = sym (trans (cong (Perm.π (tab t)) (trans (sym (Perm.π⁻¹π (tab s) b)) (same-place s t h μ (<-wellFounded μ))))
      (Perm.ππ⁻¹ (tab t) μ))
    where
    μ : Fin d
    μ = Perm.π (tab s) b

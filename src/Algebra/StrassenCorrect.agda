{-# OPTIONS --safe --without-K #-}
-- Strassen's 7-multiplication scheme computes the 2×2 product: the correctness half of
-- the certificate whose cost half is `Algebra.RecursiveCost.strassen-cert`.
--
-- For a 2×2 matrix with entries a b / c d times e f / g h, the scheme forms seven products
--     m₁ = (a + d)(e + h)   m₂ = (c + d) e    m₃ = a (f − h)   m₄ = d (g − e)
--     m₅ = (a + b) h        m₆ = (c − a)(e + f)   m₇ = (b − d)(g + h)
-- and recovers the entries as m₁ + m₄ − m₅ + m₇, m₃ + m₅, m₂ + m₄, m₁ − m₂ + m₃ + m₆.
-- `strassen-correct` proves that these equal the entries of the standard product over any commutative ring R,
-- as an identity of polynomials with integer coefficients in the eight entries.
-- It holds with blocks in place of scalars too (the recursion in `Algebra.RecursiveCost`), because
-- every product above keeps its left factor on the left; that block version needs a noncommutative
-- ring and is not proved here. Source: V. Strassen, "Gaussian elimination is not optimal",
-- Numer. Math. 13 (1969), 354–356.
open import Algebra.Bundles using (Ring)
module Algebra.StrassenCorrect {r ℓ} (R : Ring r ℓ) where

open Ring R renaming (Carrier to A)
open import Algebra.NoncommutativeSolver R using (Expr; var; _⊕_; _⊗_; ⊝_; ⟦_⟧; solve)
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; _∷_; []; lookup)

record M2 : Set r where
  constructor mat
  field a b c d : A

open M2

-- Entrywise equality of 2×2 matrices.
infix 4 _≋_
record _≋_ (x y : M2) : Set ℓ where
  constructor eq
  field
    a≈ : a x ≈ a y
    b≈ : b x ≈ b y
    c≈ : c x ≈ c y
    d≈ : d x ≈ d y

-- The standard product, 8 multiplications.
standard : M2 → M2 → M2
standard x y = mat (a x * a y + b x * c y) (a x * b y + b x * d y)
                   (c x * a y + d x * c y) (c x * b y + d x * d y)

-- Strassen, 7 multiplications.
strassen : M2 → M2 → M2
strassen x y = mat (m₁ + m₄ - m₅ + m₇) (m₃ + m₅) (m₂ + m₄) (m₁ - m₂ + m₃ + m₆)
  where
  m₁ = (a x + d x) * (a y + d y)
  m₂ = (c x + d x) * a y
  m₃ = a x * (b y - d y)
  m₄ = d x * (c y - a y)
  m₅ = (a x + b x) * d y
  m₆ = (c x - a x) * (a y + b y)
  m₇ = (b x - d x) * (c y + d y)

private
  -- the eight entries as variables: a b c d are the left matrix, e f g h the right one
  va vb vc vd ve vf vg vh : Expr 8
  va = var f0
  vb = var (fs f0)
  vc = var (fs (fs f0))
  vd = var (fs (fs (fs f0)))
  ve = var (fs (fs (fs (fs f0))))
  vf = var (fs (fs (fs (fs (fs f0)))))
  vg = var (fs (fs (fs (fs (fs (fs f0))))))
  vh = var (fs (fs (fs (fs (fs (fs (fs f0)))))))

  _⊖_ : Expr 8 → Expr 8 → Expr 8
  p ⊖ q = p ⊕ (⊝ q)

  m₁ m₂ m₃ m₄ m₅ m₆ m₇ : Expr 8
  m₁ = (va ⊕ vd) ⊗ (ve ⊕ vh)
  m₂ = (vc ⊕ vd) ⊗ ve
  m₃ = va ⊗ (vf ⊖ vh)
  m₄ = vd ⊗ (vg ⊖ ve)
  m₅ = (va ⊕ vb) ⊗ vh
  m₆ = (vc ⊖ va) ⊗ (ve ⊕ vf)
  m₇ = (vb ⊖ vd) ⊗ (vg ⊕ vh)

strassen-correct : ∀ x y → strassen x y ≋ standard x y
strassen-correct (mat a b c d) (mat e f g h) = eq
  (S (((m₁ ⊕ m₄) ⊖ m₅) ⊕ m₇) ((va ⊗ ve) ⊕ (vb ⊗ vg)) tt)
  (S (m₃ ⊕ m₅) ((va ⊗ vf) ⊕ (vb ⊗ vh)) tt)
  (S (m₂ ⊕ m₄) ((vc ⊗ ve) ⊕ (vd ⊗ vg)) tt)
  (S (((m₁ ⊖ m₂) ⊕ m₃) ⊕ m₆) ((vc ⊗ vf) ⊕ (vd ⊗ vh)) tt)
  where
  ρ : Fin 8 → A
  ρ = lookup (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])
  S = solve ρ

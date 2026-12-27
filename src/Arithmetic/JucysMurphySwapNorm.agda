{-# OPTIONS --safe --without-K #-}
-- Squared norm of the exchanged Jucys–Murphy eigenvector: the swap formula ‖F̂′‖² = (1 − Δ⁻²)‖F̂‖² in cleared form.
--
-- Setting of `Arithmetic.JucysMurphySwap`: y = x + 1, σ = (x y), (σT)(w) = T(σ·w), X_μ T = β(μ) T for all μ, Δ = β(y) − β(x),
-- g = Δ·σT − T (`intertwined`), and ⟨u, v⟩ = Σ_w u(w) v(w).
--
-- Theorem.
--   * `cross-inner`:  Δ · ⟨σT, T⟩ = ⟨T, T⟩.
--   * `norm-swapped`: ⟨σT, σT⟩ = ⟨T, T⟩.
--   * `norm-intertwined`: ⟨g, g⟩ = (Δ² − 1) · ⟨T, T⟩.
-- Dividing g by Δ gives the normalised vector T′ = σT − Δ⁻¹T with ‖T′‖² = (1 − Δ⁻²)‖T‖², the factor of the Young swap formula
-- (Okounkov–Vershik, Selecta Math. 2 (1996) 581–605, §4).
--
-- Proof of `cross-inner`.  X_y is self-adjoint (`Arithmetic.JucysMurphyEigenvector.jm-self-adjoint`), so
-- ⟨X_y σT, T⟩ = ⟨σT, X_y T⟩ = β(y)⟨σT, T⟩.  By `jm-upper`, X_y σT = T + σ(X_x T) = T + β(x) σT, so
-- ⟨X_y σT, T⟩ = ⟨T, T⟩ + β(x)⟨σT, T⟩.  Subtract.
-- `norm-intertwined` expands ⟨g, g⟩ bilinearly, with ⟨σT, σT⟩ = ⟨T, T⟩ (σ is an isometry, `Tensor.WordPermutation.inner-act`).
module Arithmetic.JucysMurphySwapNorm where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Tensor.WordBasis using (Word; act; inner)
open import Tensor.WordPermutation using (inner-act)
open import Arithmetic.JucysMurphyGroupAlgebra using (jmE)
open import Arithmetic.JucysMurphyEigenvector using (inner-cong; inner-comm; inner-combination; jm-self-adjoint)
import Arithmetic.JucysMurphySwap as S

module Norm (a : ℕ) {d : ℕ} {x y : Fin d} (xy : toℕ y ≡ suc (toℕ x)) where
  open S.Exchange a xy using (σ; swapped; jm-upper)
  open import Arithmetic.PermWordAction a d using (Tensor; _▷_)

  private
    open +-*-Solver

    X : Fin d → Tensor → Tensor
    X μ = _▷_ (jmE (toℕ μ))

    -- ⟨c·p + e·q, v⟩ = c⟨p, v⟩ + e⟨q, v⟩
    lin : ∀ (c e : ℤ) (p q v : Tensor) → inner (λ w → c * p w + e * q w) v ≡ c * inner p v + e * inner q v
    lin c e p q v = trans (inner-cong {x = λ w → c * p w + e * q w} {y = v} pt (λ _ → refl))
      (trans (inner-combination {a} {d} {2} co fm v) (cong (_+_ (c * inner p v)) (Z.+-identityʳ (e * inner q v))))
      where
      co : Fin 2 → ℤ
      co zero = c
      co (suc _) = e
      fm : Fin 2 → Tensor
      fm zero = p
      fm (suc _) = q
      pt : ∀ w → c * p w + e * q w ≡ c * p w + (e * q w + + 0)
      pt w = cong (_+_ (c * p w)) (sym (Z.+-identityʳ (e * q w)))

  module _ (T : Tensor) (β : Fin d → ℤ) (eigen : ∀ μ w → X μ T w ≡ β μ * T w) where
    private
      Δ : ℤ
      Δ = β y - β x

      N P : ℤ
      N = inner T T
      P = inner (swapped T) T

      scal : ∀ (c : ℤ) (p v : Tensor) → inner (λ w → c * p w) v ≡ c * inner p v
      scal c p v = trans (inner-cong {x = λ w → c * p w} {y = v} (λ w → sym (Z.+-identityʳ (c * p w))) (λ _ → refl))
        (trans (inner-cong {x = λ w → c * p w + + 0} {x′ = λ w → c * p w + + 0 * p w} {y = v} (λ w → cong (_+_ (c * p w)) (sym (Z.*-zeroˡ (p w)))) (λ _ → refl))
          (trans (lin c (+ 0) p p v) (trans (cong (_+_ (c * inner p v)) (Z.*-zeroˡ (inner p v))) (Z.+-identityʳ _))))

      -- ⟨X_y σT, T⟩ computed twice.
      left : inner (X y (swapped T)) T ≡ + 1 * N + β x * P
      left = trans (inner-cong {x = X y (swapped T)} {x′ = λ w → + 1 * T w + β x * swapped T w} {y = T}
          (λ w → trans (jm-upper T w) (cong₂ _+_ (sym (Z.*-identityˡ (T w))) (eigen x (act σ w)))) (λ _ → refl))
        (lin (+ 1) (β x) T (swapped T) T)

      right : inner (X y (swapped T)) T ≡ β y * P
      right = trans (jm-self-adjoint y (swapped T) T)
        (trans (inner-comm (swapped T) (X y T))
          (trans (inner-cong {x = X y T} {x′ = λ w → β y * T w} {y = swapped T} (eigen y) (λ _ → refl)) (trans (scal (β y) T (swapped T)) (cong (β y *_) (inner-comm T (swapped T))))))

      cross : Δ * P ≡ N
      cross = trans (solve 3 (λ by bx p → (by :- bx) :* p := by :* p :- bx :* p) refl (β y) (β x) P)
        (trans (cong (_- β x * P) (trans (sym right) left))
          (solve 2 (λ n p → con (+ 1) :* n :+ p :- p := n) refl N (β x * P)))
        where open +-*-Solver

    open S.Exchange a xy using (intertwined)

    norm-swapped : inner (swapped T) (swapped T) ≡ inner T T
    norm-swapped = inner-act σ T T

    cross-inner : (β y - β x) * inner (swapped T) T ≡ inner T T
    cross-inner = cross

    private
      g : Tensor
      g = intertwined T β eigen

      -- ⟨u, g⟩ for u = σT, T.
      pair-σ : inner (swapped T) g ≡ (β y - β x) * N + -[1+ 0 ] * P
      pair-σ = trans (inner-comm (swapped T) g) (trans (lin Δ (-[1+ 0 ]) (swapped T) T (swapped T))
        (cong₂ (λ u v → Δ * u + -[1+ 0 ] * v) norm-swapped (inner-comm T (swapped T))))

      pair-T : inner T g ≡ Δ * P + -[1+ 0 ] * N
      pair-T = trans (inner-comm T g) (lin Δ (-[1+ 0 ]) (swapped T) T T)

    norm-intertwined : inner g g ≡ (Δ * Δ - + 1) * N
    norm-intertwined = trans (lin Δ (-[1+ 0 ]) (swapped T) T g)
      (trans (cong₂ (λ u v → Δ * u + -[1+ 0 ] * v) pair-σ pair-T)
        (trans (solve 3 (λ dl n p → dl :* (dl :* n :+ con (-[1+ 0 ]) :* p) :+ con (-[1+ 0 ]) :* (dl :* p :+ con (-[1+ 0 ]) :* n)
              := dl :* dl :* n :- con (+ 2) :* (dl :* p) :+ n) refl Δ N P)
          (trans (cong (λ q → Δ * Δ * N - + 2 * q + N) cross)
            (solve 2 (λ dl n → dl :* dl :* n :- con (+ 2) :* n :+ n := (dl :* dl :- con (+ 1)) :* n) refl Δ N))))
      where open +-*-Solver

{-# OPTIONS --safe --without-K #-}
-- Identify a matched output of the action with the filtered polynomial.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareActionMatched {c ℓ} (R : CommutativeRing c ℓ) where

private module K = CommutativeRing R
open import Data.Nat.Base using (ℕ; suc; _*_; _<_)
open import Data.List.Base using (List; length)
open import Data.Fin.Base using (Fin; combine; toℕ)
open import Data.Fin.Properties using (toℕ≤pred[n])
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Polynomial.ListRing R using (polyRing; Poly; const; _*ₚ_; _≈ₚ_; ≈-trans; *-congʳ)
private module P = CommutativeRing polyRing
open import Arithmetic.SquareWeights R using (Weight; inverse)
open import Arithmetic.SquareStar K.semiring using (centre; I-diag)
open import Arithmetic.SquareNodePowers R using (pw-^)
open import Arithmetic.SquareCentrePolynomial R using (module Centre; monomial)
open import Arithmetic.SquareCentreMap R using (restrict)
open import Arithmetic.SquarePolySum R using (psum-cong; psum-mul₂)
open import Arithmetic.SquareNodePolynomial R using (module Expanded)
open import Arithmetic.VandermondeInverse R using (pw)
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareTermProduct R as Product
import Arithmetic.SquarePolynomialMaps R as Maps

module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
          (r : Fin (length as)) (er : toℕ r ≡ 2 * n)
          (enough : 4 * n < length as) (w : Weight (ℕ × ℕ))
          (h v v′ k u u′ : Fin (suc n)) (o : Fin 1) where
  private
    module X = Collapse.At as sep n r er enough w
    module Y = X.Output h v h v′ k u k u′ o
    module V = Maps.At as sep n r er enough w
    module T = Product.At as sep n r er enough w h v v′ k u u′
    module E = Expanded as sep n r er enough w
      (toℕ h) (toℕ v) (toℕ v′) (toℕ k) (toℕ u) (toℕ u′)
      (toℕ≤pred[n] h) (toℕ≤pred[n] v) (toℕ≤pred[n] v′)
      (toℕ≤pred[n] k) (toℕ≤pred[n] u) (toℕ≤pred[n] u′)
    open T using (A; A′; B; B′; node; q; L)

    source : centre X.C h h k k K.≈ T.C
    source = K.trans (K.*-cong (I-diag h)
      (K.trans (K.*-cong (I-diag k) K.refl) (K.*-identityˡ _))) (K.*-identityˡ _)

    module Block (i j : Fin L) where
      module Z = Centre (restrict {q} w) (node i) (node j)
      front : Poly
      front = const T.C *ₚ A (combine h v) (combine h i)
        *ₚ A′ (combine h v′) (combine h i) *ₚ B (combine k u) (combine k j)
        *ₚ B′ (combine k u′) (combine k j)

      centreTerm : Fin q → Fin q → Poly
      centreTerm g g′ = monomial (Z.amplitude g g′) (Z.deg g g′)

      convert : ∀ g g′ → centreTerm g g′ ≈ₚ T.centreMonomial i j g g′
      convert g g′ = Product.monomial-≈ (Z.amplitude g g′)
        (inverse w (toℕ g , toℕ g′) K.* pw (node i) (toℕ g) K.* pw (node j) (toℕ g′))
        (Z.deg g g′) (K.*-cong (K.*-cong K.refl (K.sym (pw-^ (node i) (toℕ g))))
                                    (K.sym (pw-^ (node j) (toℕ g′))))

      agree : Y.block T.C i j ≈ₚ E.at-nodes i j
      agree = ≈-trans (*-congʳ front (P.reflexive (V.O-decoded o i j)))
        (≈-trans (psum-mul₂ front centreTerm)
          (psum-cong λ g → psum-cong λ g′ → ≈-trans (*-congʳ front (convert g g′))
            (T.summand≈term i j g g′)))

  matched : X.action Y.ix ≈ₚ E.expanded
  matched = ≈-trans (Y.collapse T.C source) (psum-cong λ i → psum-cong λ j → Block.agree i j)

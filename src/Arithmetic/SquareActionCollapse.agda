{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem 7.8, pp. 33–34. Evaluate all five matrix rows on S.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareActionCollapse {c ℓ} (R : CommutativeRing c ℓ) where

private module K = CommutativeRing R
open import Data.Nat.Base using (ℕ; suc; zero; _*_; _<_)
open import Data.List.Base using (List; length; [])
open import Data.Fin.Base using (Fin; combine; toℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Polynomial.ListRing R using (polyRing; Poly; const; _*ₚ_; _≈ₚ_; ≈-trans; ≈-refl; +-cong; *-congʳ; cons-cong)
open import Arithmetic.CoefficientSum R using (psum)
open import Arithmetic.SquareWeights R using (Weight; entry)
open import Arithmetic.SquareStar K.semiring using (centre)
private
  P = CommutativeRing.commutativeSemiring polyRing
  module M = CommutativeRing polyRing
open import Matrix.Base M.semiring using (sum; sum-cong-≋)
open import Matrix.Base K.semiring using (Matrix)
import Arithmetic.SquareActionCentre R as End
import Arithmetic.SquareActionPair P as Pair
import Arithmetic.SquareSupplyTensor K.commutativeSemiring as Supply
import Arithmetic.SquarePolynomialMaps R as Maps
import Tensor.Finite P as F

-- The action uses the semiring sum, the node expansion uses psum.
sum-poly : ∀ {m} (f : Fin m → Poly) → sum f ≈ₚ psum f
sum-poly {zero} f = ≈-refl
sum-poly {suc m} f = +-cong ≈-refl (sum-poly {m} (λ i → f (Data.Fin.Base.suc i)))

module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
          (r : Fin (length as)) (er : toℕ r ≡ 2 * n)
          (enough : 4 * n < length as) (w : Weight (ℕ × ℕ)) where
  q = suc n
  L = length as
  C : Matrix q q
  C h k = entry w (toℕ h , toℕ k)
  open Supply.At q L public using (S)
  open Maps.At as sep n r er enough w public using (maps)
  private
    module V = Maps.At as sep n r er enough w
    module Rows = Pair.Rows q L

  action = F.act maps (λ x → const (S C x))

  module Output (h v h′ v′ k u k′ u′ : Fin q) (o : Fin 1) where
    ix = combine h v , combine h′ v′ , combine k u , combine k′ u′ , o , tt
    private
      A = V.aᴹ (combine h v)
      A′ = V.a′ᴹ (combine h′ v′)
      B = V.bᴹ (combine k u)
      B′ = V.b′ᴹ (combine k′ u′)
      O = V.Oᴹ o
      module Z = End.At q L C O
      module Four = Rows.Four h h′ k k′ A A′ B B′
        (λ x i → V.a-miss h x v i) (λ x i → V.a′-miss h′ x v′ i)
        (λ x i → V.b-miss k x u i) (λ x i → V.b′-miss k′ x u′ i) Z.last
      a b d e : Fin L → Poly
      z : Fin L → Fin L → Poly
      a i = A (combine h i)
      b i = A′ (combine h′ i)
      d j = B (combine k j)
      e j = B′ (combine k′ j)
      z i j = O (combine i j)

    block : K.Carrier → Fin L → Fin L → Poly
    block s i j = const s *ₚ a i *ₚ b i *ₚ d j *ₚ e j *ₚ z i j

    private
      raw : Poly → Fin L → Fin L → Poly
      raw p i j = a i *ₚ (b i *ₚ (d j *ₚ (e j *ₚ (z i j *ₚ p))))

      reduce : ∀ p → const (centre C h h′ k k′) ≈ₚ p →
        action ix ≈ₚ sum (λ i → sum (raw p i))
      reduce p eq = Four.reduce (λ i j → z i j *ₚ p)
        (Z.right k k′) (λ i i′ j → Z.left h h′ (combine k j) (combine k′ j) i i′)
        (λ i j → ≈-trans (Z.diagonal h h′ k k′ i j) (*-congʳ (z i j) eq))

    collapse : ∀ s → centre C h h′ k k′ K.≈ s →
      action ix ≈ₚ psum (λ i → psum (block s i))
    collapse s eq = ≈-trans (reduce (const s) (cons-cong {p = []} {q = []} eq ≈-refl))
      (≈-trans (sum-cong-≋ {L} λ i → ≈-trans
        (sum-cong-≋ {L} λ j → Pair.order (a i) (b i) (d j) (e j) (z i j) (const s))
        (sum-poly (block s i))) (sum-poly (λ i → psum (block s i))))

    off : centre C h h′ k k′ K.≈ K.0# → action ix ≈ₚ []
    off eq = ≈-trans (reduce [] (End.lift-zero eq))
      (Pair.vanish (λ i → sum (raw [] i)) λ i → Pair.vanish (raw [] i) λ j →
        Pair.kill (a i) (Pair.kill (b i) (Pair.kill (d j)
          (Pair.kill (e j) (M.zeroʳ (z i j))))))

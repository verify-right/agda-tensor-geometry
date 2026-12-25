{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Lemma A.5 (Triangle bound).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Use binary price units. L j bounds the total price of three wires
-- of size j+1. The proof uses no logarithms or density theorem.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
module Arithmetic.TrianglePrice {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Arithmetic.LinearOverhead M _≤_ ref chain mono
open import Algebra.Properties.CommutativeMonoid.Mult M
  using (_×_; ×-homo-+; ×-assocˡ; ×-distrib-+)
open import Data.Nat.Base as N using (ℕ; zero; suc; _*_; _+_; _^_)
import Data.Nat.Properties as P
import Relation.Binary.PropositionalEquality as E
import Arithmetic.TriangleSizes as Size
import Arithmetic.TrianglePacking as Pack
import Arithmetic.Paraboloid as Digits

private
  id≤ : ∀ {x} → x ≤ x
  id≤ = ref refl

  twice : ∀ m k a → (k × (m × (a ∙ a))) ≈ ((k * m + k * m) × a)
  twice m k a = trans (×-assocˡ (a ∙ a) k m)
    (trans (×-distrib-+ a a (k * m)) (sym (×-homo-+ a (k * m) (k * m))))

module _ {r s} (R : CommutativeSemiring r s) where
  open import Tensor.Finite R using (Tensor)
  open import Tensor.Restriction R using (Restricts)
  open import Arithmetic.TriangleSelection R using (triangle; label; three)
  module Prices
    (arch : Archimedean) (δ : Carrier) (L : ℕ → Carrier)
    (group : Grouping L) (nonneg : ε ≤ L 0)
    (F : ∀ {m} → Tensor (three m) → Carrier)
    (restriction : ∀ {m n} {T : Tensor (three m)} {U : Tensor (three n)} → Restricts T U → F U ≤ F T)
    (shared : ∀ t → (t × δ) ≤ F (label (2 ^ t)))
    (wires : ∀ w → F (triangle (suc w)) ≤ L w) where

    private
      fit : ∀ w a b → 0 N.< w → w N.≤ suc a * suc b → F (triangle w) ≤ (L a ∙ L b)
      fit (suc w) a b _ le = chain (wires w) (group a b le)

    -- First hold the number of bits m fixed and vary the word length.
    digit-bound : ∀ m → (m × (δ ∙ δ)) ≤ (suc m × L 1)
    digit-bound m = Cost.eliminate L group arch B.D (m × (δ ∙ δ)) (suc m × L 1) step
      where
      n = bits m
      module B = Size n m (binary-size m)
      module D = Digits n

      step : ∀ k → (k × (m × (δ ∙ δ))) ≤ ((k × (suc m × L 1)) ∙ L (k * B.D))
      step zero = chain (ref (sym (identityʳ ε))) (mono id≤ nonneg)
      step (suc i) = chain (ref (twice m k δ))
        (chain lower (chain (restriction (Pack.Witness.packing n k R))
          (chain (fit W (bits t) (k * B.D) positive bound)
            (mono (chain (binary L group (m + i * suc m))
              (ref (sym (×-assocˡ (L 1) k (suc m))))) id≤))))
        where
        k = suc i
        t = k * suc m
        W = Pack.width n k
        lower : ((k * m + k * m) × δ) ≤ F (label (Pack.count n k))
        lower = E.subst (λ a → ((k * m + k * m) × δ) ≤ F (label a))
          (E.sym (B.labels k)) (shared (k * m + k * m))
        positive : 0 N.< W
        positive = P.≤-trans (P.m^n>0 D.q k)
          (P.≤-trans (D.fits k) (P.≤-trans (P.m≤m+n (D.capacity k) (D.capacity k))
            (P.m≤m+n (D.capacity k + D.capacity k) (D.capacity k))))
        bound : W N.≤ suc (bits t) * suc (k * B.D)
        bound = E.subst (λ a → W N.≤ a * suc (k * B.D)) (E.sym (binary-size t)) (B.wires i)

    -- Then remove the single extra bit per digit.
    triangle-bound : (δ ∙ δ) ≤ L 1
    triangle-bound = arch (δ ∙ δ) (L 1) (L 1)
      (λ i → chain (digit-bound (suc i)) (ref (comm (L 1) (suc i × L 1))))

    -- L 1 is the price bound for the three binary wires.
    perimeter : ∀ ab bc ca → L 1 ≤ (ab ∙ (bc ∙ ca)) → (δ ∙ δ) ≤ (ab ∙ (bc ∙ ca))
    perimeter ab bc ca = chain triangle-bound

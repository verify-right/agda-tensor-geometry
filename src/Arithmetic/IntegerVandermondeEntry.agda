{-# OPTIONS --safe --without-K #-}
-- A fraction for each entry of the rational inverse at integer nodes.
module Arithmetic.IntegerVandermondeEntry where

open import Data.Integer.Base using (ℤ; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Rational.Base as Q using (ℚ)
import Data.Rational.Properties as R
open import Data.List.Base using (List; []; _∷_; length; map; lookup)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as Nat using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.IntegerRational using (ι; isRingHomomorphism; +-homo; *-homo)
import Polynomial.ListRing Z.+-*-commutativeRing as P
import Polynomial.ListRing R.+-*-commutativeRing as S
open import Polynomial.Map Z.+-*-commutativeRing R.+-*-commutativeRing ι isRingHomomorphism using (map-coeff)
open import Polynomial.UnitNodeInterpolation Z.+-*-commutativeRing using (Bprod; roots; Lt-Bprod)
open import Polynomial.UnitNodeVanishing R.+-*-commutativeRing using (Sep; Lt)
open import Arithmetic.ScaledVandermondeColumn R.+-*-commutativeRing using (scaled-column)
open import Arithmetic.VandermondeInverse R.+-*-commutativeRing using (N)
import Algebra.Bundles
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring R.+-*-commutativeRing) using (I)

Grid : List ℤ → Set
Grid xs = Fin (length (map ι xs))

pivot : ∀ xs → Grid xs → ℤ
pivot (x ∷ xs) zero = x
pivot (x ∷ xs) (suc j) = pivot xs j

others : ∀ xs → Grid xs → List ℤ
others (x ∷ xs) zero = xs
others (x ∷ xs) (suc j) = x ∷ others xs j

private
  size : ∀ xs j → Nat.suc (length (others xs j)) ≡ length (map ι xs)
  size (x ∷ xs) zero = cong Nat.suc (sym (length-map ι xs))
    where open import Data.List.Properties using (length-map)
  size (x ∷ xs) (suc j) = cong Nat.suc (size xs j)

  eval-map : ∀ p x → S.eval (map ι p) (ι x) ≡ ι (P.eval p x)
  eval-map [] x = refl
  eval-map (a ∷ p) x = trans (cong (λ y → ι a Q.+ ι x Q.* y) (eval-map p x))
    (trans (cong (ι a Q.+_) (sym (*-homo x _))) (sym (+-homo a _)))

  Vanishes : P.Poly → List ℤ → Set
  Vanishes p = All (λ b → P.eval p b ≡ 0ℤ)

  vanish : ∀ p xs → Vanishes p xs → ∀ i → S.eval (map ι p) (lookup (map ι xs) i) ≡ Q.0ℚ
  vanish p (x ∷ xs) (e ∷ es) zero = trans (eval-map p x) (cong ι e)
  vanish p (x ∷ xs) (e ∷ es) (suc i) = vanish p xs es i

  fit : ∀ p xs j → Vanishes p (others xs j) → ∀ i →
    S.eval (map ι p) (lookup (map ι xs) i) ≡ ι (P.eval p (pivot xs j)) Q.* I i j
  fit p (x ∷ xs) zero es zero = trans (eval-map p x) (sym (R.*-identityʳ _))
  fit p (x ∷ xs) zero es (suc i) = trans (vanish p xs es i) (sym (R.*-zeroʳ (ι (P.eval p x))))
  fit p (x ∷ xs) (suc j) (e ∷ es) zero =
    trans (eval-map p x) (trans (cong ι e) (sym (R.*-zeroʳ (ι (P.eval p (pivot xs j))))))
  fit p (x ∷ xs) (suc j) (e ∷ es) (suc i) = fit p xs j es i

entry : ∀ xs (sep : Sep (map ι xs)) j k →
  let p = Bprod (others xs j) in
  ι (P.coeff p (toℕ k)) ≡ ι (P.eval p (pivot xs j)) Q.* N (map ι xs) sep k j
entry xs sep j k = trans (sym (map-coeff p (toℕ k)))
  (scaled-column (map ι xs) sep j (map ι p) (ι (P.eval p (pivot xs j))) lt (fit p xs j (roots bs)) k)
  where
  bs = others xs j
  p = Bprod bs
  lt : Lt (length (map ι xs)) (map ι p)
  lt = subst (λ n → Lt n (map ι p)) (size xs j)
    (λ i h → trans (map-coeff p i) (cong ι (Lt-Bprod bs i h)))

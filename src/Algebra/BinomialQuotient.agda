{-# OPTIONS --safe --without-K #-}
-- The ring R[X]/(Xᵇ − c) on coefficient vectors of length b = k + 1, for any commutative ring R and any c ∈ R.
--
-- A vector lists the coefficients of 1, X, …, X^k. Multiplication by X moves every coefficient up by one and
-- returns the last one, multiplied by c, to the front (`step 0#`); `product` is Horner's rule for this shift.
--   * `binomial-monic`: Xᵇ − c is monic of degree b;
--   * `toList-injective`: vectors that are congruent modulo Xᵇ − c are equal (uniqueness of the remainder);
--   * `step-congruent`: step a v ≡ a + X·v, with explicit cofactor the last coefficient of v;
--   * `product-congruent`: product u v ≡ u·v, for a left factor u of any length;
--   * `isomorphism`: the coefficient list of a vector is a ring isomorphism onto R[X]/(Xᵇ − c), with inverse `reduce`;
--   * `isCommutativeRing`: hence `product` satisfies the commutative ring laws.
-- R[X]/(f) is `Polynomial.ModIdeal.Mod`: polynomials with congruence modulo f as equality.
-- No division or cancellation in R is used. For c = 0, 1, −1 these are truncated, cyclic and negacyclic products.
-- Constructive counterpart, for f = Xᵇ − c, of the basis 1, X, …, X^(b−1) of R[X]/(f) for monic f: Mathlib
-- `AdjoinRoot.powerBasisAux'`,
-- https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/AdjoinRoot.lean#L593
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §1, Theorem 1.1 (division by a
-- polynomial with unit leading coefficient).
open import Algebra.Bundles using (CommutativeRing; RawRing)
open import Data.Nat.Base using (ℕ; zero; suc)
module Algebra.BinomialQuotient {r ℓ} (R : CommutativeRing r ℓ) (c : CommutativeRing.Carrier R) (k : ℕ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; 1#; refl; sym; trans)
import Data.Nat.Properties as NP
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism; IsRingMonomorphism; IsRingIsomorphism)
import Algebra.Morphism.RingMonomorphism as Monomorphism
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; init; last; initLast; map; replicate; zipWith; toList)
import Data.Vec.Properties as VP
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW using (Pointwise; []; _∷_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Polynomial.ListRing R
open import Polynomial.ListTaylor R using (pow)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Polynomial.MixedRadixBasis R using (Monic; Monic-one; Monic-Xpow; Monic-cong; Monic-deg)
open import Reduction.LengthBound R using (Lt-length)
open import Reduction.MonicPower R using (Monic-+Lt)
open import Reduction.MonicCancel R using (remainder-unique)
import Polynomial.IntegerSolver polyRing as S
open S using (_:=_; _:+_; _:*_; :-_)

b : ℕ
b = suc k

------------------------------------------------------------------------
-- Operations on vectors.

infix 4 _≋_
_≋_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Set _
_≋_ = Pointwise _≈_

infixl 6 _⊞_
_⊞_ : ∀ {n} → Vec Carrier n → Vec Carrier n → Vec Carrier n
_⊞_ = zipWith _+_

zeros : ∀ {n} → Vec Carrier n
zeros = replicate _ 0#

one : Vec Carrier b
one = 1# ∷ zeros

-- a + X·v.
step : Carrier → Vec Carrier b → Vec Carrier b
step a v = (a + c * last v) ∷ init v

product : ∀ {n} → Vec Carrier n → Vec Carrier b → Vec Carrier b
product [] v = zeros
product (a ∷ u) v = map (a *_) v ⊞ step 0# (product u v)

reduce : Poly → Vec Carrier b
reduce [] = zeros
reduce (a ∷ p) = step a (reduce p)

------------------------------------------------------------------------
-- The modulus and the quotient ring.

binomial : Poly
binomial = pow X b +ₚ (-ₚ const c)

binomial-monic : Monic b binomial
binomial-monic = Monic-+Lt (Monic-deg {p = pow X b} (NP.+-identityʳ b)
  (Monic-cong (*-identityʳ (pow X b)) (Monic-Xpow b Monic-one))) low
  where
  low : Lt b (-ₚ const c)
  low zero ()
  low (suc i) _ = refl

open import Polynomial.ModIdeal polyRing binomial using (Mod; _≈ᵖ_; cong-by; lift; refl′; sym′; trans′; +-cong′)

private module Q = CommutativeRing Mod

------------------------------------------------------------------------
-- Coefficient lists.

toList-cong : ∀ {n} {u v : Vec Carrier n} → u ≋ v → toList u ≈ₚ toList v
toList-cong [] = ≈-refl
toList-cong (e ∷ es) = cons-cong e (toList-cong es)

toList-zeros : ∀ n → toList (replicate n 0#) ≈ₚ []
toList-zeros zero = ≈-refl
toList-zeros (suc n) = ≈-trans (cons-cong refl (toList-zeros n)) (≈-sym (split []))

toList-⊞ : ∀ {n} (u v : Vec Carrier n) → toList (u ⊞ v) ≡ toList u +ₚ toList v
toList-⊞ [] [] = P.refl
toList-⊞ (x ∷ u) (y ∷ v) = P.cong (x + y ∷_) (toList-⊞ u v)

private
  ≡⇒≈ₚ : ∀ {p q} → p ≡ q → p ≈ₚ q
  ≡⇒≈ₚ P.refl = ≈-refl

  pointwise : ∀ {n} (u v : Vec Carrier n) → toList u ≈ₚ toList v → u ≋ v
  pointwise [] [] e = []
  pointwise (x ∷ u) (y ∷ v) e = ≈-head e ∷ pointwise u v (≈-tail e)

  bounded : ∀ {n} (v : Vec Carrier n) → Lt n (toList v)
  bounded v = P.subst (λ n → Lt n (toList v)) (VP.length-toList v) (Lt-length (toList v))

-- Both vectors are the remainder of the same polynomial.
toList-injective : ∀ {u v : Vec Carrier b} → toList u ≈ᵖ toList v → u ≋ v
toList-injective {u} {v} (cong-by w e) = pointwise u v
  (remainder-unique binomial-monic {toList u} {[]} {w} (bounded u) (bounded v) ≈-refl
    (≈-trans e (≈-trans (+-comm (toList v) (binomial *ₚ w)) (+-cong (*-comm binomial w) ≈-refl))))

------------------------------------------------------------------------
-- Horner steps and products.

private
  -- ys followed by z is ys + z·Xⁿ.
  snoc : ∀ {n} (ys : Vec Carrier n) z → toList (ys ∷ʳ z) ≈ₚ toList ys +ₚ const z *ₚ pow X n
  snoc [] z = ≈-sym (*-identityʳ (const z))
  snoc {suc n} (y ∷ ys) z = ≈-trans (cons-cong refl (snoc ys z))
    (≈-trans (cons-decompose y (toList ys +ₚ const z *ₚ pow X n))
    (≈-trans (S.solve 5 (λ y x v z m → y :+ x :* (v :+ z :* m) := (y :+ x :* v) :+ z :* (x :* m)) ≈-refl
        (const y) X (toList ys) (const z) (pow X n))
      (+-cong (≈-sym (cons-decompose y (toList ys))) ≈-refl)))

  const-product : ∀ x y → const (x * y) ≈ₚ const x *ₚ const y
  const-product x y = ≈-sym (≈-trans (*-comm (const x) (const y)) (*-const (const y) x))

  -- a + X·(ys + z·X^k) = ((a + c·z) + X·ys) + (Xᵇ − c)·z.
  rotate : ∀ a (ys : Vec Carrier k) z →
    (a ∷ toList (ys ∷ʳ z)) ≈ₚ ((a + c * z) ∷ toList ys) +ₚ binomial *ₚ const z
  rotate a ys z = ≈-trans (cons-cong refl (snoc ys z))
    (≈-trans (cons-decompose a (toList ys +ₚ const z *ₚ pow X k))
    (≈-trans (S.solve 6 (λ a x v z m c → a :+ x :* (v :+ z :* m) :=
        ((a :+ c :* z) :+ x :* v) :+ (x :* m :+ (:- c)) :* z) ≈-refl
        (const a) X (toList ys) (const z) (pow X k) (const c))
      (+-cong front (≈-refl {binomial *ₚ const z}))))
    where
    front : (const a +ₚ const c *ₚ const z) +ₚ X *ₚ toList ys ≈ₚ ((a + c * z) ∷ toList ys)
    front = ≈-trans (+-cong (+-cong (≈-refl {const a}) (≈-sym (const-product c z))) (≈-refl {X *ₚ toList ys}))
      (≈-sym (cons-decompose (a + c * z) (toList ys)))

step-congruent : ∀ a v → toList (step a v) ≈ᵖ (a ∷ toList v)
step-congruent a v = sym′ (cong-by (const (last v))
  (P.subst (λ w → (a ∷ toList w) ≈ₚ toList (step a v) +ₚ binomial *ₚ const (last v)) (P.sym rejoin)
    (rotate a (init v) (last v))))
  where
  rejoin : v ≡ init v ∷ʳ last v
  rejoin with initLast v
  ... | _ , _ , e = e

private
  cons-congruent : ∀ a {p q} → p ≈ᵖ q → (a ∷ p) ≈ᵖ (a ∷ q)
  cons-congruent a {p} {q} e = trans′ (lift (cons-decompose a p))
    (trans′ (+-cong′ (refl′ {const a}) (Q.*-cong (refl′ {X}) e)) (lift (≈-sym (cons-decompose a q))))

product-congruent : ∀ {n} (u : Vec Carrier n) v → toList (product u v) ≈ᵖ toList u *ₚ toList v
product-congruent [] v = lift (toList-zeros b)
product-congruent (a ∷ u) v = trans′ (lift (≡⇒≈ₚ (P.trans (toList-⊞ (map (a *_) v) (step 0# (product u v)))
    (P.cong (_+ₚ toList (step 0# (product u v))) (VP.toList-map (a *_) v)))))
  (+-cong′ (refl′ {a · toList v}) (trans′ (step-congruent 0# (product u v)) (cons-congruent 0# (product-congruent u v))))

reduce-congruent : ∀ p → toList (reduce p) ≈ᵖ p
reduce-congruent [] = lift (toList-zeros b)
reduce-congruent (a ∷ p) = trans′ (step-congruent a (reduce p)) (cons-congruent a (reduce-congruent p))

------------------------------------------------------------------------
-- The isomorphism and the ring laws.

rawRing : RawRing _ _
rawRing = record { Carrier = Vec Carrier b ; _≈_ = _≋_ ; _+_ = _⊞_ ; _*_ = product ; -_ = map -_ ; 0# = zeros ; 1# = one }

isomorphism : IsRingIsomorphism rawRing (CommutativeRing.rawRing Mod) toList
isomorphism = record
  { isRingMonomorphism = record
    { isRingHomomorphism = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record
              { isRelHomomorphism = record { cong = λ e → lift (toList-cong e) }
              ; homo = λ u v → lift (≡⇒≈ₚ (toList-⊞ u v)) }
            ; ε-homo = lift (toList-zeros b) }
          ; *-homo = product-congruent }
        ; 1#-homo = lift (cons-cong refl (toList-zeros k)) }
      ; -‿homo = λ v → lift (≡⇒≈ₚ (VP.toList-map -_ v)) }
    ; injective = toList-injective }
  ; surjective = λ p → reduce p , λ e → trans′ (lift (toList-cong e)) (reduce-congruent p) }

isCommutativeRing : IsCommutativeRing _≋_ _⊞_ product (map -_) zeros one
isCommutativeRing = Monomorphism.isCommutativeRing (IsRingIsomorphism.isRingMonomorphism isomorphism) Q.isCommutativeRing

commutativeRing : CommutativeRing _ _
commutativeRing = record { isCommutativeRing = isCommutativeRing }

-- `reduce` is the inverse of `toList`, and it identifies exactly the congruent polynomials.
reduce-toList : ∀ v → reduce (toList v) ≋ v
reduce-toList v = toList-injective (reduce-congruent (toList v))

reduce-cong : ∀ {p q} → p ≈ᵖ q → reduce p ≋ reduce q
reduce-cong {p} {q} e = toList-injective (trans′ (reduce-congruent p) (trans′ e (sym′ (reduce-congruent q))))

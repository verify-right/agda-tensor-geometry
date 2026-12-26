{-# OPTIONS --safe --without-K #-}
-- Dyadic rationals of bounded height: the entry carrier for the restriction maps of Definition 5.1.
--
-- Definition. A rational q has height ≤ h (`Ht h q`) when q = m / 2^h for an integer m with
-- |m| ≤ 2^(2h). Equivalently, the denominator of q in lowest terms is a power of two at most 2^h and
-- |q| ≤ 2^h: this is the height of "Arithmetic tensor geometry", §5 (before Definition 5.1). A
-- denominator can always be padded to exactly 2^h, and then |q| ≤ 2^h reads |m| ≤ 2^(2h).
-- The equivalence with the lowest-terms formulation is not formalised; `Ht` is the definition used.
-- Carrier: ℚ of the standard library, with the integer embedding ι of `Arithmetic.IntegerRational`.
-- The absolute value on ℚ is the standard `Data.Rational.Base.∣_∣`; no lemma relating it to `Ht` is proved.
--
-- Laws (the denominator exponent k and a numerator bound b are tracked by `Dy k b q`):
--     monotone                Ht h q → h ≤ h′ → Ht h′ q                       (`Ht-mono`)
--     product                 Ht h q → Ht h′ q′ → Ht (h + h′) (q · q′)         (`Ht-*`)
--     sum                     Ht h q → Ht h q′ → Ht (suc h) (q + q′)            (`Ht-+`)
--     sum of n ≤ 2^s terms    (∀ i, Ht h (f i)) → Ht (h + s) (Σ f)              (`Ht-sum`)
-- Heights add under product, and a sum of n terms costs ⌈log₂ n⌉: the "number of entries combined"
-- in the proof of Lemma 5.2.
module Arithmetic.HeightBoundedRestrictionEntry where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _+_; _*_; _^_; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Relation.Binary.PropositionalEquality as ≡
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.IntegerRational using (ι; *-homo; +-homo)

private
  CR : CommutativeRing _ _
  CR = QP.+-*-commutativeRing

CS = CommutativeRing.commutativeSemiring CR
open import Tensor.Finite CS using (sum)
module Q = CommutativeRing CR
open import Algebra.Properties.CommutativeSemigroup (CommutativeMonoid.commutativeSemigroup Q.*-commutativeMonoid) using (medial)

-- 2^k as an integer, and as a rational.
abstract
  P : ℕ → ℚ
  P k = ι (+ (2 ^ k))

-- q = m / 2^k with |m| ≤ b.
Dy : ℕ → ℕ → ℚ → Set
Dy k b q = Σ ℤ λ m → ∣ m ∣ ≤ b × ι m ≡ P k ℚ.* q

-- Height ≤ h: denominator exactly 2^h, numerator at most 2^(2h).
Ht : ℕ → ℚ → Set
Ht h = Dy h (2 ^ (h + h))

------------------------------------------------------------------------
-- Laws of Dy

abstract
  P-+ : ∀ a b → P (a + b) ≡ P a ℚ.* P b
  P-+ a b = trans (cong (λ x → ι (+ x)) (NP.^-distribˡ-+-* 2 a b))
    (trans (cong ι (ZP.pos-* (2 ^ a) (2 ^ b))) (*-homo (+ (2 ^ a)) (+ (2 ^ b))))

  -- ι (+ 2^j) = P j, used to rewrite the lifted numerator.
  ι-P : ∀ j → ι (+ (2 ^ j)) ≡ P j
  ι-P j = refl

Dy-mono : ∀ {k b b′ q} → b ≤ b′ → Dy k b q → Dy k b′ q
Dy-mono le (m , h , e) = m , NP.≤-trans h le , e

Dy-0 : ∀ k → Dy k 0 0ℚ
Dy-0 k = + 0 , z≤n , sym (Q.zeroʳ (P k))

Dy-* : ∀ {k k′ b b′ q q′} → Dy k b q → Dy k′ b′ q′ → Dy (k + k′) (b * b′) (q ℚ.* q′)
Dy-* {k} {k′} {q = q} {q′} (m , h , e) (m′ , h′ , e′) = m ℤ.* m′ ,
  NP.≤-trans (NP.≤-reflexive (ZP.∣i*j∣≡∣i∣*∣j∣ m m′)) (NP.*-mono-≤ h h′) ,
  trans (*-homo m m′) (trans (cong₂ ℚ._*_ e e′)
    (trans (medial (P k) q (P k′) q′) (cong (ℚ._* (q ℚ.* q′)) (sym (P-+ k k′)))))

Dy-+ : ∀ {k b b′ q q′} → Dy k b q → Dy k b′ q′ → Dy k (b + b′) (q ℚ.+ q′)
Dy-+ {k} {q = q} {q′} (m , h , e) (m′ , h′ , e′) = m ℤ.+ m′ ,
  NP.≤-trans (ZP.∣i+j∣≤∣i∣+∣j∣ m m′) (NP.+-mono-≤ h h′) ,
  trans (+-homo m m′) (trans (cong₂ ℚ._+_ e e′) (sym (Q.distribˡ (P k) q q′)))

-- Refining the denominator by 2^j multiplies the numerator bound by 2^j.
Dy-lift : ∀ {k b q} j → Dy k b q → Dy (k + j) (b * 2 ^ j) q
Dy-lift {k} {b} {q} j (m , h , e) = m ℤ.* + (2 ^ j) ,
  NP.≤-trans (NP.≤-reflexive (trans (ZP.∣i*j∣≡∣i∣*∣j∣ m (+ (2 ^ j))) refl)) (NP.*-monoˡ-≤ (2 ^ j) h) ,
  trans (*-homo m (+ (2 ^ j)))
    (trans (cong₂ ℚ._*_ e (ι-P j))
      (trans (Q.*-assoc (P k) q (P j))
        (trans (cong (P k ℚ.*_) (Q.*-comm q (P j)))
          (trans (sym (Q.*-assoc (P k) (P j) q)) (cong (ℚ._* q) (sym (P-+ k j)))))))

Dy-sum : ∀ {k b} n {f : Fin n → ℚ} → (∀ i → Dy k b (f i)) → Dy k (n * b) (sum f)
Dy-sum {k} zero d = Dy-0 k
Dy-sum {k} {b} (suc n) {f} d =
  Dy-+ {k} {b} {n * b} {f Fin.zero} {sum (λ i → f (Fin.suc i))} (d Fin.zero) (Dy-sum {k} {b} n {λ i → f (Fin.suc i)} (λ i → d (Fin.suc i)))

------------------------------------------------------------------------
-- Laws of Ht

private
  arith : ∀ h o → (h + h) + o ≤ (h + o) + (h + o)
  arith h o = NP.≤-trans (NP.m≤m+n ((h + h) + o) o)
    (NP.≤-reflexive (solve 2 (λ h o → ((h :+ h) :+ o) :+ o := (h :+ o) :+ (h :+ o)) refl h o))

  2^-arith : ∀ h o → 2 ^ (h + h) * 2 ^ o ≤ 2 ^ ((h + o) + (h + o))
  2^-arith h o = NP.≤-trans (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 (h + h) o)))
    (NP.^-monoʳ-≤ 2 (arith h o))

Ht-+ʳ : ∀ {h q} o → Ht h q → Ht (h + o) q
Ht-+ʳ {h} {q} o d = Dy-mono (2^-arith h o) (Dy-lift {h} {2 ^ (h + h)} {q} o d)

Ht-mono : ∀ {h h′ q} → h ≤ h′ → Ht h q → Ht h′ q
Ht-mono {h} le d with NP.m≤n⇒∃[o]m+o≡n le
... | o , refl = Ht-+ʳ o d

Ht-* : ∀ {h h′ q q′} → Ht h q → Ht h′ q′ → Ht (h + h′) (q ℚ.* q′)
Ht-* {h} {h′} d d′ = Dy-mono (NP.≤-reflexive (trans (sym (NP.^-distribˡ-+-* 2 (h + h) (h′ + h′)))
  (cong (2 ^_) (solve 2 (λ h h′ → (h :+ h) :+ (h′ :+ h′) := (h :+ h′) :+ (h :+ h′)) refl h h′)))) (Dy-* d d′)

private
  pow-aux : ∀ h → (2 ^ (h + h) + 2 ^ (h + h)) * 2 ^ 1 ≡ 2 ^ (suc h + suc h)
  pow-aux h = trans (solve 1 (λ a → (a :+ a) :* con 2 := a :* con 4) refl (2 ^ (h + h)))
    (trans (cong (2 ^ (h + h) *_) (refl {x = 4}))
      (trans (sym (NP.^-distribˡ-+-* 2 (h + h) 2))
        (cong (2 ^_) (solve 1 (λ h → (h :+ h) :+ con 2 := (con 1 :+ h) :+ (con 1 :+ h)) refl h))))

Ht-+ : ∀ {h q q′} → Ht h q → Ht h q′ → Ht (suc h) (q ℚ.+ q′)
Ht-+ {h} {q} {q′} d d′ = subst (λ k → Dy k (2 ^ (suc h + suc h)) (q ℚ.+ q′)) (NP.+-comm h 1)
  (Dy-mono (NP.≤-reflexive (pow-aux h)) (Dy-lift {h} {2 ^ (h + h) + 2 ^ (h + h)} {q ℚ.+ q′} 1 (Dy-+ d d′)))

-- A sum of n ≤ 2^s terms of height ≤ h has height ≤ h + s.
Ht-sum : ∀ {h s} n {f : Fin n → ℚ} → n ≤ 2 ^ s → (∀ i → Ht h (f i)) → Ht (h + s) (sum f)
Ht-sum {h} {s} n {f} le d = Dy-mono bound (Dy-lift {h} {n * 2 ^ (h + h)} {sum f} s (Dy-sum {h} {2 ^ (h + h)} n {f} d))
  where
  eq : 2 ^ ((h + s) + (h + s)) ≡ (2 ^ (h + h) * 2 ^ s) * 2 ^ s
  eq = trans (cong (2 ^_) (solve 2 (λ h s → (h :+ s) :+ (h :+ s) := ((h :+ h) :+ s) :+ s) refl h s))
    (trans (NP.^-distribˡ-+-* 2 ((h + h) + s) s) (cong (_* 2 ^ s) (NP.^-distribˡ-+-* 2 (h + h) s)))

  bound : n * 2 ^ (h + h) * 2 ^ s ≤ 2 ^ ((h + s) + (h + s))
  bound = NP.≤-trans (NP.*-monoˡ-≤ (2 ^ s) (NP.*-monoˡ-≤ (2 ^ (h + h)) le))
    (NP.≤-trans (NP.≤-reflexive (cong (_* 2 ^ s) (NP.*-comm (2 ^ s) (2 ^ (h + h))))) (NP.≤-reflexive (sym eq)))

Ht-0 : ∀ h → Ht h 0ℚ
Ht-0 h = Dy-mono z≤n (Dy-0 h)

Ht-1 : Ht 0 1ℚ
Ht-1 = + 1 , NP.≤-refl , trans (sym (Q.*-identityʳ (ι (+ 1)))) (cong (ℚ._* 1ℚ) (ι-P 0))

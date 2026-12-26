{-# OPTIONS --safe --without-K #-}
-- Rounding a rational of bounded size to a dyadic rational of bounded height.
--
-- Let |q| ≤ 2^b and t ∈ ℕ.  Put x = 2^t q and k = ⌊x⌋, the Euclidean quotient of the numerator of x by its
-- denominator (`_/ℕ_` of the standard library).  Then r = k / 2^t satisfies
--     0 ≤ q − r ≤ 2^(−t) ,   |k| ≤ 2^(b+t) ,
-- so r has height ≤ b+t (Definition of height, "Arithmetic tensor geometry", §5) and the error q − r is `Small t`.
-- This is the "round down, divide by 2^t" step used to approximate the ratio X[i]/Y[p] of two entries by a
-- dyadic rational in the proof of Lemma 5.2 of the same paper.  The statement is proved here from the
-- standard library's division with remainder; no excluded middle on ℚ is used.
module Arithmetic.DyadicRound where

open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (_/ℕ_; [n/ℕd]*d≤n; n<s[n/ℕd]*d)
open import Data.Product.Base using (_,_; _×_; ∃; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ↥_; ↧_; ↧ₙ_)
import Data.Rational.Properties as QP
open import Data.Rational.Unnormalised.Base using (mkℚᵘ; *≡*; *≤*; _≃_)
import Data.Rational.Unnormalised.Properties as UP
import Data.Rational.Unnormalised.Base as ℚᵘ
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Arithmetic.IntegerRational using (ι; *-homo; +-homo; -‿homo; reflect-≤)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.DyadicRestriction using (Small)
open import Algebra.Properties.Group Q.+-group using (⁻¹-involutive)
open import Arithmetic.DyadicRestrictionSmallCopies using (P-pos; cancelPos; 0≤P; ι-pos; mulMono)

------------------------------------------------------------------------
-- Embedding ℤ → ℚ and its order

private
  unfold : ∀ z → ℚ.toℚᵘ (ι z) ≃ mkℚᵘ z 0
  unfold z = QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)

ι-mono : ∀ {x y} → x ℤ.≤ y → ι x ℚ.≤ ι y
ι-mono {x} {y} le = QP.toℚᵘ-cancel-≤ (UP.≤-respˡ-≃ (UP.≃-sym (unfold x))
  (UP.≤-respʳ-≃ (UP.≃-sym (unfold y))
    (*≤* (subst₂ ℤ._≤_ (sym (ZP.*-identityʳ x)) (sym (ZP.*-identityʳ y)) le))))

-- A rational is its numerator over its denominator: ι (↥x) = x · ι (↧x).
ι-↥ : ∀ x → ι (↥ x) ≡ x ℚ.* ι (↧ x)
ι-↥ x@record{} = QP.toℚᵘ-injective (UP.≃-trans (unfold (↥ x)) (UP.≃-trans mid
  (UP.≃-trans (UP.≃-sym (UP.*-cong (UP.≃-refl {ℚ.toℚᵘ x}) (unfold (↧ x)))) (UP.≃-sym (QP.toℚᵘ-homo-* x (ι (↧ x)))))))
  where
  mid : mkℚᵘ (↥ x) 0 ≃ ℚ.toℚᵘ x ℚᵘ.* mkℚᵘ (↧ x) 0
  mid = *≡* (trans (cong (↥ x ℤ.*_) (cong (λ n → + suc n) (NP.*-identityʳ (ℚ.denominator-1 x)))) (sym (ZP.*-identityʳ (↥ x ℤ.* ↧ x))))

------------------------------------------------------------------------
-- The floor ⌊x⌋ = ↥x /ℕ ↧x is the greatest integer below x

floor-spec : ∀ x → ∃ λ k → ι k ℚ.≤ x × x ℚ.≤ 1ℚ ℚ.+ ι k × (∀ n → ι n ℚ.≤ x → n ℤ.≤ k)
floor-spec x = k , f1 , f2 , f3
  where
  u : ℤ
  u = ↥ x
  d : ℤ
  d = ↧ x
  k : ℤ
  k = u /ℕ ↧ₙ x
  ιd>0 : 0ℚ ℚ.< ι d
  ιd>0 = ι-pos {↧ₙ x} (NP.0<1+n)
  ιd⁺ : ℚ.Positive (ι d)
  ιd⁺ = ℚ.positive ιd>0
  0≤ιd : 0ℚ ℚ.≤ ι d
  0≤ιd = QP.<⇒≤ ιd>0
  lo : k ℤ.* d ℤ.≤ u
  lo = [n/ℕd]*d≤n u (↧ₙ x)
  hi : u ℤ.< ℤ.suc k ℤ.* d
  hi = n<s[n/ℕd]*d u (↧ₙ x)
  -- scaling by the denominator
  scale : ∀ {a} → ι (a ℤ.* d) ≡ ι a ℚ.* ι d
  scale {a} = *-homo a d
  f1 : ι k ℚ.≤ x
  f1 = QP.*-cancelʳ-≤-pos {ι k} {x} (ι d) {{ιd⁺}} (subst₂ ℚ._≤_ (scale {k}) (ι-↥ x) (ι-mono {k ℤ.* d} {u} lo))
  f2 : x ℚ.≤ 1ℚ ℚ.+ ι k
  f2 = QP.*-cancelʳ-≤-pos {x} {1ℚ ℚ.+ ι k} (ι d) {{ιd⁺}}
    (subst₂ ℚ._≤_ (ι-↥ x) (trans (scale {ℤ.suc k}) (cong (ℚ._* ι d) (+-homo (+ 1) k)))
      (ι-mono {u} {ℤ.suc k ℤ.* d} (ZP.<⇒≤ hi)))
  f3 : ∀ n → ι n ℚ.≤ x → n ℤ.≤ k
  f3 n h with n ZP.≤? k
  ... | yes le = le
  ... | no ¬le = contradiction-step (ZP.≰⇒> ¬le)
    where
    n*d≤u : n ℤ.* d ℤ.≤ u
    n*d≤u = reflect-≤ {n ℤ.* d} {u} (subst₂ ℚ._≤_ (sym (scale {n})) (sym (ι-↥ x)) (QP.*-monoʳ-≤-nonNeg (ι d) {{ℚ.nonNegative 0≤ιd}} h))
    sk*d≤n*d : ℤ.suc k ℤ.≤ n → ℤ.suc k ℤ.* d ℤ.≤ n ℤ.* d
    sk*d≤n*d le = ZP.*-monoʳ-≤-nonNeg d {{ℤ.nonNegative (ℤ.+≤+ ℕ.z≤n)}} le
    contradiction-step : k ℤ.< n → n ℤ.≤ k
    contradiction-step lt = ⊥-elim (ZP.<-irrefl refl (ZP.<-≤-trans hi
      (ZP.≤-trans (sk*d≤n*d (ZP.i<j⇒suc[i]≤j lt)) n*d≤u)))

------------------------------------------------------------------------
-- Bounds

neg-inv : ∀ p → ℚ.- (ℚ.- p) ≡ p
neg-inv = ⁻¹-involutive

abs-bounds : ∀ {p c} → ℚ.∣ p ∣ ℚ.≤ c → (ℚ.- c ℚ.≤ p) × (p ℚ.≤ c)
abs-bounds {p} {c} h with QP.∣p∣≡p∨∣p∣≡-p p
... | inj₁ e = QP.≤-trans (QP.neg-antimono-≤ 0≤c) (QP.≤-trans (QP.≤-reflexive refl) 0≤p) , subst (ℚ._≤ c) e h
  where
  0≤p : 0ℚ ℚ.≤ p
  0≤p = QP.∣p∣≡p⇒0≤p e
  0≤c : 0ℚ ℚ.≤ c
  0≤c = QP.≤-trans 0≤p (subst (ℚ._≤ c) e h)
... | inj₂ e = subst (ℚ.- c ℚ.≤_) (neg-inv p) (QP.neg-antimono-≤ (subst (ℚ._≤ c) e h))
             , QP.≤-trans (QP.≤-trans (subst (ℚ._≤ 0ℚ) (neg-inv p) (QP.neg-antimono-≤ 0≤-p)) (QP.≤-reflexive refl)) 0≤c
  where
  0≤-p : 0ℚ ℚ.≤ ℚ.- p
  0≤-p = subst (0ℚ ℚ.≤_) e (QP.0≤∣p∣ p)
  0≤c : 0ℚ ℚ.≤ c
  0≤c = QP.≤-trans (QP.0≤∣p∣ p) h

abs-ℤ : ∀ {n k} → ℤ.- (+ n) ℤ.≤ k → k ℤ.≤ + n → ℤ.∣ k ∣ ≤ n
abs-ℤ {n} {+ m} _ (ℤ.+≤+ m≤n) = m≤n
abs-ℤ {suc n} { -[1+ m ]} (ℤ.-≤- m≤n) _ = ℕ.s≤s m≤n
abs-ℤ {ℕ.zero} { -[1+ m ]} () _

------------------------------------------------------------------------
-- Rounding

round : ∀ b t q → ℚ.∣ q ∣ ℚ.≤ P b → ∃ λ r → Ht (suc (b +ₙ t)) r × Small t (q ℚ.- r)
round b t q hq = r , Ht-mono (NP.n≤1+n _) ht , sm
  where
  x : ℚ
  x = P t ℚ.* q
  N : ℤ
  N = + (2 ^ (b +ₙ t))
  ιN : ι N ≡ P t ℚ.* P b
  ιN = trans (ι-P (b +ₙ t)) (trans (P-+ b t) (QP.*-comm (P b) (P t)))
  abs-Pt : ℚ.∣ P t ∣ ≡ P t
  abs-Pt = QP.0≤p⇒∣p∣≡p (0≤P t)
  hx : ℚ.∣ x ∣ ℚ.≤ ι N
  hx = subst₂ ℚ._≤_ (trans (cong (ℚ._* ℚ.∣ q ∣) (sym abs-Pt)) (sym (QP.∣p*q∣≡∣p∣*∣q∣ (P t) q)))
         (sym ιN) (mulMono (0≤P t) hq)
  bx : (ℚ.- ι N ℚ.≤ x) × (x ℚ.≤ ι N)
  bx = abs-bounds hx
  k : ℤ
  k = proj₁ (floor-spec x)
  f1 : ι k ℚ.≤ x
  f1 = proj₁ (proj₂ (floor-spec x))
  f2 : x ℚ.≤ 1ℚ ℚ.+ ι k
  f2 = proj₁ (proj₂ (proj₂ (floor-spec x)))
  f3 : ∀ n → ι n ℚ.≤ x → n ℤ.≤ k
  f3 = proj₂ (proj₂ (proj₂ (floor-spec x)))
  k≤N : k ℤ.≤ N
  k≤N = reflect-≤ (QP.≤-trans f1 (proj₂ bx))
  -N≤k : ℤ.- N ℤ.≤ k
  -N≤k = f3 (ℤ.- N) (QP.≤-trans (QP.≤-reflexive (-‿homo N)) (proj₁ bx))
  ∣k∣≤ : ℤ.∣ k ∣ ≤ 2 ^ (b +ₙ t)
  ∣k∣≤ = abs-ℤ -N≤k k≤N

  Pt≢0 : ℚ.NonZero (P t)
  Pt≢0 = ℚ.>-nonZero (P-pos t)
  inv : ℚ
  inv = ℚ.1/_ (P t) {{Pt≢0}}
  inv-P : inv ℚ.* P t ≡ 1ℚ
  inv-P = QP.*-inverseˡ (P t) {{Pt≢0}}
  r : ℚ
  r = inv ℚ.* ι k
  Pr : P t ℚ.* r ≡ ι k
  Pr = trans (sym (QP.*-assoc (P t) inv (ι k)))
         (trans (cong (ℚ._* ι k) (trans (QP.*-comm (P t) inv) inv-P)) (QP.*-identityˡ (ι k)))

  m : ℤ
  m = + (2 ^ b) ℤ.* k
  ht : Ht (b +ₙ t) r
  ht = m , bound , eq
    where
    bound : ℤ.∣ m ∣ ≤ 2 ^ ((b +ₙ t) +ₙ (b +ₙ t))
    bound = NP.≤-trans (NP.≤-reflexive (ZP.∣i*j∣≡∣i∣*∣j∣ (+ (2 ^ b)) k))
      (NP.≤-trans (NP.*-monoʳ-≤ (2 ^ b) ∣k∣≤)
      (NP.≤-trans (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 b (b +ₙ t))))
        (NP.^-monoʳ-≤ 2 (NP.+-monoˡ-≤ (b +ₙ t) (NP.m≤m+n b t)))))
    eq : ι m ≡ P (b +ₙ t) ℚ.* r
    eq = trans (*-homo (+ (2 ^ b)) k)
      (trans (cong (ℚ._* ι k) (ι-P b))
        (sym (trans (cong (ℚ._* r) (P-+ b t))
          (trans (QP.*-assoc (P b) (P t) r) (cong (P b ℚ.*_) Pr)))))

  -- P t · (q − r) = x − ι k ∈ [0,1]
  hw : P t ℚ.* (q ℚ.- r) ≡ x ℚ.+ ℚ.- ι k
  hw = trans (QP.*-distribˡ-+ (P t) q (ℚ.- r))
        (cong (x ℚ.+_) (trans (sym (QP.neg-distribʳ-* (P t) r)) (cong ℚ.-_ Pr)))
  0≤w : 0ℚ ℚ.≤ x ℚ.+ ℚ.- ι k
  0≤w = subst (ℚ._≤ x ℚ.+ ℚ.- ι k) (QP.+-inverseʳ (ι k)) (QP.+-monoˡ-≤ (ℚ.- ι k) f1)
  w≤1 : x ℚ.+ ℚ.- ι k ℚ.≤ 1ℚ
  w≤1 = subst (x ℚ.+ ℚ.- ι k ℚ.≤_) (trans (QP.+-assoc 1ℚ (ι k) (ℚ.- ι k)) (trans (cong (1ℚ ℚ.+_) (QP.+-inverseʳ (ι k))) (QP.+-identityʳ 1ℚ)))
    (QP.+-monoˡ-≤ (ℚ.- ι k) f2)
  sm : Small t (q ℚ.- r)
  sm = subst (ℚ._≤ 1ℚ) (sym (trans (cong (ℚ._* ℚ.∣ q ℚ.- r ∣) (sym abs-Pt))
         (trans (sym (QP.∣p*q∣≡∣p∣*∣q∣ (P t) (q ℚ.- r)))
           (trans (cong ℚ.∣_∣ hw) (QP.0≤p⇒∣p∣≡p 0≤w))))) w≤1

{-# OPTIONS --safe --without-K #-}
-- Sector weights of the finite Crofton price, with values over an ordered
-- domain K containing lengths (K = Rad, Arithmetic.RadicalUnion).
--
-- For d ∈ ℚ² (a gap p_{j+1} − p_j) and unit boundary rays a = A/‖A‖,
-- b = B/‖B‖ of a counterclockwise sector,
--
--   ∫_{sector} ⟨d,u⟩ dθ = ⟨d, J(a − b)⟩ = cross(a,d) − cross(b,d),
--
-- (J = counterclockwise quarter turn; cross(a,d) = ⟨d,Ja⟩). K has no inverses,
-- so the weight is the fraction  num/den  with
--
--   num = ι cross(A,d) · ℓB − ι cross(B,d) · ℓA ,   den = ℓA · ℓB ,
--
-- where ℓA, ℓB are the lengths of A, B in K. The factor 1/4 of the Crofton
-- normalisation (a two-site wire of length ‖p−q‖ with rank r has price
-- ‖p−q‖·log₂ r) is applied to the whole sum, not to single weights.
--
-- Theorem `weight-nonneg`. If ⟨A,d⟩ ≥ 0, ⟨B,d⟩ ≥ 0 and cross(A,B) > 0 then
-- num ≥ 0. Proof: with P = ℓAℓB + ι⟨A,B⟩,
--
--   num · P = ι cross(A,B) · (ι⟨A,d⟩ ℓB + ι⟨B,d⟩ ℓA)                (`weight-identity`)
--
-- follows from ℓA² = ι‖A‖², ℓB² = ι‖B‖² and two identities in ℚ
-- (`rat-I1`, `rat-I2`); the right side is ≥ 0. Lagrange's identity gives
-- (ℓAℓB)² = (ι⟨A,B⟩)² + (ι cross(A,B))², so P ≥ 0 (square-root monotonicity) and
-- P ≠ 0 since cross(A,B) ≠ 0. Hence num ≥ 0.
--
-- This is the geometric statement that the integral of a nonnegative
-- projection over a sector is nonnegative; it is checked here without
-- trigonometry or inverses.
module Arithmetic.CroftonWeight where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²; dot; lagrange)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _-_ to _-ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

crossℚ : Point → Point → ℚ
crossℚ (x₁ , x₂) (y₁ , y₂) = x₁ *ℚ y₂ -ℚ x₂ *ℚ y₁

------------------------------------------------------------------------
-- Rational identities

rat-I1 : ∀ A B d → crossℚ A d *ℚ norm² B ≡ crossℚ A B *ℚ dot B d +ℚ dot A B *ℚ crossℚ B d
rat-I1 (a₁ , a₂) (b₁ , b₂) (d₁ , d₂) = go a₁ a₂ b₁ b₂ d₁ d₂
  where
  go : ∀ a₁ a₂ b₁ b₂ d₁ d₂ →
    (a₁ *ℚ d₂ -ℚ a₂ *ℚ d₁) *ℚ (b₁ *ℚ b₁ +ℚ b₂ *ℚ b₂) ≡
    (a₁ *ℚ b₂ -ℚ a₂ *ℚ b₁) *ℚ (b₁ *ℚ d₁ +ℚ b₂ *ℚ d₂) +ℚ (a₁ *ℚ b₁ +ℚ a₂ *ℚ b₂) *ℚ (b₁ *ℚ d₂ -ℚ b₂ *ℚ d₁)
  go = solve-∀

rat-I2 : ∀ A B d → dot A B *ℚ crossℚ A d ≡ crossℚ A B *ℚ dot A d +ℚ crossℚ B d *ℚ norm² A
rat-I2 (a₁ , a₂) (b₁ , b₂) (d₁ , d₂) = go a₁ a₂ b₁ b₂ d₁ d₂
  where
  go : ∀ a₁ a₂ b₁ b₂ d₁ d₂ →
    (a₁ *ℚ b₁ +ℚ a₂ *ℚ b₂) *ℚ (a₁ *ℚ d₂ -ℚ a₂ *ℚ d₁) ≡
    (a₁ *ℚ b₂ -ℚ a₂ *ℚ b₁) *ℚ (a₁ *ℚ d₁ +ℚ a₂ *ℚ d₂) +ℚ (b₁ *ℚ d₂ -ℚ b₂ *ℚ d₁) *ℚ (a₁ *ℚ a₁ +ℚ a₂ *ℚ a₂)
  go = solve-∀

------------------------------------------------------------------------
-- Weights over K

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Lengths K E using (IsLenK)
  open IsLenK

  -- num and den of the sector weight (ℓA, ℓB lengths of A, B).
  weightNum : Point → Point → Point → Carrier → Carrier → Carrier
  weightNum A B d LA LB = ι (crossℚ A d) * LB + - (ι (crossℚ B d) * LA)

  weightDen : Carrier → Carrier → Carrier
  weightDen LA LB = LA * LB

  private
    -- the identity in K, from the hypotheses in K
    ring-step : ∀ a b cc x y m NA NB LA LB →
      LA * LA ≡ NA → LB * LB ≡ NB →
      a * NB ≡ cc * y + m * b → m * a ≡ cc * x + b * NA →
      (a * LB + - (b * LA)) * (LA * LB + m) ≡ cc * (x * LB + y * LA)
    ring-step a b cc x y m NA NB LA LB sA sB h1 h2 =
      trans (expand a b m LA LB)
       (trans (cong₂ _+_ (cong (LA *_) (cong₂ _+_ (cong (a *_) sB) refl)) (cong (LB *_) (cong₂ _+_ refl (cong (λ t → - (b * t)) sA))))
         (trans (cong₂ _+_ (cong (LA *_) (e1 a NB m b cc y h1)) (cong (LB *_) (e2 m a b NA cc x h2)))
           (fin cc x y LA LB)))
      where
      expand : ∀ a b m LA LB → (a * LB + - (b * LA)) * (LA * LB + m)
        ≡ LA * (a * (LB * LB) + - (m * b)) + LB * (m * a + - (b * (LA * LA)))
      expand = λ a b m LA LB → solve 5 (λ a b m LA LB → ((a :* LB) :+ (:- (b :* LA))) :* ((LA :* LB) :+ m)
        := ((LA :* ((a :* (LB :* LB)) :+ (:- (m :* b)))) :+ (LB :* ((m :* a) :+ (:- (b :* (LA :* LA))))))) refl a b m LA LB
      cancelr : ∀ u v → u + v + - v ≡ u
      cancelr = λ u v → solve 2 (λ u v → ((u :+ v) :+ (:- v)) := u) refl u v
      e1 : ∀ a NB m b cc y → a * NB ≡ cc * y + m * b → a * NB + - (m * b) ≡ cc * y
      e1 = λ a NB m b cc y h → trans (cong (_+ - (m * b)) h) (cancelr (cc * y) (m * b))
      e2 : ∀ m a b NA cc x → m * a ≡ cc * x + b * NA → m * a + - (b * NA) ≡ cc * x
      e2 = λ m a b NA cc x h → trans (cong (_+ - (b * NA)) h) (cancelr (cc * x) (b * NA))
      fin : ∀ cc x y LA LB → LA * (cc * y) + LB * (cc * x) ≡ cc * (x * LB + y * LA)
      fin = λ cc x y LA LB → solve 5 (λ cc x y LA LB → ((LA :* (cc :* y)) :+ (LB :* (cc :* x))) := (cc :* ((x :* LB) :+ (y :* LA)))) refl cc x y LA LB

  -- num · P = ι cross(A,B) · (ι⟨A,d⟩ ℓB + ι⟨B,d⟩ ℓA)
  weight-identity : ∀ A B d {LA LB} → IsLenK A LA → IsLenK B LB →
    weightNum A B d LA LB * (LA * LB + ι (dot A B))
    ≡ ι (crossℚ A B) * (ι (dot A d) * LB + ι (dot B d) * LA)
  weight-identity A B d {LA} {LB} lA lB = ring-step _ _ _ _ _ _ _ _ LA LB (square lA) (square lB) h1 h2
    where
    h1 = trans (sym (ι-* _ _)) (trans (cong ι (rat-I1 A B d))
           (trans (ι-+ _ _) (cong₂ _+_ (ι-* _ _) (ι-* _ _))))
    h2 = trans (sym (ι-* _ _)) (trans (cong ι (rat-I2 A B d))
           (trans (ι-+ _ _) (cong₂ _+_ (ι-* _ _) (ι-* _ _))))

  private
    -- N·P ≥ 0, P ≥ 0, P ≠ 0 give N ≥ 0.
    nn-cancel : ∀ {N P} → 0# ≤ N * P → 0# ≤ P → P ≢ 0# → 0# ≤ N
    nn-cancel {N} {P} h hP P≠0 with ≤-total N 0#
    ... | inj₂ 0≤N = 0≤N
    ... | inj₁ N≤0 with no-zero-divisors {N} {P} (≤-antisym (≤0 (≤-trans (mul⁺ (neg-nonneg N≤0) hP) (≤-reflexive (negmul N P)))) h)
      where
      negmul : ∀ N P → (- N) * P ≡ - (N * P)
      negmul = λ N P → solve 2 (λ N P → ((:- N) :* P) := (:- (N :* P))) refl N P
    ... | inj₁ N≡0 = ≤-reflexive (sym N≡0)
    ... | inj₂ P≡0 = ⊥-elim (P≠0 P≡0)

    rat-lagrange : ∀ A B → norm² A *ℚ norm² B ≡ dot A B *ℚ dot A B +ℚ crossℚ A B *ℚ crossℚ A B
    rat-lagrange (a₁ , a₂) (b₁ , b₂) = go a₁ a₂ b₁ b₂
      where
      go : ∀ a₁ a₂ b₁ b₂ →
        (a₁ *ℚ a₁ +ℚ a₂ *ℚ a₂) *ℚ (b₁ *ℚ b₁ +ℚ b₂ *ℚ b₂) ≡
        (a₁ *ℚ b₁ +ℚ a₂ *ℚ b₂) *ℚ (a₁ *ℚ b₁ +ℚ a₂ *ℚ b₂) +ℚ (a₁ *ℚ b₂ -ℚ a₂ *ℚ b₁) *ℚ (a₁ *ℚ b₂ -ℚ a₂ *ℚ b₁)
      go = solve-∀

    -- (ℓAℓB)² = (ι⟨A,B⟩)² + (ι cross(A,B))²
    LL² : ∀ A B {LA LB} → IsLenK A LA → IsLenK B LB →
      (LA * LB) * (LA * LB) ≡ ι (dot A B) * ι (dot A B) + ι (crossℚ A B) * ι (crossℚ A B)
    LL² A B {LA} {LB} lA lB =
      trans (sq LA LB) (trans (cong₂ _*_ (square lA) (square lB))
        (trans (sym (ι-* _ _)) (trans (cong ι (rat-lagrange A B))
          (trans (ι-+ _ _) (cong₂ _+_ (ι-* _ _) (ι-* _ _))))))
      where
      sq : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
      sq = λ a b → solve 2 (λ a b → ((a :* b) :* (a :* b)) := ((a :* a) :* (b :* b))) refl a b

    P≥0 : ∀ {LL m cc} → 0# ≤ LL → LL * LL ≡ m * m + cc * cc → 0# ≤ LL + m
    P≥0 {LL} {m} {cc} 0≤LL e with ≤-total 0# m
    ... | inj₁ 0≤m = add⁺ 0≤LL 0≤m
    ... | inj₂ m≤0 = ≤-trans (sub-nonneg (sqrt-monotone (neg-nonneg m≤0) 0≤LL
          (≤-trans (≤-reflexive (sq-neg m)) (≤-trans (≤-trans (≤-reflexive (sym (+-identityʳ (m * m)))) (+-mono-≤ ≤-refl (square≥0 cc))) (≤-reflexive (sym e))))))
        (≤-reflexive (cong (LL +_) (nn m)))
      where nn : ∀ m → - (- m) ≡ m
            nn = λ m → solve 1 (λ m → (:- (:- m)) := m) refl m

    P≢0 : ∀ {LL m cc} → LL * LL ≡ m * m + cc * cc → cc ≢ 0# → LL + m ≢ 0#
    P≢0 {LL} {m} {cc} e cc≠0 p0 with no-zero-divisors {cc} {cc} cc²≡0
      where
      LL≡-m : LL ≡ - m
      LL≡-m = trans (lem LL m) (trans (cong (_+ - m) p0) (+-identityˡ (- m)))
        where lem : ∀ a b → a ≡ (a + b) + - b
              lem = λ a b → solve 2 (λ a b → a := ((a :+ b) :+ (:- b))) refl a b
      mm : m * m + cc * cc ≡ m * m
      mm = trans (sym e) (trans (cong₂ _*_ LL≡-m LL≡-m) (sq-neg m))
      cc²≡0 : cc * cc ≡ 0#
      cc²≡0 = trans (lem2 (m * m) (cc * cc)) (trans (cong (_+ - (m * m)) mm) (+-inverseʳ (m * m)))
        where lem2 : ∀ a b → b ≡ (a + b) + - a
              lem2 = λ a b → solve 2 (λ a b → b := ((a :+ b) :+ (:- a))) refl a b
    ... | inj₁ z = cc≠0 z
    ... | inj₂ z = cc≠0 z

  -- Nonnegativity of the sector weight.
  weight-nonneg : ∀ {A B d LA LB} → IsLenK A LA → IsLenK B LB →
    0ℚ ≤ℚ dot A d → 0ℚ ≤ℚ dot B d → 0ℚ <ℚ crossℚ A B → 0# ≤ weightNum A B d LA LB
  weight-nonneg {A} {B} {d} {LA} {LB} lA lB hA hB hc =
    nn-cancel {P = LA * LB + ι (dot A B)}
      (≤-trans rhs≥0 (≤-reflexive (sym (weight-identity A B d lA lB))))
      (P≥0 (mul⁺ (nonneg lA) (nonneg lB)) (LL² A B lA lB))
      (P≢0 (LL² A B lA lB) cc≠0)
    where
    z≤ : ∀ {q} → 0ℚ ≤ℚ q → 0# ≤ ι q
    z≤ h = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ h)
    cc≠0 : ι (crossℚ A B) ≢ 0#
    cc≠0 z = QP.<⇒≢ hc (sym (ι-inj0 z))
    rhs≥0 : 0# ≤ ι (crossℚ A B) * (ι (dot A d) * LB + ι (dot B d) * LA)
    rhs≥0 = mul⁺ (z≤ (QP.<⇒≤ hc)) (add⁺ (mul⁺ (z≤ hA) (nonneg lB)) (mul⁺ (z≤ hB) (nonneg lA)))

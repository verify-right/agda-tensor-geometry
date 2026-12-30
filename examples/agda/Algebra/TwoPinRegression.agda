{-# OPTIONS --safe --without-K #-}
-- Pin (1,0) at zero, then bracket (3,1) by consecutive multiples of
-- 1/(b+1) in the extended relation. Both pins survive in the last tower.
module Algebra.TwoPinRegression where

open import Algebra.CostPinSeveralRegression using (lb-1,0; tower; d10; module S)
open import Algebra.StrassenPreorderProductRegression using (price; price-1,0)
open import Algebra.CostPinSecond using (lb-ratio; largest; ratio; ≲-AL)
open import Algebra.CostSaturation using (CostRelation; module Saturation)
open import Algebra.StrassenPreorderProduct using (ℕ²)
open import Algebra.Bundles using (CommutativeSemiring)
open CommutativeSemiring ℕ² using () renaming (*-commutativeMonoid to M)
open import Algebra.CostPSaturation M price using (npow; module PSat)
open import Algebra.CostFreePin M price using (persist)
open import Algebra.AsymptoticCostRelation using (module NatLemmas)
open NatLemmas M using (nq; nq-nn)
open import Algebra.StrassenPreorder using (pow)
open import Data.Nat.Base using (ℕ; suc; zero; _^_; _≤_; _*_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; 1/_; NonZero) renaming (_*_ to _·_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans)

private
  module P = PSat {1 , 0} {0ℚ} {0ℚ} lb-1,0 price-1,0
  module H = Saturation M price

bracket : ∀ b → Σ ℕ λ a → (2 ^ a ≤ 3 ^ suc b) × (3 ^ suc b ≤ 2 ^ suc a)
bracket b with largest (suc b)
... | a , _ , lo , inj₂ lt = a , lo , N.<⇒≤ lt
... | a , _ , lo , inj₁ eq = a , lo , N.≤-trans
  (N.^-monoˡ-≤ (suc b) (s≤s (s≤s (s≤s (z≤n {1})))))
  (N.≤-trans (N.≤-reflexive (trans (N.^-*-assoc 2 2 (suc b)) (cong (2 ^_) (sym eq))))
    (N.<⇒≤ (N.^-monoʳ-< 2 (s≤s (s≤s z≤n)) {a} {suc a} (s≤s N.≤-refl))))

private
  first : ∀ n → proj₁ (npow n (1 , 0)) ≡ 1
  first zero = refl
  first (suc n) = trans (N.*-identityˡ _) (first n)

  orbit : ∀ a b → 2 ^ a ≤ 3 ^ suc b → ∀ n →
    H.LowerBound (3 * proj₁ (npow n (1 , 0)) , 1 * proj₂ (npow n (1 , 0))) (ratio a b)
  orbit a b lo n u h = lb-ratio a b (1 * proj₂ (npow n (1 , 0))) lo u
    (H.H-cong {_ , 1 * proj₂ (npow n (1 , 0))} {3 , 1 * proj₂ (npow n (1 , 0))} {u}
      (cong (3 *_) (first n) , refl) h)

  fst : ∀ x n → proj₁ (pow ℕ² (x , 1) n) ≡ x ^ n
  fst x zero = refl
  fst x (suc n) = cong (x *_) (fst x n)

  snd : ∀ x n → proj₂ (pow ℕ² (x , 1) n) ≡ 1
  snd x zero = refl
  snd x (suc n) = trans (N.*-identityˡ _) (snd x n)

  cancel : ∀ (p q : ℚ) .{{_ : NonZero q}} → p ≡ q · (p · (1/ q))
  cancel p q = sym (trans (sym (Q.*-assoc q p (1/ q))) (trans (cong (_· (1/ q)) (Q.*-comm q p))
      (trans (Q.*-assoc p q (1/ q)) (trans (cong (p ·_) (Q.*-inverseʳ q)) (Q.*-identityʳ _)))))
  upper : ∀ a b → 3 ^ suc b ≤ 2 ^ a → CostRelation.C price (3 , 1) (ratio a b)
  upper a b le = a , b ,
    Q.≤-reflexive (cancel (nq a) (nq (suc b)) {{Q.pos⇒nonZero (nq (suc b)) {{Q.pos+nonNeg⇒pos 1ℚ (nq b) {{nq-nn b}}}}}}) ,
    ≲-AL {pow ℕ² (3 , 1) (suc b)} {pow ℕ² (2 , 1) a}
    (N.≤-trans (N.≤-reflexive (fst 3 (suc b))) (N.≤-trans le (N.≤-reflexive (sym (fst 2 a)))) ,
     N.≤-reflexive (trans (snd 3 (suc b)) (sym (snd 2 a))))

module Pair (b a : ℕ) (lo : 2 ^ a ≤ 3 ^ suc b) (hi : 3 ^ suc b ≤ 2 ^ suc a) where
  second : S.Dist P.saturationP
  second = S.dist (3 , 1) (ratio a b) (ratio (suc a) b)
    (persist {1 , 0} {0ℚ} lb-1,0 price-1,0 {3 , 1} {ratio a b} (orbit a b lo))
    (P.H⊆Hp {3 , 1} {ratio (suc a) b} (H.C⇒H {3 , 1} {ratio (suc a) b} (upper (suc a) b hi)))

  both : S.Several P.saturationP ((1 , 0) ∷ []) (((1 , 0) , 0ℚ) ∷ []) (second S.∷ S.[])
  both = S.pin-several-from {R' = price} {xs = []} {req = []} tower d10 (second S.∷ S.[])

  private module F = Saturation M (S.Several.rel both)
  pins : (F.LowerBound (1 , 0) 0ℚ × F.Pinned (1 , 0)) ×
         (F.LowerBound (3 , 1) (ratio a b) × F.Pinned (3 , 1))
  pins = S.pinned-lower-from tower d10 (second S.∷ S.[]) {1 , 0} {0ℚ} (here refl) ,
         S.pinned-lower-from tower d10 (second S.∷ S.[]) {3 , 1} {ratio a b} (there (here refl))

module At (b : ℕ) where
  private
    result = bracket b
  module Selected = Pair b (proj₁ result) (proj₁ (proj₂ result)) (proj₂ (proj₂ result))

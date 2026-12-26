{-# OPTIONS --safe --without-K #-}
-- Amplification of the dyadic errors of Definition 5.1 by restriction maps of bounded height.
--
-- Transitivity of ⪯M (`Arithmetic.DyadicRestriction`) applies the maps of the outer comparison to the error
-- terms Gₙ and Lₙ of the inner one. Results, for As : Maps es ds with `HtMaps h As` and r = length ds legs:
--     additivity   act As (S + T) = act As S + act As T                                     (`act-+`)
--     divisible    every entry of T in 2^(r·h + j) ℤ  ⇒  every entry of act As T in 2^j ℤ    (`Div2-act`)
-- The loss r·h is the denominator of the product of r entries of height ≤ h.
module Arithmetic.DyadicRestrictionTrans where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (Div2; Small)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Tensor.Finite CS
import Algebra.Solver.CommutativeMonoid (CommutativeRing.*-commutativeMonoid QP.+-*-commutativeRing) as MulS
import Algebra.Solver.CommutativeMonoid (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) as AddS

private
  variable
    ds es : Shape

------------------------------------------------------------------------
-- Additivity

sum-+ : ∀ n (f g : Fin n → ℚ) → sum {n} (λ i → f i ℚ.+ g i) ≡ sum {n} f ℚ.+ sum {n} g
sum-+ zero    f g = sym (QP.+-identityˡ 0ℚ)
sum-+ (suc n) f g = trans (cong ((f Fin.zero ℚ.+ g Fin.zero) ℚ.+_) (sum-+ n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
  (AddS.solve 4 (λ a b c d → ((a AddS.⊕ b) AddS.⊕ (c AddS.⊕ d)) , ((a AddS.⊕ c) AddS.⊕ (b AddS.⊕ d)) )
     refl (f Fin.zero) (g Fin.zero) (sum {n} (λ i → f (Fin.suc i))) (sum {n} (λ i → g (Fin.suc i))))

-- `act As` is additive.
act-+ : ∀ {es ds} (As : Maps es ds) (S T : Tensor ds) →
  act As (λ i → S i ℚ.+ T i) ≈ᵗ (λ j → act As S j ℚ.+ act As T j)
act-+ []       S T tt = refl
act-+ (_∷_ {d = d} A As) S T (j , js) =
  trans (sum-cong-≋ {d} (λ i → trans (cong (A j i ℚ.*_) (act-+ As (tail-at S i) (tail-at T i) js))
                                     (QP.*-distribˡ-+ (A j i) _ _)))
        (sum-+ d (λ i → A j i ℚ.* act As (tail-at S i) js) (λ i → A j i ℚ.* act As (tail-at T i) js))

------------------------------------------------------------------------
-- Divisible errors

Div2-+ : ∀ {k a b} → Div2 k a → Div2 k b → Div2 k (a ℚ.+ b)
Div2-+ {k} (z , e) (w , e′) = z ℤ.+ w ,
  trans (cong₂ ℚ._+_ e e′) (trans (sym (QP.*-distribˡ-+ (P k) (ι z) (ι w))) (cong (P k ℚ.*_) (sym (+-homo z w))))

Div2-sum : ∀ {k} n {f : Fin n → ℚ} → (∀ i → Div2 k (f i)) → Div2 k (sum {n} f)
Div2-sum         zero    d = Div2-zero _
Div2-sum {k} (suc n) {f} d = Div2-+ {k} (d Fin.zero) (Div2-sum {k} n {λ i → f (Fin.suc i)} (λ i → d (Fin.suc i)))

-- A dyadic entry of height h divides the denominator 2^h.
Div2-* : ∀ {h j A y} → Ht h A → Div2 (h +ₙ j) y → Div2 j (A ℚ.* y)
Div2-* {h} {j} {A} {y} (m , _ , eA) (z , ey) = m ℤ.* z ,
  trans (cong (A ℚ.*_) ey)
  (trans (cong (λ t → A ℚ.* (t ℚ.* ι z)) (P-+ h j))
  (trans (MulS.solve 4 (λ a p q x → (a MulS.⊕ ((p MulS.⊕ q) MulS.⊕ x)) , (q MulS.⊕ ((p MulS.⊕ a) MulS.⊕ x))) refl A (P h) (P j) (ι z))
  (trans (cong (λ t → P j ℚ.* (t ℚ.* ι z)) (sym eA))
         (cong (P j ℚ.*_) (sym (*-homo m z))))))

private
  budget : ∀ r h j → (h +ₙ r ×ₙ h) +ₙ j ≡ r ×ₙ h +ₙ (h +ₙ j)
  budget r h j = solve 3 (λ r h j → (h :+ r :* h) :+ j := r :* h :+ (h :+ j)) refl r h j

-- Acting by r legs of height ≤ h costs r·h in the divisibility exponent.
Div2-act : ∀ {es ds h} {As : Maps es ds} → HtMaps h As → ∀ {j} {T : Tensor ds} →
  (∀ is → Div2 (length ds ×ₙ h +ₙ j) (T is)) → ∀ js → Div2 j (act As T js)
Div2-act []         d tt = d tt
Div2-act {ds = d ∷ ds} {h = h} (hA ∷ hAs) {j} {T} dT (j′ , js) =
  Div2-sum d (λ i → Div2-* (hA j′ i)
    (Div2-act hAs {h +ₙ j} {tail-at T i} (λ is → subst (λ k → Div2 k (T (i , is))) (budget (length ds) h j) (dT (i , is))) js))

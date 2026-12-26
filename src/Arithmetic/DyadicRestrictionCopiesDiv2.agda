{-# OPTIONS --safe --without-K #-}
-- Selector maps move entries without combining them: every entry of `act As T` is 0 or an entry of T.
-- Hence they preserve any predicate that holds at 0 (`Sel-pres`). Since `copies` is built from the selectors
-- `left`/`right`, copies preserve divisibility (`Div2-copies`).
-- `Small` is not preserved at the same exponent in general: for scalars (ds = []), copies m T = m·T.
module Arithmetic.DyadicRestrictionCopiesDiv2 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Product.Base using (Σ; _,_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; Div2)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero)
open import Arithmetic.DyadicRestrictionTrans using (Div2-+)
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionCopies using (leftMat; rightMat; leftMat-↑ˡ; leftMat-↑ʳ; rightMat-↑ˡ; rightMat-↑ʳ)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)
import Matrix.Base (CommutativeSemiring.semiring CS) as MB
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (fin-cases)

Sel-leftMat : ∀ d e → Sel (leftMat d e)
Sel-leftMat d e i = fin-cases d e (λ i → Σ _ λ o → ∀ l → leftMat d e i l ≡ rowOf o l)
  (λ a → just a , λ l → leftMat-↑ˡ d e a l)
  (λ b → nothing , λ l → leftMat-↑ʳ d e b l) i

Sel-rightMat : ∀ d e → Sel (rightMat d e)
Sel-rightMat d e i = fin-cases d e (λ i → Σ _ λ o → ∀ l → rightMat d e i l ≡ rowOf o l)
  (λ a → nothing , λ l → rightMat-↑ˡ d e a l)
  (λ b → just b , λ l → rightMat-↑ʳ d e b l) i

SelMaps-left : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → SelMaps (left z)
SelMaps-left end     = []
SelMaps-left (leg {d} {e} z) = Sel-leftMat d e ∷ SelMaps-left z

SelMaps-right : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → SelMaps (right z)
SelMaps-right end     = []
SelMaps-right (leg {d} {e} z) = Sel-rightMat d e ∷ SelMaps-right z

sum-zero-row : ∀ n (a b : Fin n → ℚ) → (∀ l → a l ≡ 0ℚ) → MB.sum {n} (λ l → a l ℚ.* b l) ≡ 0ℚ
sum-zero-row n a b z = trans (MB.sum-cong-≋ {n} (λ l → trans (cong (ℚ._* b l) (z l)) (QP.*-zeroˡ (b l)))) (MB.sum-zero n)

sum-delta-row : ∀ n (a b : Fin n → ℚ) (i0 : Fin n) → (∀ l → a l ≡ rowOf (just i0) l) → MB.sum {n} (λ l → a l ℚ.* b l) ≡ b i0
sum-delta-row n a b i0 e = trans (MB.sum-cong-≋ {n} (λ l → cong (ℚ._* b l) (e l))) (MB.delta-left i0 b)

-- Selector maps preserve every predicate that holds at 0 and at the entries of T.
Sel-pres : ∀ (Q : ℚ → Set) → Q 0ℚ → ∀ {es ds} {As : Maps es ds} → SelMaps As → {T : Tensor ds} →
  (∀ is → Q (T is)) → ∀ js → Q (act As T js)
Sel-pres Q q0 []        qT tt = qT tt
Sel-pres Q q0 {es = e ∷ es} {ds = d ∷ ds} {As = A ∷ As} (sA ∷ sAs) {T} qT (j , js) with sA j
... | nothing , r = subst Q (sym (sum-zero-row d (A j) (λ i → act As (tail-at T i) js) r)) q0
... | just i0 , r = subst Q (sym (sum-delta-row d (A j) (λ i → act As (tail-at T i) js) i0 r))
                      (Sel-pres Q q0 sAs {tail-at T i0} (λ is → qT (i0 , is)) js)

Div2-copies : ∀ {j ds} m {T : Tensor ds} → (∀ is → Div2 j (T is)) → ∀ is → Div2 j (copies m T is)
Div2-copies zero    dT is = Div2-zero _
Div2-copies {j} {ds} (suc m) {T} dT is =
  Div2-+ {j} (Sel-pres (Div2 j) (Div2-zero _) (SelMaps-left (zipSuc ds m)) dT is)
             (Sel-pres (Div2 j) (Div2-zero _) (SelMaps-right (zipSuc ds m)) (Div2-copies m dT) is)

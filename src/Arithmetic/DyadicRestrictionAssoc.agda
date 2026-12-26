{-# OPTIONS --safe --without-K #-}
-- Associativity of the direct sum as a restriction by selectors:
--     direct w₂ S (direct w₁ T U)  ⪰  direct z₂ (direct z₁ S T) U
-- on legs of dimension d + (e + g) and (d + e) + g.
module Arithmetic.DyadicRestrictionAssoc where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using ([_,_]′)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionCopies using (leftMat; rightMat; leftMat-↑ˡ; leftMat-↑ʳ; rightMat-↑ˡ; rightMat-↑ʳ)
open import Arithmetic.DyadicRestrictionTrans using (act-+)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)
import Matrix.Base (CommutativeSemiring.semiring CS) as MB
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (fin-cases)

------------------------------------------------------------------------
-- One leg

asc : ∀ d e g → Fin ((d +ₙ e) +ₙ g) → Fin (d +ₙ (e +ₙ g))
asc d e g i = [ (λ ab → [ (λ a → a ↑ˡ (e +ₙ g)) , (λ b → d ↑ʳ (b ↑ˡ g)) ]′ (splitAt d ab)) , (λ c → d ↑ʳ (e ↑ʳ c)) ]′ (splitAt (d +ₙ e) i)

asc-1 : ∀ d e g (a : Fin d) → asc d e g ((a ↑ˡ e) ↑ˡ g) ≡ a ↑ˡ (e +ₙ g)
asc-1 d e g a rewrite FP.splitAt-↑ˡ (d +ₙ e) (a ↑ˡ e) g | FP.splitAt-↑ˡ d a e = refl

asc-2 : ∀ d e g (b : Fin e) → asc d e g ((d ↑ʳ b) ↑ˡ g) ≡ d ↑ʳ (b ↑ˡ g)
asc-2 d e g b rewrite FP.splitAt-↑ˡ (d +ₙ e) (d ↑ʳ b) g | FP.splitAt-↑ʳ d e b = refl

asc-3 : ∀ d e g (c : Fin g) → asc d e g ((d +ₙ e) ↑ʳ c) ≡ d ↑ʳ (e ↑ʳ c)
asc-3 d e g c rewrite FP.splitAt-↑ʳ (d +ₙ e) g c = refl

assocMat : ∀ d e g → Matrix ((d +ₙ e) +ₙ g) (d +ₙ (e +ₙ g))
assocMat d e g i j = I (asc d e g i) j

Sel-assocMat : ∀ d e g → Sel (assocMat d e g)
Sel-assocMat d e g = Sel-cast (asc d e g)

private
  row-I : ∀ {n} {R : Fin n → ℚ} (j : Fin n) (f : Fin n → ℚ) → (∀ l → R l ≡ I j l) →
    MB.sum (λ l → R l ℚ.* f l) ≡ f j
  row-I j f e = trans (MB.sum-cong-≋ (λ l → cong (ℚ._* f _) (e l))) (MB.delta-left j f)

  row-0 : ∀ {n} {R : Fin n → ℚ} (f : Fin n → ℚ) → (∀ l → R l ≡ 0ℚ) → MB.sum (λ l → R l ℚ.* f l) ≡ 0ℚ
  row-0 {n} f e = trans (MB.sum-cong-≋ {n} (λ l → trans (cong (ℚ._* f l) (e l)) (QP.*-zeroˡ (f l)))) (MB.sum-zero n)

  -- (assocMat · X) i k = X (asc i) k
  asc-· : ∀ {d e g n} (X : Matrix (d +ₙ (e +ₙ g)) n) i k → (assocMat d e g · X) i k ≡ X (asc d e g i) k
  asc-· {d} {e} {g} X i k = MB.delta-left (asc d e g i) (λ l → X l k)

-- (i)  assoc · left₂ = left₂′ · left₁
assoc-i : ∀ d e g (i : Fin ((d +ₙ e) +ₙ g)) k →
  (assocMat d e g · leftMat d (e +ₙ g)) i k ≡ (leftMat (d +ₙ e) g · leftMat d e) i k
assoc-i d e g i k = trans (asc-· {d} {e} {g} (leftMat d (e +ₙ g)) i k) (sym (go i))
  where
  go : ∀ i → (leftMat (d +ₙ e) g · leftMat d e) i k ≡ leftMat d (e +ₙ g) (asc d e g i) k
  go = fin-cases (d +ₙ e) g _
    (λ ab → fin-cases d e (λ ab → (leftMat (d +ₙ e) g · leftMat d e) (ab ↑ˡ g) k ≡ leftMat d (e +ₙ g) (asc d e g (ab ↑ˡ g)) k)
      (λ a → trans (row-I (a ↑ˡ e) (λ l → leftMat d e l k) (leftMat-↑ˡ (d +ₙ e) g (a ↑ˡ e)))
             (trans (leftMat-↑ˡ d e a k)
               (sym (trans (cong (λ y → leftMat d (e +ₙ g) y k) (asc-1 d e g a)) (leftMat-↑ˡ d (e +ₙ g) a k)))))
      (λ b → trans (row-I (d ↑ʳ b) (λ l → leftMat d e l k) (leftMat-↑ˡ (d +ₙ e) g (d ↑ʳ b)))
             (trans (leftMat-↑ʳ d e b k)
               (sym (trans (cong (λ y → leftMat d (e +ₙ g) y k) (asc-2 d e g b)) (leftMat-↑ʳ d (e +ₙ g) (b ↑ˡ g) k))))) ab)
    (λ c → trans (row-0 (λ l → leftMat d e l k) (leftMat-↑ʳ (d +ₙ e) g c))
           (sym (trans (cong (λ y → leftMat d (e +ₙ g) y k) (asc-3 d e g c)) (leftMat-↑ʳ d (e +ₙ g) (e ↑ʳ c) k))))

private
  -- ((assoc · right₂) · Y) i k as a sum over the row asc i of right₂.
  asc-ʳ : ∀ {d e g n} (Y : Matrix (e +ₙ g) n) i k →
    ((assocMat d e g · rightMat d (e +ₙ g)) · Y) i k ≡ MB.sum (λ l → rightMat d (e +ₙ g) (asc d e g i) l ℚ.* Y l k)
  asc-ʳ {d} {e} {g} Y i k = MB.sum-cong-≋ (λ l → cong (ℚ._* Y l k) (asc-· {d} {e} {g} (rightMat d (e +ₙ g)) i l))


-- (ii)  assoc · right₂ · left₁ = left₂′ · right₁
assoc-ii : ∀ d e g (i : Fin ((d +ₙ e) +ₙ g)) k →
  ((assocMat d e g · rightMat d (e +ₙ g)) · leftMat e g) i k ≡ (leftMat (d +ₙ e) g · rightMat d e) i k
assoc-ii d e g i k = trans (asc-ʳ {d} {e} {g} (leftMat e g) i k) (sym (go i))
  where
  S : Fin (d +ₙ (e +ₙ g)) → ℚ
  S y = MB.sum (λ l → rightMat d (e +ₙ g) y l ℚ.* leftMat e g l k)
  go : ∀ i → (leftMat (d +ₙ e) g · rightMat d e) i k ≡ S (asc d e g i)
  go = fin-cases (d +ₙ e) g _
    (λ ab → fin-cases d e (λ ab → (leftMat (d +ₙ e) g · rightMat d e) (ab ↑ˡ g) k ≡ S (asc d e g (ab ↑ˡ g)))
      (λ a → trans (row-I (a ↑ˡ e) (λ l → rightMat d e l k) (leftMat-↑ˡ (d +ₙ e) g (a ↑ˡ e)))
             (trans (rightMat-↑ˡ d e a k)
               (sym (trans (cong S (asc-1 d e g a)) (row-0 (λ l → leftMat e g l k) (rightMat-↑ˡ d (e +ₙ g) a))))))
      (λ b → trans (row-I (d ↑ʳ b) (λ l → rightMat d e l k) (leftMat-↑ˡ (d +ₙ e) g (d ↑ʳ b)))
             (trans (rightMat-↑ʳ d e b k)
               (sym (trans (cong S (asc-2 d e g b))
                 (trans (row-I (b ↑ˡ g) (λ l → leftMat e g l k) (rightMat-↑ʳ d (e +ₙ g) (b ↑ˡ g)))
                        (leftMat-↑ˡ e g b k)))))) ab)
    (λ c → trans (row-0 (λ l → rightMat d e l k) (leftMat-↑ʳ (d +ₙ e) g c))
           (sym (trans (cong S (asc-3 d e g c))
             (trans (row-I (e ↑ʳ c) (λ l → leftMat e g l k) (rightMat-↑ʳ d (e +ₙ g) (e ↑ʳ c)))
                    (leftMat-↑ʳ e g c k)))))

-- (iii)  assoc · right₂ · right₁ = right₂′
assoc-iii : ∀ d e g (i : Fin ((d +ₙ e) +ₙ g)) k →
  ((assocMat d e g · rightMat d (e +ₙ g)) · rightMat e g) i k ≡ rightMat (d +ₙ e) g i k
assoc-iii d e g i k = trans (asc-ʳ {d} {e} {g} (rightMat e g) i k) (sym (go i))
  where
  S : Fin (d +ₙ (e +ₙ g)) → ℚ
  S y = MB.sum (λ l → rightMat d (e +ₙ g) y l ℚ.* rightMat e g l k)
  go : ∀ i → rightMat (d +ₙ e) g i k ≡ S (asc d e g i)
  go = fin-cases (d +ₙ e) g _
    (λ ab → fin-cases d e (λ ab → rightMat (d +ₙ e) g (ab ↑ˡ g) k ≡ S (asc d e g (ab ↑ˡ g)))
      (λ a → trans (rightMat-↑ˡ (d +ₙ e) g (a ↑ˡ e) k)
               (sym (trans (cong S (asc-1 d e g a)) (row-0 (λ l → rightMat e g l k) (rightMat-↑ˡ d (e +ₙ g) a)))))
      (λ b → trans (rightMat-↑ˡ (d +ₙ e) g (d ↑ʳ b) k)
               (sym (trans (cong S (asc-2 d e g b))
                 (trans (row-I (b ↑ˡ g) (λ l → rightMat e g l k) (rightMat-↑ʳ d (e +ₙ g) (b ↑ˡ g)))
                        (rightMat-↑ˡ e g b k))))) ab)
    (λ c → trans (rightMat-↑ʳ (d +ₙ e) g c k)
           (sym (trans (cong S (asc-3 d e g c))
             (trans (row-I (e ↑ʳ c) (λ l → rightMat e g l k) (rightMat-↑ʳ d (e +ₙ g) (e ↑ʳ c)))
                    (rightMat-↑ʳ e g c k)))))

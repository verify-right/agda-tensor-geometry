{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Arithmetic.FermionTensorSum {c ℓ} (R : CommutativeRing c ℓ) (S : Set) where

-- Product of sums for operators acting slot by slot on tuples of states.
--
-- Lean source: the step `∏ i, ∑ j, … = ∑ j : Fin N → …, ∏ i, …`
-- (`Fintype.prod_sum`) in `Fermion.sum_levelTerm`
-- (abc-lean/src/Lib/Combinatorics/FermionSplit.lean).  The Lean proof is a
-- classical hint only.
--
-- A one-slot operator acts on functions `S → Carrier`.  For slot operators
-- o₀ … o_{n-1}, `tensorAct` applies o₀ to the first coordinate and the rest
-- to the tail, as the operator `o₀ ⊗ … ⊗ o_{n-1}` does on functions of
-- tuples.  Tuples and index choices are vectors; `lookup`/`tabulate` give
-- the equivalence with Lean's `Fin N → _`.
--
-- Result `sumVec-tensorAct`: if each slot family has the one-slot sum rule
--   Σ_a P d a g h ≈ coef d · g h   (h low, g zero on high states),
-- then the sum over all index vectors of the tensor product acts as
-- Π coef · f h on low tuples h and f vanishing on tuples with a high slot.

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Relation.Unary.Any using (Any; here; there)
open import Data.Vec.Properties using (≡-dec)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Finite.SumRing R using (sum-cong; sum-swap; sum-scale)
open import Algebra.WordSum using (IsWordSum; module Laws)
open import Relation.Binary.Reasoning.Setoid setoid

Op : Set c
Op = (S → Carrier) → S → Carrier

tensorAct : ∀ n → Vec Op n → (Vec S n → Carrier) → Vec S n → Carrier
tensorAct zero [] f t = f t
tensorAct (suc n) (o ∷ os) f (s ∷ t) = o (λ s′ → tensorAct n os (λ t′ → f (s′ ∷ t′)) t) s

-- Sum over all vectors of n indices below m.
sumVec : ∀ m n → (Vec (Fin m) n → Carrier) → Carrier
sumVec m zero G = G []
sumVec m (suc n) G = sum (λ (a : Fin m) → sumVec m n (λ j → G (a ∷ j)))

-- The laws of `sumVec`, from `Algebra.WordSum`; the letter sum is `sum`.
private
  sumVec-isWordSum : ∀ m → IsWordSum setoid [] _∷_ (λ _ → sum {m}) (sumVec m)
  sumVec-isWordSum m = record { at-nil = λ _ → refl ; at-cons = λ _ _ → refl }

  module Words m = Laws setoid (sumVec-isWordSum m) (λ _ → sum-cong)

sumVec-cong : ∀ m n {F G : Vec (Fin m) n → Carrier} → (∀ j → F j ≈ G j) → sumVec m n F ≈ sumVec m n G
sumVec-cong = Words.cong

sumVec-scale : ∀ m n x (F : Vec (Fin m) n → Carrier) →
  x * sumVec m n F ≈ sumVec m n (λ j → x * F j)
sumVec-scale m n x = Words.image m (x *_) (*-cong refl) (λ _ → sum-scale x) n

sumVec-swap : ∀ m n (F : Fin m → Vec (Fin m) n → Carrier) →
  sum (λ (a : Fin m) → sumVec m n (F a)) ≈ sumVec m n (λ j → sum (λ (a : Fin m) → F a j))
sumVec-swap m n F = Words.exchange m sum sum-cong (λ _ G → sum-swap (λ i a → G a i)) n (λ j a → F a j)

-- Product of the slot coefficients.
module Tensor (m : ℕ) (D : Set) (P : D → Fin m → Op) (coef : D → Carrier)
  (Low High : S → Set) where

  prodC : ∀ {n} → Vec D n → Carrier
  prodC [] = 1#
  prodC (d ∷ ds) = coef d * prodC ds

  module _
    (vanish : ∀ d a (f : S → Carrier) → (∀ s → f s ≈ 0#) → ∀ h → P d a f h ≈ 0#)
    (single : ∀ d (g : S → Carrier) → (∀ s → High s → g s ≈ 0#) → ∀ h → Low h →
              sum (λ (a : Fin m) → P d a g h) ≈ coef d * g h)
    where

    tensor-vanish : ∀ n (ds : Vec D n) (js : Vec (Fin m) n) (f : Vec S n → Carrier) →
      (∀ t → f t ≈ 0#) → ∀ t → tensorAct n (zipWith P ds js) f t ≈ 0#
    tensor-vanish zero [] [] f e [] = e []
    tensor-vanish (suc n) (d ∷ ds) (j ∷ js) f e (s ∷ t) =
      vanish d j _ (λ s′ → tensor-vanish n ds js (λ t′ → f (s′ ∷ t′)) (λ t′ → e (s′ ∷ t′)) t) s

    sumVec-tensorAct : ∀ n (ds : Vec D n) (f : Vec S n → Carrier) →
      (∀ t → Any High t → f t ≈ 0#) → ∀ h → All Low h →
      sumVec m n (λ js → tensorAct n (zipWith P ds js) f h) ≈ prodC ds * f h
    sumVec-tensorAct zero [] f hf [] [] = sym (*-identityˡ _)
    sumVec-tensorAct (suc n) (d ∷ ds) f hf (h₀ ∷ t) (l₀ ∷ lt) = begin
      sum (λ (a : Fin m) → sumVec m n (λ js → P d a (G js) h₀))
        ≈⟨ sumVec-swap m n (λ a js → P d a (G js) h₀) ⟩
      sumVec m n (λ js → sum (λ (a : Fin m) → P d a (G js) h₀))
        ≈⟨ sumVec-cong m n (λ js → single d (G js) (G-high js) h₀ l₀) ⟩
      sumVec m n (λ js → coef d * G js h₀)
        ≈⟨ sym (sumVec-scale m n (coef d) (λ js → G js h₀)) ⟩
      coef d * sumVec m n (λ js → G js h₀)
        ≈⟨ *-cong refl (sumVec-tensorAct n ds (λ t′ → f (h₀ ∷ t′))
                         (λ t′ a → hf (h₀ ∷ t′) (there a)) t lt) ⟩
      coef d * (prodC ds * f (h₀ ∷ t))
        ≈⟨ sym (*-assoc _ _ _) ⟩
      (coef d * prodC ds) * f (h₀ ∷ t) ∎
      where
      G : Vec (Fin m) n → S → Carrier
      G js s′ = tensorAct n (zipWith P ds js) (λ t′ → f (s′ ∷ t′)) t
      G-high : ∀ js s′ → High s′ → G js s′ ≈ 0#
      G-high js s′ hs = tensor-vanish n ds js (λ t′ → f (s′ ∷ t′))
        (λ t′ → hf (s′ ∷ t′) (here hs)) t

    -- Matrix-entry form: f is the indicator of a low tuple g.
    module Indicator (_≟_ : DecidableEquality S) (low-high : ∀ {s} → Low s → High s → ⊥) where

      ind : ∀ {n} (g t : Vec S n) → Dec (t ≡ g) → Carrier
      ind g t (yes _) = 1#
      ind g t (no _) = 0#

      indicator : ∀ {n} → Vec S n → Vec S n → Carrier
      indicator g t = ind g t (≡-dec _≟_ t g)

      private
        ind-no : ∀ {n} (g t : Vec S n) (d : Dec (t ≡ g)) → ¬ (t ≡ g) → ind g t d ≈ 0#
        ind-no g t (yes e) ne = ⊥-elim (ne e)
        ind-no g t (no _) ne = refl

        all-any : ∀ {n} {g : Vec S n} → All Low g → Any High g → ⊥
        all-any (l ∷ _) (here h) = low-high l h
        all-any (_ ∷ ls) (there a) = all-any ls a

      indicator-high : ∀ {n} (g : Vec S n) → All Low g → ∀ t → Any High t → indicator g t ≈ 0#
      indicator-high g lg t a = ind-no g t (≡-dec _≟_ t g)
        (λ e → all-any lg (≡.subst (Any High) e a))

      sumVec-tensorAct-indicator : ∀ n (ds : Vec D n) (g : Vec S n) → All Low g →
        ∀ h → All Low h →
        sumVec m n (λ js → tensorAct n (zipWith P ds js) (indicator g) h)
          ≈ prodC ds * indicator g h
      sumVec-tensorAct-indicator n ds g lg h lh =
        sumVec-tensorAct n ds (indicator g) (indicator-high g lg) h lh

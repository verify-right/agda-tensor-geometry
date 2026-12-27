{-# OPTIONS --safe --without-K #-}
-- Leg permutations of three-leg tensors are equivalences of restriction.
--
-- A restriction acts legwise: a matrix on each leg.  Permuting the legs of both tensors and the
-- matrices in the same way preserves restriction:
--   `Restricts S T  ↔  Restricts (π S) (π T)`   for π = swap₀₁ and π = rot.
-- Proof: the action of three matrices is the triple sum
--   Σₐ Σ_b Σ_c A(j,a) B(i,b) C(k,c) S(a,b,c)    (`act3`);
-- permuting the legs reorders the sums (`∑-comm`) and the commutative factors.
-- This does not say that a spectrum F satisfies F (π S) = F S: S and π S are different objects, and
-- restriction never maps one to the other.  Invariance of F is a separate hypothesis, see
-- `Tensor.SymmetricSpectrum`.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.LegPermutation (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Tensor.Finite R using (Tensor; _≈ᵗ_; Maps; _∷_; []; act; Matrix; tail-at)
open import Tensor.Restriction R using (Restricts; restricts)

-- Legs brought to the front.
swap₀₁ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Tensor (d₂ ∷ d₁ ∷ d₃ ∷ [])
swap₀₁ t (j , i , k , tt) = t (i , j , k , tt)

rot : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Tensor (d₃ ∷ d₁ ∷ d₂ ∷ [])
rot t (k , i , j , tt) = t (i , j , k , tt)

swapMaps : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} → Maps (e₁ ∷ e₂ ∷ e₃ ∷ []) (d₁ ∷ d₂ ∷ d₃ ∷ []) → Maps (e₂ ∷ e₁ ∷ e₃ ∷ []) (d₂ ∷ d₁ ∷ d₃ ∷ [])
swapMaps (A ∷ B ∷ C ∷ []) = B ∷ A ∷ C ∷ []

rotMaps : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} → Maps (e₁ ∷ e₂ ∷ e₃ ∷ []) (d₁ ∷ d₂ ∷ d₃ ∷ []) → Maps (e₃ ∷ e₁ ∷ e₂ ∷ []) (d₃ ∷ d₁ ∷ d₂ ∷ [])
rotMaps (A ∷ B ∷ C ∷ []) = C ∷ A ∷ B ∷ []

-- The triple sum.
act3 : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} → Matrix e₁ d₁ → Matrix e₂ d₂ → Matrix e₃ d₃ → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) →
       Fin e₁ → Fin e₂ → Fin e₃ → Carrier
act3 {d₁ = d₁} {d₂} {d₃} A B C S j i k =
  sum {d₁} (λ a → sum {d₂} (λ b → sum {d₃} (λ c → A j a * (B i b * (C k c * S (a , b , c , tt))))))

act≈act3 : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} (A : Matrix e₁ d₁) (B : Matrix e₂ d₂) (C : Matrix e₃ d₃) (S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) j i k →
           act (A ∷ B ∷ C ∷ []) S (j , i , k , tt) ≈ act3 A B C S j i k
act≈act3 {d₁ = d₁} {d₂} {d₃} A B C S j i k = sum-cong-≋ {d₁} λ a → begin
  A j a * sum {d₂} (λ b → B i b * sum {d₃} (λ c → C k c * S (a , b , c , tt)))
    ≈⟨ *-congˡ (sum-cong-≋ {d₂} (λ b → *-distribˡ-sum {d₃} (B i b) _)) ⟩
  A j a * sum {d₂} (λ b → sum {d₃} (λ c → B i b * (C k c * S (a , b , c , tt))))
    ≈⟨ *-distribˡ-sum {d₂} (A j a) _ ⟩
  sum {d₂} (λ b → A j a * sum {d₃} (λ c → B i b * (C k c * S (a , b , c , tt))))
    ≈⟨ sum-cong-≋ {d₂} (λ b → *-distribˡ-sum {d₃} (A j a) _) ⟩
  sum {d₂} (λ b → sum {d₃} (λ c → A j a * (B i b * (C k c * S (a , b , c , tt))))) ∎

private
  swap-fac : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap-fac x y z = trans (sym (*-assoc x y z)) (trans (*-congʳ (*-comm x y)) (*-assoc y x z))

  rot-fac : ∀ a b c x → c * (a * (b * x)) ≈ a * (b * (c * x))
  rot-fac a b c x = begin
    c * (a * (b * x)) ≈⟨ swap-fac c a (b * x) ⟩
    a * (c * (b * x)) ≈⟨ *-congˡ (swap-fac c b x) ⟩
    a * (b * (c * x)) ∎

act3-swap : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} (A : Matrix e₁ d₁) (B : Matrix e₂ d₂) (C : Matrix e₃ d₃) (S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) j i k →
            act3 B A C (swap₀₁ S) i j k ≈ act3 A B C S j i k
act3-swap {d₁ = d₁} {d₂} {d₃} A B C S j i k = begin
  sum {d₂} (λ b → sum {d₁} (λ a → sum {d₃} (λ c → B i b * (A j a * (C k c * S (a , b , c , tt))))))
    ≈⟨ sym (∑-comm {d₁} {d₂} (λ a b → sum {d₃} (λ c → B i b * (A j a * (C k c * S (a , b , c , tt)))))) ⟩
  sum {d₁} (λ a → sum {d₂} (λ b → sum {d₃} (λ c → B i b * (A j a * (C k c * S (a , b , c , tt))))))
    ≈⟨ sum-cong-≋ {d₁} (λ a → sum-cong-≋ {d₂} (λ b → sum-cong-≋ {d₃} (λ c → swap-fac (B i b) (A j a) _))) ⟩
  act3 A B C S j i k ∎

act3-rot : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} (A : Matrix e₁ d₁) (B : Matrix e₂ d₂) (C : Matrix e₃ d₃) (S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) j i k →
           act3 C A B (rot S) k j i ≈ act3 A B C S j i k
act3-rot {d₁ = d₁} {d₂} {d₃} A B C S j i k = begin
  sum {d₃} (λ c → sum {d₁} (λ a → sum {d₂} (λ b → C k c * (A j a * (B i b * S (a , b , c , tt))))))
    ≈⟨ sym (∑-comm {d₁} {d₃} (λ a c → sum {d₂} (λ b → C k c * (A j a * (B i b * S (a , b , c , tt)))))) ⟩
  sum {d₁} (λ a → sum {d₃} (λ c → sum {d₂} (λ b → C k c * (A j a * (B i b * S (a , b , c , tt))))))
    ≈⟨ sum-cong-≋ {d₁} (λ a → sym (∑-comm {d₂} {d₃} (λ b c → C k c * (A j a * (B i b * S (a , b , c , tt)))))) ⟩
  sum {d₁} (λ a → sum {d₂} (λ b → sum {d₃} (λ c → C k c * (A j a * (B i b * S (a , b , c , tt))))))
    ≈⟨ sum-cong-≋ {d₁} (λ a → sum-cong-≋ {d₂} (λ b → sum-cong-≋ {d₃} (λ c → rot-fac (A j a) (B i b) (C k c) _))) ⟩
  act3 A B C S j i k ∎

-- The action commutes with the permutations.
act-swap : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} (As : Maps (e₁ ∷ e₂ ∷ e₃ ∷ []) (d₁ ∷ d₂ ∷ d₃ ∷ [])) (S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) →
           act (swapMaps As) (swap₀₁ S) ≈ᵗ swap₀₁ (act As S)
act-swap (A ∷ B ∷ C ∷ []) S (i , j , k , tt) =
  trans (act≈act3 B A C (swap₀₁ S) i j k) (trans (act3-swap A B C S j i k) (sym (act≈act3 A B C S j i k)))

act-rot : ∀ {e₁ e₂ e₃ d₁ d₂ d₃} (As : Maps (e₁ ∷ e₂ ∷ e₃ ∷ []) (d₁ ∷ d₂ ∷ d₃ ∷ [])) (S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) →
          act (rotMaps As) (rot S) ≈ᵗ rot (act As S)
act-rot (A ∷ B ∷ C ∷ []) S (k , j , i , tt) =
  trans (act≈act3 C A B (rot S) k j i) (trans (act3-rot A B C S j i k) (sym (act≈act3 A B C S j i k)))

-- Restriction is invariant under permuting the legs of both tensors.
restricts-swap : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {T : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
                 Restricts S T → Restricts (swap₀₁ S) (swap₀₁ T)
restricts-swap {S = S} (restricts As w) = restricts (swapMaps As) λ where
  (i , j , k , tt) → trans (act-swap As S (i , j , k , tt)) (w (j , i , k , tt))

restricts-rot : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {T : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
                Restricts S T → Restricts (rot S) (rot T)
restricts-rot {S = S} (restricts As w) = restricts (rotMaps As) λ where
  (k , i , j , tt) → trans (act-rot As S (k , i , j , tt)) (w (i , j , k , tt))

-- The converses: π is an involution (swap₀₁) or has order three (rot), definitionally.
restricts-swap⁻ : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {T : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
                  Restricts (swap₀₁ S) (swap₀₁ T) → Restricts S T
restricts-swap⁻ r = restricts-swap r

restricts-rot⁻ : ∀ {d₁ d₂ d₃ e₁ e₂ e₃} {S : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])} {T : Tensor (e₁ ∷ e₂ ∷ e₃ ∷ [])} →
                 Restricts (rot S) (rot T) → Restricts S T
restricts-rot⁻ r = restricts-rot (restricts-rot r)

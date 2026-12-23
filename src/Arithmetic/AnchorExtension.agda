{-# OPTIONS --safe --without-K #-}
-- Anchor coordinates: balancing maps and tensor restriction equivalence.
--
-- On an axis with active labels Fin n and one anchor (index 0 of Fin (suc n)):
--   E : Fin n → Fin (suc n)      E eⱼ = eⱼ − e₀   (columns sum to zero),
--   π : Fin (suc n) → Fin n      deletes the anchor coordinate.
-- Then  π E = I  (`π·E≋I`) and  E π v = v  for every vector v with Σv = 0
-- (`E-π-zero-sum`).  Taking the three-fold tensor product, E and π restrict a
-- table Y to its balanced extension and back:  Y ≼ EY ≼ Y  over any commutative
-- ring (`restricts-extension`, `restricts-deletion`).
-- Source: Tomov, Arithmetic tensor geometry and algebraic topology, Prop 2.1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.AnchorExtension {c ℓ} (CR : CommutativeRing c ℓ) where

open CommutativeRing CR hiding (zero)
private S = commutativeSemiring
open import Algebra.Properties.Ring ring using (-‿involutive; -1*x≈-x)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite S
  using (Matrix; _≋_; _·_; I; sum; sum-cong-≋; delta-left; *-distribˡ-sum; Maps; _∷_; []; idMaps; _⊙_; _≋ᵐ_; ≋ᵐ-refl; act; act-cong; _≈ᵗ_)
import Tensor.Finite S as TF
open import Tensor.Restriction S using (Restricts; restricts)
open import Tensor.Index using (Shape)

------------------------------------------------------------------------
-- One axis

E : ∀ {n} → Matrix (ℕ.suc n) n
E zero j = - 1#
E (suc i) j = I i j

π : ∀ {n} → Matrix n (ℕ.suc n)
π i zero = 0#
π i (suc j) = I i j

π·E≋I : ∀ {n} → (π {n} · E {n}) ≋ I {n}
π·E≋I i j = trans (+-cong (zeroˡ _) refl) (trans (+-identityˡ _) (delta-left i (λ l → I l j)))

-- Matrix–vector product.
apply : ∀ {m n} → Matrix m n → (Fin n → Carrier) → Fin m → Carrier
apply A v i = sum (λ j → A i j * v j)

-- (π v)ᵢ = v_{i+1}.
π-apply : ∀ {n} (v : Fin (ℕ.suc n) → Carrier) i → apply π v i ≈ v (suc i)
π-apply v i = trans (+-cong (zeroˡ _) refl) (trans (+-identityˡ _) (delta-left i (λ l → v (suc l))))

-- E π v = v when Σ v = 0.
E-π-zero-sum : ∀ {n} (v : Fin (ℕ.suc n) → Carrier) → sum v ≈ 0# → ∀ i → apply E (apply π v) i ≈ v i
E-π-zero-sum {n} v z zero = begin
  sum (λ k → (- 1#) * apply π v k)  ≈⟨ sym (*-distribˡ-sum {n} (- 1#) (apply π v)) ⟩
  (- 1#) * sum (apply π v)           ≈⟨ *-congˡ (sum-cong-≋ {n} (π-apply v)) ⟩
  (- 1#) * sum (λ k → v (suc k))     ≈⟨ -1*x≈-x _ ⟩
  - sum (λ k → v (suc k))            ≈⟨ -‿cong tz ⟩
  - (- v zero)                       ≈⟨ -‿involutive _ ⟩
  v zero ∎
  where
    -- v₀ + Σ tail = 0  gives  Σ tail = −v₀.
    tz : sum (λ k → v (suc k)) ≈ - v zero
    tz = begin
      sum (λ k → v (suc k))              ≈⟨ sym (+-identityˡ _) ⟩
      0# + sum (λ k → v (suc k))         ≈⟨ +-congʳ (sym (-‿inverseˡ (v zero))) ⟩
      (- v zero + v zero) + sum (λ k → v (suc k)) ≈⟨ +-assoc _ _ _ ⟩
      - v zero + (v zero + sum (λ k → v (suc k))) ≈⟨ +-congˡ z ⟩
      - v zero + 0#                      ≈⟨ +-identityʳ _ ⟩
      - v zero ∎
E-π-zero-sum v z (suc i) = trans (delta-left i (apply π v)) (π-apply v i)

------------------------------------------------------------------------
-- Three axes

Es : ∀ {a b d} → Maps (ℕ.suc a ∷ ℕ.suc b ∷ ℕ.suc d ∷ []) (a ∷ b ∷ d ∷ [])
Es = E ∷ E ∷ E ∷ []

πs : ∀ {a b d} → Maps (a ∷ b ∷ d ∷ []) (ℕ.suc a ∷ ℕ.suc b ∷ ℕ.suc d ∷ [])
πs = π ∷ π ∷ π ∷ []

πs⊙Es≋id : ∀ {a b d} → (πs {a} {b} {d} ⊙ Es) ≋ᵐ idMaps (a ∷ b ∷ d ∷ [])
πs⊙Es≋id = π·E≋I ∷ π·E≋I ∷ π·E≋I ∷ []

restricts-extension : ∀ {a b d} (Y : TF.Tensor (a ∷ b ∷ d ∷ [])) → Restricts Y (act Es Y)
restricts-extension Y = restricts Es (λ _ → refl)

restricts-deletion : ∀ {a b d} (Y : TF.Tensor (a ∷ b ∷ d ∷ [])) → Restricts (act Es Y) Y
restricts-deletion {a} {b} {d} Y = restricts πs λ i →
  trans (sym (TF.act-comp πs Es Y i)) (trans (act-cong πs⊙Es≋id (λ _ → refl) i) (TF.act-id (a ∷ b ∷ d ∷ []) Y i))

{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Lemma A.2(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.LevelRestriction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length; lookup; _∷_; [])
open import Data.Integer.Base as Z using (ℤ; +_)
import Data.Integer.Properties as IP
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite commutativeSemiring
open import Tensor.Decomposition (CommutativeRing.commutativeSemiring IP.+-*-commutativeRing)
  using ([]; _∷_) renaming (Pure to Weights)
open import Tensor.Restriction commutativeSemiring using (Restricts; restricts; witness)
open import Tensor.Product commutativeSemiring using (_++ᴹ_)
open import Arithmetic.CrossingRoute commutativeSemiring using (slices; lift-maps)
open import Arithmetic.CopyRestriction commutativeSemiring
  using (Family; []; _∷_; at; weighted-copy-restricts; stack; weigh; ⟨_⟩⊗_)
open import Polynomial.UnitNodeVanishing R using (Unit; Sep)
open import Arithmetic.UnitPowers R using (module At)
open import Arithmetic.EqualitySelector R using (extraction)
open import Arithmetic.VandermondeInverse R using (pw; N)
open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq)
open import Data.Fin.Properties using (toℕ<n)

private variable ds : Shape

total : Weights ds → Index ds → ℤ
total [] tt = + 0
total (w ∷ W) (i , x) = w i Z.+ total W x

keep : ℤ → ℤ → Carrier → Carrier
keep n z a with n IP.≟ z
... | yes _ = a
... | no _ = 0#

level : Weights ds → ℤ → Tensor ds → Tensor ds
level W n T x = keep n (total W x) (T x)

-- The bounds concern only nonzero entries. Individual leg weights may
-- be negative and the coefficient ring need not have decidable equality.
Bounded : ℕ → Weights ds → Tensor ds → Set ℓ
Bounded d W T = ∀ x → (T x ≈ 0#) ⊎ Σ (Fin d) (λ r → total W x E.≡ + toℕ r)

module Grid (xs : List Carrier) (sep : Sep xs) (units : ∀ i → Unit (lookup xs i)) where
  private
    d = length xs
    exp : Fin d → ℤ → Carrier
    exp j = At.signed (lookup xs j) (units j)

    diagonal : Weights ds → Family d ds ds
    diagonal [] = []
    diagonal (w ∷ W) = (λ j i l → exp j (w i) * I i l) ∷ diagonal W

    scale : (W : Weights ds) (T : Tensor ds) → ∀ j x →
      act (at (diagonal W) j) T x ≈ exp j (total W x) * T x
    scale [] T j tt = sym (*-identityˡ _)
    scale (_∷_ {a} w W) T j (i , x) = trans
      (sum-cong-≋ {a} (λ l → *-assoc (exp j (w i)) (I i l) (f l)))
      (trans (sym (*-distribˡ-sum {a} (exp j (w i)) (λ l → I i l * f l)))
        (trans (*-cong refl (delta-left i f))
          (trans (*-cong refl (scale W (tail-at T i) j x))
            (trans (sym (*-assoc _ _ _))
              (*-cong (sym (At.additive _ (units j) (w i) (total W x))) refl)))))
      where
      f : Fin a → Carrier
      f l = act (at (diagonal W) j) (tail-at T l) x

    match : ∀ a b t → kron a b * t ≈ keep (+ a) (+ b) t
    match a b t with (+ a) IP.≟ (+ b)
    ... | yes e rewrite IP.+-injective e = trans (*-cong (kron-refl b) refl) (*-identityˡ _)
    ... | no ne = trans (*-cong (kron-neq a b (λ e → ne (E.cong +_ e))) refl) (zeroˡ _)

    blank : ∀ n z a → a ≈ 0# → 0# ≈ keep n z a
    blank n z a e with n IP.≟ z
    ... | yes _ = sym e
    ... | no _ = refl

    Wt = N xs sep

    filter : ∀ (k : Fin d) z t →
      (t ≈ 0#) ⊎ Σ (Fin d) (λ r → z E.≡ + toℕ r) →
      sum (λ j → Wt k j * (exp j z * t)) ≈ keep (+ toℕ k) z t
    filter k z t (inj₁ e) = trans (sum-cong-≋ {d} (λ j →
      trans (*-cong refl (trans (*-cong refl e) (zeroʳ _))) (zeroʳ _)))
      (trans (sum-zero d) (blank (+ toℕ k) z t e))
    filter k ._ t (inj₂ (r , E.refl)) = trans
      (sum-cong-≋ {d} (λ j → sym (*-assoc (Wt k j) (pw (lookup xs j) (toℕ r)) t)))
      (trans (sym (*-distribʳ-sum {d} t (λ j → Wt k j * pw (lookup xs j) (toℕ r))))
        (trans (*-cong (extraction xs sep k (toℕ r) (toℕ<n r)) refl)
          (match (toℕ k) (toℕ r) t)))

  local : ∀ {a ds} (W : Weights (a ∷ ds)) (T : Tensor (a ∷ ds)) →
    Bounded d W T → (k : Fin d) →
    act (stack (weigh (Wt k) (diagonal W))) (⟨ d ⟩⊗ T) ≈ᵗ level W (+ toℕ k) T
  local (w ∷ W) T h k x = trans
    (witness (weighted-copy-restricts (Wt k) (diagonal (w ∷ W)) T) x)
    (trans (sum-cong-≋ {d} (λ j → *-cong refl (scale (w ∷ W) T j x)))
      (filter k _ _ (h x)))

  -- Order the legs as spectators followed by the participating subset.
  -- All spectator slices use the very same interpolation maps.
  restrict-level : ∀ {a ds} ss (W : Weights (a ∷ ds)) (T : Index ss → Tensor (a ∷ ds)) →
    (∀ y → Bounded d W (T y)) → (k : Fin d) →
    Restricts (slices ss (λ y → ⟨ d ⟩⊗ T y))
              (slices ss (λ y → level W (+ toℕ k) (T y)))
  restrict-level ss W T h k = restricts (idMaps ss ++ᴹ M)
    (lift-maps ss M (λ y → ⟨ d ⟩⊗ T y) (λ y → level W (+ toℕ k) (T y))
      (λ y → local W (T y) (h y) k))
    where M = stack (weigh (Wt k) (diagonal W))

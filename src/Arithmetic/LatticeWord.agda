{-# OPTIONS --safe --without-K #-}
-- A balanced lattice word is the word ρ_t of a standard tableau of rectangular shape.
--
-- For a word w over the letters 0, …, a−1 let `pre r w j` be the number of letters r among the first j letters of w.
--   * `Lattice w`:     every prefix of w contains at least as many letters r as letters r′, whenever r < r′;
--   * `Balanced k w`:  every letter occurs k times in w.
--
-- Theorem (`tableau`, `rho-tableau`). Let w have length k·a. If w is a balanced lattice word, then w = ρ_t for a
-- standard tableau t of shape a × k. Its box in column c and row r holds the position of the c-th occurrence of r
-- (counted from 0).
-- Proof. Send the position e to the box in row w(e) and column `pre (w e) w e`. Two positions with the same box carry
-- the same letter r and have the same number of letters r before them, so they are equal; an injective self-map
-- of a finite set is a bijection, and t is its inverse. In a row the occurrences of r are listed in increasing
-- order. In a column let e, e′ be the c-th occurrences of r < r′. If e′ < e, the prefix ending at e′ contains c+1 letters
-- r′ and at most c letters r, against the lattice condition.
-- References: W. Fulton, Young Tableaux, §5.3 (Yamanouchi words); G. D. James, LNM 682, §8.
module Arithmetic.LatticeWord where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<; _<_)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-injective; toℕ-fromℕ<; <-cmp; <-irrefl)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (tabulate-cong; tabulate∘lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Finite.Injection using (injective-surjective)
open import Tensor.WordBasis using (Word; Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using (rect; rowword; box; lookup-rowword; rho)
open import Arithmetic.SpechtStandard using (StdTab; tab; box-col-injective)

------------------------------------------------------------------------
-- Letters in a prefix

-- 1 if c = r, otherwise 0.
letter : ∀ {a} → Fin a → Fin a → ℕ
letter c r with c ≟ r
... | yes _ = 1
... | no  _ = 0

letter-same : ∀ {a} (r : Fin a) → letter r r ≡ 1
letter-same r with r ≟ r
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

pre : ∀ {a n} → Fin a → Vec (Fin a) n → ℕ → ℕ
pre r [] j = 0
pre r (c ∷ w) zero = 0
pre r (c ∷ w) (suc j) = letter c r + pre r w j

pre-zero : ∀ {a n} (r : Fin a) (w : Vec (Fin a) n) → pre r w 0 ≡ 0
pre-zero r [] = refl
pre-zero r (c ∷ w) = refl

pre-mono : ∀ {a n} (r : Fin a) (w : Vec (Fin a) n) {i j} → i ℕ.≤ j → pre r w i ℕ.≤ pre r w j
pre-mono r [] _ = ℕ.z≤n
pre-mono r (c ∷ w) ℕ.z≤n = ℕ.z≤n
pre-mono r (c ∷ w) (ℕ.s≤s i≤j) = NP.+-monoʳ-≤ (letter c r) (pre-mono r w i≤j)

pre-step : ∀ {a n} (r : Fin a) (w : Vec (Fin a) n) (e : Fin n) →
  pre r w (suc (toℕ e)) ≡ letter (lookup w e) r + pre r w (toℕ e)
pre-step r (c ∷ w) zero = cong (letter c r +_) (pre-zero r w)
pre-step r (c ∷ w) (suc e) = trans (cong (letter c r +_) (pre-step r w e)) (swap (letter c r) (letter (lookup w e) r) (pre r w (toℕ e)))
  where
  swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
  swap x y z = trans (sym (NP.+-assoc x y z)) (trans (cong (_+ z) (NP.+-comm x y)) (NP.+-assoc y x z))

-- The prefix ending at a letter r has one more r than the prefix before it.
pre-at : ∀ {a n} {r : Fin a} (w : Vec (Fin a) n) (e : Fin n) → lookup w e ≡ r → pre r w (suc (toℕ e)) ≡ suc (pre r w (toℕ e))
pre-at w e refl = trans (pre-step _ w e) (cong (_+ pre (lookup w e) w (toℕ e)) (letter-same (lookup w e)))

Lattice : ∀ {a n} → Vec (Fin a) n → Set
Lattice {a} w = ∀ (r r′ : Fin a) → r < r′ → ∀ j → pre r′ w j ℕ.≤ pre r w j

Balanced : ∀ {a n} → ℕ → Vec (Fin a) n → Set
Balanced {a} {n} k w = ∀ (r : Fin a) → pre r w n ≡ k

------------------------------------------------------------------------
-- The standard tableau of a balanced lattice word

module _ (a k : ℕ) (w : Word a (size (rect a k))) (balanced : Balanced k w) (lattice : Lattice w) where
  private
    d = size (rect a k)

    before : Fin d → ℕ
    before e = pre (lookup w e) w (toℕ e)

    before<k : ∀ e → before e ℕ.< k
    before<k e = subst₂ ℕ._≤_ (pre-at w e refl) (balanced (lookup w e)) (pre-mono (lookup w e) w (toℕ<n e))

    box′ : Fin k → Fin a → Fin d
    box′ = box {a} {k}

    -- The box of a position.
    place : Fin d → Fin d
    place e = box′ (fromℕ< (before<k e)) (lookup w e)

    -- A position in row r and column c is the c-th occurrence of r.
    place-row : ∀ {e c r} → place e ≡ box′ c r → lookup w e ≡ r
    place-row {e} {c} {r} q = trans (sym (lookup-rowword {a} {k} _ (lookup w e))) (trans (cong (lookup (rowword a k)) q) (lookup-rowword {a} {k} c r))

    place-col : ∀ {e c r} → place e ≡ box′ c r → pre r w (toℕ e) ≡ toℕ c
    place-col {e} q = trans (cong (λ s → pre s w (toℕ e)) (sym (place-row q)))
      (trans (sym (toℕ-fromℕ< (before<k e))) (cong toℕ (box-col-injective {a} {k} q)))

    -- An earlier position with the same letter has fewer occurrences before it.
    later : ∀ r (e e′ : Fin d) → lookup w e ≡ r → e < e′ → pre r w (toℕ e) ℕ.< pre r w (toℕ e′)
    later r e e′ we e<e′ = subst (ℕ._≤ pre r w (toℕ e′)) (pre-at w e we) (pre-mono r w e<e′)

    place-injective : ∀ e e′ → place e ≡ place e′ → e ≡ e′
    place-injective e e′ q with <-cmp e e′
    ... | tri≈ _ same _ = same
    ... | tri< e<e′ _ _ = ⊥-elim (NP.<-irrefl (trans (place-col {e} q) (toℕ-fromℕ< (before<k e′))) (later (lookup w e′) e e′ (place-row {e} q) e<e′))
    ... | tri> _ _ e′<e = ⊥-elim (NP.<-irrefl (sym (trans (place-col {e} q) (toℕ-fromℕ< (before<k e′)))) (later (lookup w e′) e′ e refl e′<e))

    onto : ∀ b → Σ (Fin d) (λ e → place e ≡ b)
    onto = injective-surjective place (λ {e} {e′} → place-injective e e′)

    filling : Perm d
    filling = record { π = λ b → proj₁ (onto b) ; π⁻¹ = place
      ; π⁻¹π = λ b → proj₂ (onto b) ; ππ⁻¹ = λ e → place-injective _ _ (proj₂ (onto (place e))) }

    at-row : ∀ c r → lookup w (Perm.π filling (box′ c r)) ≡ r
    at-row c r = place-row (proj₂ (onto (box′ c r)))

    at-col : ∀ c r → pre r w (toℕ (Perm.π filling (box′ c r))) ≡ toℕ c
    at-col c r = place-col (proj₂ (onto (box′ c r)))

    rows : ∀ (r : Fin a) (c c′ : Fin k) → c < c′ → Perm.π filling (box′ c r) < Perm.π filling (box′ c′ r)
    rows r c c′ c<c′ = NP.≰⇒> λ e′≤e → NP.<⇒≱ c<c′ (subst₂ ℕ._≤_ (at-col c′ r) (at-col c r) (pre-mono r w e′≤e))

    columns : ∀ (c : Fin k) (r r′ : Fin a) → r < r′ → Perm.π filling (box′ c r) < Perm.π filling (box′ c r′)
    columns c r r′ r<r′ with <-cmp (Perm.π filling (box′ c r)) (Perm.π filling (box′ c r′))
    ... | tri< e<e′ _ _ = e<e′
    ... | tri≈ _ same _ = ⊥-elim (<-irrefl (trans (sym (at-row c r)) (trans (cong (lookup w) same) (at-row c r′))) r<r′)
    ... | tri> _ _ e′<e = ⊥-elim (NP.<-irrefl refl
      (subst₂ ℕ._≤_ (trans (pre-at w _ (at-row c r′)) (cong suc (at-col c r′))) (at-col c r)
        (NP.≤-trans (lattice r r′ r<r′ _) (pre-mono r w e′<e))))

  tableau : StdTab a k
  tableau = record { tab = filling ; col-inc = columns ; row-inc = rows }

  rho-tableau : rho a k (tab tableau) ≡ w
  rho-tableau = trans (tabulate-cong (λ e → lookup-rowword {a} {k} _ (lookup w e))) (tabulate∘lookup w)

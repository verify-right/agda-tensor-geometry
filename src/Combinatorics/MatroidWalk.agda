{-# OPTIONS --safe --without-K #-}
-- Alternating walks and the swap chain they define.
--
-- A walk `w 0, w 1, …, w (pos2 m)` alternates between outside points (even positions) and
-- points of I (odd positions).  Pairs (w (2i+1), w (2i+2)) are swapped in order, after
-- adding w 0.  `walk-chain` states that the result is independent in N, provided
--   (a) I − w(2i+1) + w(2i+2) is independent,
--   (b) I − w(2j+1) + w(2i+2) is dependent for j < i,
--   (d) I + w(2i+2) is dependent,
-- and the walk has distinct vertices.  The result is I with the walk vertices toggled.
module Combinatorics.MatroidWalk where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; <-trans; <-irrefl; suc-injective)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.FinSet
open import Combinatorics.Matroid
open import Combinatorics.MatroidChain

pos2 : ℕ → ℕ
pos2 zero = zero
pos2 (suc j) = suc (suc (pos2 j))

par : ℕ → Bool
par zero = false
par (suc i) = not (par i)

par-even : ∀ j → par (pos2 j) ≡ false
par-even zero = refl
par-even (suc j) = subst (λ b → not (not b) ≡ false) (sym (par-even j)) refl

par-odd : ∀ j → par (suc (pos2 j)) ≡ true
par-odd j = cong not (par-even j)

-- A position is even or odd.
par-split : ∀ i → (Σ ℕ λ j → i ≡ pos2 j) ⊎ (Σ ℕ λ j → i ≡ suc (pos2 j))
par-split zero = inj₁ (zero , refl)
par-split (suc i) with par-split i
... | inj₁ (j , e) = inj₂ (j , cong suc e)
... | inj₂ (j , e) = inj₁ (suc j , cong suc e)

pos2-≤ : ∀ {j m} → j ≤ m → pos2 j ≤ pos2 m
pos2-≤ z≤n = z≤n
pos2-≤ (s≤s h) = s≤s (s≤s (pos2-≤ h))

-- Even positions are strictly increasing (needed to bound indices): suc (pos2 j) ≤ pos2 m for j < m.
pos2-< : ∀ {j m} → j < m → suc (suc (pos2 j)) ≤ pos2 m
pos2-< {j} {suc m} (s≤s h) = s≤s (s≤s (pos2-≤ h))

pos2-inj : ∀ {i j} → pos2 i ≡ pos2 j → i ≡ j
pos2-inj {zero} {zero} _ = refl
pos2-inj {suc i} {suc j} e = cong suc (pos2-inj (suc-injective (suc-injective e)))

odd-lt : ∀ j m → suc (pos2 j) ≤ pos2 m → j < m
odd-lt j zero ()
odd-lt zero (suc m) _ = s≤s z≤n
odd-lt (suc j) (suc m) (s≤s (s≤s h)) = s≤s (odd-lt j m h)

even-le : ∀ j m → pos2 j ≤ pos2 m → j ≤ m
even-le zero m _ = z≤n
even-le (suc j) zero ()
even-le (suc j) (suc m) (s≤s (s≤s h)) = s≤s (even-le j m h)

-- x occurs among w 0 … w (pos2 m).
Pos : ∀ {n} → (ℕ → Fin n) → ℕ → Fin n → Set
Pos w m x = Σ ℕ λ i → i ≤ pos2 m × x ≡ w i

record WalkData {n : ℕ} (N : Matroid n) (I : Mask n) (w : ℕ → Fin n) (m : ℕ) : Set where
  open Matroid N
  field
    hI : Ind I
    src : Ind (add I (w 0))
    parity : ∀ i → i ≤ pos2 m → I (w i) ≡ par i
    inj : ∀ a b → a ≤ pos2 m → b ≤ pos2 m → w a ≡ w b → a ≡ b
    a : ∀ i → i < m → Ind (swap I (w (suc (pos2 i))) (w (suc (suc (pos2 i)))))
    nd : ∀ i → i < m → ¬ Ind (add I (w (suc (suc (pos2 i)))))
    b : ∀ i j → i < m → j < i → ¬ Ind (swap I (w (suc (pos2 j))) (w (suc (suc (pos2 i)))))

module WalkChain {n : ℕ} (N : Matroid n) (I : Mask n) (w : ℕ → Fin n) (m : ℕ) (D : WalkData N I w m) where
  open Matroid N
  open WalkData D

  y z : ℕ → Fin n
  y j = w (suc (pos2 j))
  z j = w (suc (suc (pos2 j)))

  le2 : ∀ {j} → j < m → suc (pos2 j) ≤ pos2 m
  le2 jm = ≤-trans (n≤1+n _) (pos2-< jm)

  le3 : ∀ {j} → j < m → suc (suc (pos2 j)) ≤ pos2 m
  le3 = pos2-<

  Bsrc' : ∀ x → add I (w 0) x ≡ true → I x ≡ true ⊎ x ≡ w 0
  Bsrc' x p with add-in I (w 0) x p
  ... | inj₁ q = inj₂ q
  ... | inj₂ q = inj₁ q

  CD : ChainData N I (add I (w 0)) (w 0) y z m
  CD = record
    { hI = hI ; hB = src ; IB = add-⊆ I (w 0)
    ; Bsrc = Bsrc'
    ; eI = parity 0 z≤n ; eB = add-self I (w 0)
    ; yI = λ i im → trans (parity (suc (pos2 i)) (le2 im)) (par-odd i)
    ; zI = λ i im → trans (parity (suc (suc (pos2 i))) (le3 im)) (par-even (suc i))
    ; ze = λ i im e → zne (inj _ _ (le3 im) z≤n e)
    ; zd = λ i j im jm e → <-irrefl (sym (pos2-inj (suc-injective (suc-injective (inj _ _ (le3 im) (le3 (<-trans jm im)) e))))) jm
    ; yd = λ i j im jm e → <-irrefl (sym (pos2-inj (suc-injective (inj _ _ (le2 im) (le2 (<-trans jm im)) e)))) jm
    ; a = a ; nd = nd ; b = b }
    where zne : ∀ {i} → ¬ (suc (suc (pos2 i)) ≡ 0)
          zne ()
  open Chain N I (add I (w 0)) (w 0) y z m CD public using (J; final; J-char; J-char⁻)

  -- The result toggles exactly the walk vertices.
  Toggle : Fin n → Set
  Toggle x = (I x ≡ true × ¬ Pos w m x) ⊎ (I x ≡ false × Pos w m x)

  odd-idx : ∀ x → I x ≡ true → Pos w m x → Idx m y x
  odd-idx x ix (i , ik , e) with par-split i
  ... | inj₁ (j , refl) = ⊥-elim (false≢true (trans (sym (par-even j)) (trans (sym (parity (pos2 j) ik)) (trans (cong I (sym e)) ix))))
  ... | inj₂ (j , refl) = j , odd-lt j m ik , e

  even-idx : ∀ x → I x ≡ false → Pos w m x → x ≡ w 0 ⊎ Idx m z x
  even-idx x ix (i , ik , e) with par-split i
  ... | inj₁ (zero , refl) = inj₁ e
  ... | inj₁ (suc j , refl) = inj₂ (j , even-lt j (pos2-≤⁻ ik) , e)
    where even-lt : ∀ j → suc j ≤ m → j < m
          even-lt j h = h
          pos2-≤⁻ : pos2 (suc j) ≤ pos2 m → suc j ≤ m
          pos2-≤⁻ = even-le (suc j) m
  ... | inj₂ (j , refl) = ⊥-elim (false≢true (trans (sym ix) (trans (cong I e) (trans (parity (suc (pos2 j)) ik) (par-odd j)))))

  Pos-of : ∀ x → (x ≡ w 0 ⊎ Idx m z x) ⊎ Idx m y x → Pos w m x
  Pos-of x (inj₁ (inj₁ e)) = 0 , z≤n , e
  Pos-of x (inj₁ (inj₂ (j , jm , e))) = suc (suc (pos2 j)) , le3 jm , e
  Pos-of x (inj₂ (j , jm , e)) = suc (pos2 j) , le2 jm , e

  Jtoggle : ∀ x → J m x ≡ true → Toggle x
  Jtoggle x p with J-char x p
  ... | inj₁ (ix , nidx) = inj₁ (ix , λ ps → nidx (odd-idx x ix ps))
  ... | inj₂ (inj₁ e) = inj₂ (subst (λ v → I v ≡ false) (sym e) (parity 0 z≤n) , Pos-of x (inj₁ (inj₁ e)))
  ... | inj₂ (inj₂ (j , jm , e)) = inj₂ (subst (λ v → I v ≡ false) (sym e) (zI-of j jm) , Pos-of x (inj₁ (inj₂ (j , jm , e))))
    where zI-of : ∀ j → j < m → I (z j) ≡ false
          zI-of j jm = trans (parity (suc (suc (pos2 j))) (le3 jm)) (par-even (suc j))

  Jtoggle⁻ : ∀ x → Toggle x → J m x ≡ true
  Jtoggle⁻ x (inj₁ (ix , nps)) = J-char⁻ x (inj₁ (ix , λ idx → nps (Pos-of x (inj₂ idx))))
  Jtoggle⁻ x (inj₂ (ix , ps)) = J-char⁻ x (inj₂ (even-idx x ix ps))

  cnt-final : cnt (J m) ≡ suc (cnt I)
  cnt-final = trans (proj₂ final) (cnt-add I (w 0) (parity 0 z≤n))

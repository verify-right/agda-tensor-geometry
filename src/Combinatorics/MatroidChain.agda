{-# OPTIONS --safe --without-K #-}
-- Unique-perfect-matching lemma for a chain of swaps (Schrijver, Combinatorial Optimization,
-- Cor. 39.12a, in the form used for shortest augmenting paths, Thm 41.2).
--
-- Data: independent sets I ⊆ B = I + e, points y i ∈ I and z i ∉ I (i < m) such that
--   (a) I − y i + z i is independent,
--   (b) I − y j + z i is dependent for j < i   (no shortcuts),
--   (d) I + z i is dependent.
-- Conclusion: J m = B − {y i} + {z i} is independent and has the size of B.
--
-- The proof walks through J 0 = B, J (i+1) = J i − y i + z i and applies `Matroid.step`.
module Combinatorics.MatroidChain where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s)
open import Data.Nat.Properties using (m<1+n⇒m<n∨m≡n; ≤-refl; ≤-trans; m≤n⇒m≤1+n; n≤1+n)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Combinatorics.FinSet
open import Combinatorics.Matroid

-- x = f j for some j < k.
Idx : ∀ {n} → ℕ → (ℕ → Fin n) → Fin n → Set
Idx k f x = Σ ℕ λ j → j < k × x ≡ f j

record ChainData {n : ℕ} (M : Matroid n) (I B : Mask n) (e : Fin n) (y z : ℕ → Fin n) (m : ℕ) : Set where
  open Matroid M
  field
    hI : Ind I
    hB : Ind B
    IB : I ⊆ B
    Bsrc : ∀ x → B x ≡ true → I x ≡ true ⊎ x ≡ e
    eI : I e ≡ false
    eB : B e ≡ true
    yI : ∀ i → i < m → I (y i) ≡ true
    zI : ∀ i → i < m → I (z i) ≡ false
    ze : ∀ i → i < m → ¬ (z i ≡ e)
    zd : ∀ i j → i < m → j < i → ¬ (z i ≡ z j)
    yd : ∀ i j → i < m → j < i → ¬ (y i ≡ y j)
    a : ∀ i → i < m → Ind (swap I (y i) (z i))
    nd : ∀ i → i < m → ¬ Ind (add I (z i))
    b : ∀ i j → i < m → j < i → ¬ Ind (swap I (y j) (z i))

module Chain {n : ℕ} (M : Matroid n) (I B : Mask n) (e : Fin n) (y z : ℕ → Fin n) (m : ℕ)
             (D : ChainData M I B e y z m) where
  open Matroid M
  open ChainData D
  open Exchange M

  J V : ℕ → Mask n
  J zero = B
  J (suc k) = swap (J k) (y k) (z k)
  V zero = I
  V (suc k) = rem (V k) (y k)

  record Inv (k : ℕ) : Set where
    field
      indJ : Ind (J k)
      VI : V k ⊆ I
      VJ : V k ⊆ J k
      I4 : ∀ x → I x ≡ true → V k x ≡ false → Idx k y x
      I5 : ∀ x → J k x ≡ true → V k x ≡ true ⊎ (x ≡ e ⊎ Idx k z x)
      cntJ : cnt (J k) ≡ cnt B
      I9 : ∀ j → j < k → V k (y j) ≡ false
      Je : J k e ≡ true
      Jz : ∀ j → j < k → J k (z j) ≡ true
  open Inv

  I5₀ : ∀ x → J 0 x ≡ true → V 0 x ≡ true ⊎ (x ≡ e ⊎ Idx 0 z x)
  I5₀ x p with Bsrc x p
  ... | inj₁ q = inj₁ q
  ... | inj₂ q = inj₂ (inj₁ q)

  base : Inv 0
  base = record
    { indJ = hB ; VI = λ x p → p ; VJ = IB
    ; I4 = λ x ix vx → ⊥-elim (false≢true (trans (sym vx) ix))
    ; I5 = I5₀
    ; cntJ = refl ; I9 = λ j () ; Je = eB ; Jz = λ j () }

  yk∈V : ∀ k → k < m → Inv k → V k (y k) ≡ true
  yk∈V k km s = go (V k (y k)) refl
    where
    go : ∀ c → V k (y k) ≡ c → V k (y k) ≡ true
    go true p = p
    go false p with I4 s (y k) (yI k km) p
    ... | j , jk , e' = ⊥-elim (yd k j km jk e')

  zk∉J : ∀ k → k < m → Inv k → J k (z k) ≡ false
  zk∉J k km s = go (J k (z k)) refl
    where
    go : ∀ c → J k (z k) ≡ c → J k (z k) ≡ false
    go false p = p
    go true p with I5 s (z k) p
    ... | inj₁ v = ⊥-elim (false≢true (trans (sym (zI k km)) (VI s (z k) v)))
    ... | inj₂ (inj₁ q) = ⊥-elim (ze k km q)
    ... | inj₂ (inj₂ (j , jk , q)) = ⊥-elim (zd k j km jk q)

  y≢z : ∀ i j → i < m → j < m → ¬ (y i ≡ z j)
  y≢z i j im jm q = false≢true (trans (sym (zI j jm)) (trans (cong I (sym q)) (yI i im)))
  stepInv : ∀ k → k < m → Inv k → Inv (suc k)
  stepInv k km s = record
    { indJ = indJ' ; VI = VI' ; VJ = VJ' ; I4 = I4' ; I5 = I5' ; cntJ = cntJ'
    ; I9 = I9' ; Je = Je' ; Jz = Jz' }
    where
    yk : V k (y k) ≡ true
    yk = yk∈V k km s
    zk : J k (z k) ≡ false
    zk = zk∉J k km s
    b' : ∀ y' → I y' ≡ true → V k y' ≡ false → ¬ Ind (swap I y' (z k))
    b' y' iy' vy' with I4 s y' iy' vy'
    ... | j , jk , refl = b k j km jk
    indJ' : Ind (J (suc k))
    indJ' = step hI (indJ s) (VI s) (VJ s) yk (zI k km) zk (nd k km) (a k km) b'
    VI' : V (suc k) ⊆ I
    VI' x p = VI s x (rem-⊆ (V k) (y k) x p)
    VJ' : V (suc k) ⊆ J (suc k)
    VJ' x p with rem-in (V k) (y k) x p
    ... | ne , q = swap-in⁻ (J k) (y k) (z k) (inj₂ (ne , VJ s x q))
    I4' : ∀ x → I x ≡ true → V (suc k) x ≡ false → Idx (suc k) y x
    I4' x ix vx with eq? x (y k)
    ... | inj₁ e' = k , ≤-refl , e'
    ... | inj₂ ne with I4 s x ix (trans (sym (rem-other (V k) (y k) ne)) vx)
    ...   | j , jk , e' = j , m≤n⇒m≤1+n jk , e'
    I5' : ∀ x → J (suc k) x ≡ true → V (suc k) x ≡ true ⊎ (x ≡ e ⊎ Idx (suc k) z x)
    I5' x p with swap-in (J k) (y k) (z k) x p
    ... | inj₁ e' = inj₂ (inj₂ (k , ≤-refl , e'))
    ... | inj₂ (ne , q) with I5 s x q
    ...   | inj₁ v = inj₁ (rem-in⁻ (V k) (y k) ne v)
    ...   | inj₂ (inj₁ e') = inj₂ (inj₁ e')
    ...   | inj₂ (inj₂ (j , jk , e')) = inj₂ (inj₂ (j , m≤n⇒m≤1+n jk , e'))
    cntJ' : cnt (J (suc k)) ≡ cnt B
    cntJ' = trans (cnt-swap (J k) (y k) (z k) (VJ s (y k) yk) zk) (cntJ s)
    I9' : ∀ j → j < suc k → V (suc k) (y j) ≡ false
    I9' j jk with m<1+n⇒m<n∨m≡n jk
    ... | inj₂ refl = rem-self (V k) (y j)
    ... | inj₁ lt = go (V (suc k) (y j)) refl
      where
      go : ∀ c → V (suc k) (y j) ≡ c → V (suc k) (y j) ≡ false
      go false q = q
      go true q = ⊥-elim (false≢true (trans (sym (I9 s j lt)) (rem-⊆ (V k) (y k) (y j) q)))
    Je' : J (suc k) e ≡ true
    Je' = swap-in⁻ (J k) (y k) (z k) (inj₂ (ne , Je s))
      where ne : ¬ (e ≡ y k)
            ne q = false≢true (trans (sym eI) (trans (cong I q) (yI k km)))
    Jz' : ∀ j → j < suc k → J (suc k) (z j) ≡ true
    Jz' j jk with m<1+n⇒m<n∨m≡n jk
    ... | inj₂ refl = swap-self (J k) (y k) (z k)
    ... | inj₁ lt = swap-in⁻ (J k) (y k) (z k) (inj₂ (ne , Jz s j lt))
      where ne : ¬ (z j ≡ y k)
            ne q = y≢z k j km (≤-trans lt (≤-trans (n≤1+n k) km)) (sym q)

  inv : ∀ k → k ≤ m → Inv k
  inv zero _ = base
  inv (suc k) km = stepInv k km (inv k (m≤n⇒m≤1+n' km))
    where m≤n⇒m≤1+n' : suc k ≤ m → k ≤ m
          m≤n⇒m≤1+n' h = ≤-trans (n≤1+n k) h

  -- Conclusion.
  final : Ind (J m) × cnt (J m) ≡ cnt B
  final = indJ (inv m ≤-refl) , cntJ (inv m ≤-refl)

  -- Membership in J m.
  J-char : ∀ x → J m x ≡ true
         → (I x ≡ true × ¬ Idx m y x) ⊎ (x ≡ e ⊎ Idx m z x)
  J-char x p with I5 (inv m ≤-refl) x p
  ... | inj₂ r = inj₂ r
  ... | inj₁ v = inj₁ (VI (inv m ≤-refl) x v , λ { (j , jm , q) → false≢true (trans (sym (I9 (inv m ≤-refl) j jm)) (subst (λ w → V m w ≡ true) q v)) })

  J-char⁻ : ∀ x → (I x ≡ true × ¬ Idx m y x) ⊎ (x ≡ e ⊎ Idx m z x) → J m x ≡ true
  J-char⁻ x (inj₁ (ix , nidx)) = VJ s x (go (V m x) refl)
    where
    s = inv m ≤-refl
    go : ∀ c → V m x ≡ c → V m x ≡ true
    go true q = q
    go false q = ⊥-elim (nidx (I4 s x ix q))
  J-char⁻ x (inj₂ (inj₁ refl)) = Je (inv m ≤-refl)
  J-char⁻ x (inj₂ (inj₂ (j , jm , refl))) = Jz (inv m ≤-refl) j jm

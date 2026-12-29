{-# OPTIONS --safe --without-K #-}
-- Type counts of tuples over a finite support, and their marginals.
--
-- Let φ : Fin s → D be an injective enumeration of a support Φ ⊆ D, where D has decidable equality. For a tuple
-- ts = (t₁, …, t_n) of elements of D, the type of ts is the count vector cntT j ts = #{i | tᵢ = φ j}.
--   * `counts-sum`: if every tᵢ lies in Φ, then Σ_j cntT j ts = n;
--   * `marginal-count`: for any π : D → Fin a and tᵢ ∈ Φ, the letter counts of the word (π t₁, …, π t_n) are
--       cnt b (π ts) = Σ_j cntT j ts · [π(φ j) = b]
--     so they depend on the type of ts only (the marginal of the type);
--   * `class`, `class-eq`: the type of ts is coded by a number below (n+1)^s, and a number q below (n+1)^s determines the type.
-- Source: type classes of sequences, I. Csiszár and J. Körner, Information Theory (2nd ed., 2011), Ch. 2.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.SupportTypeCounts {D : Set} (_≟D_ : DecidableEquality D) {s : ℕ} (φ : Fin s → D)
  (φ-inj : ∀ {i j} → φ i ≡ φ j → i ≡ j) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s; _^_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (toℕ; fromℕ<) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_; toℕ-injective; toℕ-fromℕ<; toℕ<n)
open import Data.Vec.Base using (Vec; []; _∷_; map; toList; tabulate; lookup)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.List.Base using (List)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; sym; trans; cong; cong₂; subst)
open import Function.Base using (_∘_)
open import Arithmetic.MixedRadixGraph using (sum; sum-cong; sum-add; sum-zero; δ; δ-sum)
open import Arithmetic.TypeClassWords using (cnt)
open import Word.Basis using (wix; wenum; wenum-wix)

eqD : D → D → ℕ
eqD t t′ = if ⌊ t ≟D t′ ⌋ then 1 else 0

eqD-yes : ∀ {t t′} → t ≡ t′ → eqD t t′ ≡ 1
eqD-yes {t} {t′} e with t ≟D t′
... | yes _ = refl
... | no ne = ⊥-elim (ne e)

eqD-no : ∀ {t t′} → t ≢ t′ → eqD t t′ ≡ 0
eqD-no {t} {t′} ne with t ≟D t′
... | yes e = ⊥-elim (ne e)
... | no _ = refl

-- Sum over the support, concentrated at one point: Σ_j [φ j₀ = φ j] · f j = f j₀.
pick : ∀ j₀ (f : Fin s → ℕ) → sum (λ j → eqD (φ j₀) (φ j) * f j) ≡ f j₀
pick j₀ f = trans (sum-cong pt) (δ-sum j₀ (f j₀))
  where
  pt : ∀ j → eqD (φ j₀) (φ j) * f j ≡ δ j j₀ (f j₀)
  pt j with j ≟ j₀
  ... | yes e = trans (cong₂ _*_ (eqD-yes (cong φ (sym e))) (cong f e)) (N.+-identityʳ _)
  ... | no ne = trans (cong (_* f j) (eqD-no (λ h → ne (sym (φ-inj h))))) refl

-- Occurrences of φ j in a tuple.
cntT : ∀ {n} → Fin s → Vec D n → ℕ
cntT j [] = 0
cntT j (t ∷ ts) = eqD t (φ j) + cntT j ts

InΦ : D → Set
InΦ t = ∃ λ j → φ j ≡ t

pick₁ : ∀ {t} j₀ → φ j₀ ≡ t → sum (λ j → eqD t (φ j)) ≡ 1
pick₁ {t} j₀ refl = trans (sum-cong {f = λ j → eqD (φ j₀) (φ j)} {g = λ j → eqD (φ j₀) (φ j) * 1} (λ j → sym (N.*-identityʳ _))) (pick j₀ (λ _ → 1))

counts-sum : ∀ {n} (ts : Vec D n) → All InΦ ts → sum (λ j → cntT j ts) ≡ n
counts-sum [] [] = sum-zero {s} {λ j → 0} (λ j → refl)
counts-sum (t ∷ ts) ((j₀ , e) ∷ h) = trans (sum-add (λ j → eqD t (φ j)) (λ j → cntT j ts))
  (cong₂ _+_ (pick₁ j₀ e) (counts-sum ts h))

eqF : ∀ {a} → Fin a → Fin a → ℕ
eqF x y = if ⌊ x ≟ y ⌋ then 1 else 0

-- The letter counts of a projected tuple are the marginal of its type.
marginal-count : ∀ {a} (π : D → Fin a) (b : Fin a) {n} (ts : Vec D n) → All InΦ ts
  → cnt b (toList (map π ts)) ≡ sum (λ j → cntT j ts * eqF (π (φ j)) b)
marginal-count π b [] [] = sym (sum-zero {s} {λ j → 0 * eqF (π (φ j)) b} (λ j → refl))
marginal-count π b (t ∷ ts) ((j₀ , e) ∷ h) = go e
  where
  go : ∀ {t} → φ j₀ ≡ t → cnt b (toList (map π (t ∷ ts))) ≡ sum (λ j → cntT j (t ∷ ts) * eqF (π (φ j)) b)
  go {t} refl = trans (cong (eqF (π (φ j₀)) b +_) (marginal-count π b ts h))
    (sym (trans (sum-cong {f = λ j → (eqD (φ j₀) (φ j) + cntT j ts) * eqF (π (φ j)) b} {g = λ j → eqD (φ j₀) (φ j) * eqF (π (φ j)) b + cntT j ts * eqF (π (φ j)) b} (λ j → N.*-distribʳ-+ (eqF (π (φ j)) b) (eqD (φ j₀) (φ j)) (cntT j ts)))
      (trans (sum-add (λ j → eqD (φ j₀) (φ j) * eqF (π (φ j)) b) (λ j → cntT j ts * eqF (π (φ j)) b))
        (cong (_+ _) (pick j₀ (λ j → eqF (π (φ j)) b))))))

eqD≤1 : ∀ t t′ → eqD t t′ ≤ 1
eqD≤1 t t′ with t ≟D t′
... | yes _ = N.≤-refl
... | no _ = z≤n

cntT≤ : ∀ {n} j (ts : Vec D n) → cntT j ts ≤ n
cntT≤ j [] = z≤n
cntT≤ j (t ∷ ts) = N.+-mono-≤ (eqD≤1 t (φ j)) (cntT≤ j ts)

-- The type of ts as a word over {0,…,n} of length s, and its number below (n+1)^s.
typeWord : ∀ {n} → Vec D n → Vec (Fin (suc n)) s
typeWord ts = tabulate (λ j → fromℕ< (s≤s (cntT≤ j ts)))

class : ∀ {n} → Vec D n → ℕ
class ts = toℕ (wix (typeWord ts))

class< : ∀ {n} (ts : Vec D n) → class ts < suc n ^ s
class< ts = toℕ<n _

class-eq : ∀ {n} (ts : Vec D n) q (q<K : q < suc n ^ s) → class ts ≡ q
  → ∀ j → cntT j ts ≡ toℕ (lookup (wenum {suc n} s (fromℕ< q<K)) j)
class-eq {n} ts q q<K h j = trans (sym (trans (cong toℕ (lookup∘tabulate _ j)) (toℕ-fromℕ< _)))
  (cong (λ v → toℕ (lookup v j)) tw)
  where
  tw : typeWord ts ≡ wenum {suc n} s (fromℕ< q<K)
  tw = trans (sym (wenum-wix (typeWord ts))) (cong (wenum s) (toℕ-injective (trans h (sym (toℕ-fromℕ< q<K)))))

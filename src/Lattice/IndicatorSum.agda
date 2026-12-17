{-# OPTIONS --safe --without-K #-}
-- Sums of natural numbers over decidable subsets of Fin n.
--
-- `sumI Q? f = Σ_{k : Q k} f k`. `sumI-cong`: equal for pointwise equivalent predicates. `sumI-split`: if
-- P k ⇔ (k = k₀ or Q k) and Q k₀ fails, then Σ_P f = f k₀ + Σ_Q f.
module Lattice.IndicatorSum where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Level using (Level)

private variable p q : Level

sumI : ∀ {n} {Q : Fin n → Set q} → (∀ k → Dec (Q k)) → (Fin n → ℕ) → ℕ
sumI {n = zero} Q? f = 0
sumI {n = suc n} Q? f with Q? f0
... | yes _ = f f0 + sumI (λ k → Q? (fs k)) (λ k → f (fs k))
... | no _ = sumI (λ k → Q? (fs k)) (λ k → f (fs k))

sumI-cong : ∀ {n} {P : Fin n → Set p} {Q : Fin n → Set q} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k)) f →
  (∀ k → P k → Q k) → (∀ k → Q k → P k) → sumI P? f ≡ sumI Q? f
sumI-cong {n = zero} P? Q? f pq qp = refl
sumI-cong {n = suc n} P? Q? f pq qp with P? f0 | Q? f0
... | yes _ | yes _ = cong (f f0 +_) (sumI-cong (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → pq (fs k)) (λ k → qp (fs k)))
... | yes p′ | no nq = ⊥-elim (nq (pq f0 p′))
... | no np | yes q′ = ⊥-elim (np (qp f0 q′))
... | no _ | no _ = sumI-cong (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → pq (fs k)) (λ k → qp (fs k))

private
  shift : ∀ {n} {Q : Fin (suc n) → Set q} {k k₀ : Fin n} → fs k ≡ fs k₀ ⊎ Q (fs k) → k ≡ k₀ ⊎ Q (fs k)
  shift (inj₁ refl) = inj₁ refl
  shift (inj₂ q′) = inj₂ q′

  unshift : ∀ {n} {Q : Fin (suc n) → Set q} {k k₀ : Fin n} {A : Set p} → (fs k ≡ fs k₀ ⊎ Q (fs k) → A) → k ≡ k₀ ⊎ Q (fs k) → A
  unshift g (inj₁ refl) = g (inj₁ refl)
  unshift g (inj₂ q′) = g (inj₂ q′)

  case : ∀ {n} {A : Set q} {k : Fin n} → fs k ≡ f0 ⊎ A → A
  case (inj₁ ())
  case (inj₂ q′) = q′

sumI-split : ∀ {n} {P : Fin n → Set p} {Q : Fin n → Set q} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k)) f k₀ →
  (∀ k → P k → k ≡ k₀ ⊎ Q k) → (∀ k → k ≡ k₀ ⊎ Q k → P k) → ¬ Q k₀ → sumI P? f ≡ f k₀ + sumI Q? f
sumI-split {n = suc n} P? Q? f f0 to from nq₀ with P? f0 | Q? f0
... | yes _ | yes q₀ = ⊥-elim (nq₀ q₀)
... | no np | _ = ⊥-elim (np (from f0 (inj₁ refl)))
... | yes _ | no _ = cong (f f0 +_) (sumI-cong (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k))
      (λ k pk → case (to (fs k) pk)) (λ k qk → from (fs k) (inj₂ qk)))
sumI-split {n = suc n} {Q = Q} P? Q? f (fs k₀) to from nq₀ with P? f0 | Q? f0
... | yes _ | yes _ = trans (cong (f f0 +_) rec)
      (trans (sym (ℕP.+-assoc (f f0) (f (fs k₀)) S)) (trans (cong (_+ S) (ℕP.+-comm (f f0) (f (fs k₀)))) (ℕP.+-assoc (f (fs k₀)) (f f0) S)))
  where
  S = sumI (λ k → Q? (fs k)) (λ k → f (fs k))
  rec : sumI (λ k → P? (fs k)) (λ k → f (fs k)) ≡ f (fs k₀) + S
  rec = sumI-split (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) k₀
          (λ k pk → shift {Q = Q} {k = k} {k₀ = k₀} (to (fs k) pk)) (λ k → unshift {Q = Q} {k = k} {k₀ = k₀} (from (fs k))) nq₀
... | yes p₀ | no nq = ⊥-elim ([ (λ ()) , nq ]′ (to f0 p₀))
... | no np | yes q′ = ⊥-elim (np (from f0 (inj₂ q′)))
... | no _ | no _ = sumI-split (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) k₀
                (λ k pk → shift {Q = Q} {k = k} {k₀ = k₀} (to (fs k) pk)) (λ k → unshift {Q = Q} {k = k} {k₀ = k₀} (from (fs k))) nq₀

sumI-empty : ∀ {n} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) f → (∀ k → ¬ Q k) → sumI Q? f ≡ 0
sumI-empty {n = zero} Q? f nq = refl
sumI-empty {n = suc n} Q? f nq with Q? f0
... | yes q′ = ⊥-elim (nq f0 q′)
... | no _ = sumI-empty (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → nq (fs k))

sumI-ext : ∀ {n} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) (f g : Fin n → ℕ) → (∀ k → f k ≡ g k) → sumI Q? f ≡ sumI Q? g
sumI-ext {n = zero} Q? f g e = refl
sumI-ext {n = suc n} Q? f g e with Q? f0
... | yes _ = cong₂′ (e f0) (sumI-ext (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → g (fs k)) (λ k → e (fs k)))
  where cong₂′ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
        cong₂′ refl refl = refl
... | no _ = sumI-ext (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → g (fs k)) (λ k → e (fs k))

-- Monotonicity in the index set and in the summands.
open import Data.Nat.Base using (_≤_; z≤n)
import Data.Nat.Properties as ℕP′

sumI-mono : ∀ {n} {P : Fin n → Set p} {Q : Fin n → Set q} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k)) (f : Fin n → ℕ) →
  (∀ k → P k → Q k) → sumI P? f ≤ sumI Q? f
sumI-mono {n = zero} P? Q? f pq = z≤n
sumI-mono {n = suc n} P? Q? f pq with P? f0 | Q? f0
... | yes _ | yes _ = ℕP′.+-monoʳ-≤ (f f0) (sumI-mono (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → pq (fs k)))
... | yes p′ | no nq = ⊥-elim (nq (pq f0 p′))
... | no _ | yes _ = ℕP′.≤-trans (sumI-mono (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → pq (fs k))) (ℕP′.m≤n+m _ (f f0))
... | no _ | no _ = sumI-mono (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → pq (fs k))

sumI-≤ : ∀ {n} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) (f g : Fin n → ℕ) → (∀ k → Q k → f k ≤ g k) → sumI Q? f ≤ sumI Q? g
sumI-≤ {n = zero} Q? f g le = z≤n
sumI-≤ {n = suc n} Q? f g le with Q? f0
... | yes q₀ = ℕP′.+-mono-≤ (le f0 q₀) (sumI-≤ (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → g (fs k)) (λ k → le (fs k)))
... | no _ = sumI-≤ (λ k → Q? (fs k)) (λ k → f (fs k)) (λ k → g (fs k)) (λ k → le (fs k))

sumI-point : ∀ {n} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) (f : Fin n → ℕ) k → Q k → f k ≤ sumI Q? f
sumI-point {n = suc n} Q? f f0 q₀ with Q? f0
... | yes _ = ℕP′.m≤m+n (f f0) _
... | no nq = ⊥-elim (nq q₀)
sumI-point {n = suc n} Q? f (fs k) qk with Q? f0
... | yes _ = ℕP′.≤-trans (sumI-point (λ k → Q? (fs k)) (λ k → f (fs k)) k qk) (ℕP′.m≤n+m _ (f f0))
... | no _ = sumI-point (λ k → Q? (fs k)) (λ k → f (fs k)) k qk

-- Union bound.
private
  open import Data.Nat.Base using (_+_)
  module Arith where
    A1 : ∀ a p q t → t ≤ p + q → t ≤ (a + p) + (a + q)
    A1 a p q t le = ℕP′.≤-trans le (ℕP′.+-mono-≤ (ℕP′.m≤n+m p a) (ℕP′.m≤n+m q a))
    A2 : ∀ a p q t → t ≤ p + q → t ≤ (a + p) + q
    A2 a p q t le = ℕP′.≤-trans le (ℕP′.+-monoˡ-≤ q (ℕP′.m≤n+m p a))
    A3 : ∀ a p q t → t ≤ p + q → t ≤ p + (a + q)
    A3 a p q t le = ℕP′.≤-trans le (ℕP′.+-monoʳ-≤ p (ℕP′.m≤n+m q a))
    A4 : ∀ a p q t → t ≤ p + q → a + t ≤ (a + p) + q
    A4 a p q t le = ℕP′.≤-trans (ℕP′.+-monoʳ-≤ a le) (ℕP′.≤-reflexive (sym (ℕP′.+-assoc a p q)))
    A5 : ∀ a p q t → t ≤ p + q → a + t ≤ (a + p) + (a + q)
    A5 a p q t le = ℕP′.≤-trans (A4 a p q t le) (ℕP′.+-monoʳ-≤ (a + p) (ℕP′.m≤n+m q a))
    A6 : ∀ a p q t → t ≤ p + q → a + t ≤ p + (a + q)
    A6 a p q t le = ℕP′.≤-trans (ℕP′.+-monoʳ-≤ a le)
      (ℕP′.≤-reflexive (trans (sym (ℕP′.+-assoc a p q)) (trans (cong (_+ q) (ℕP′.+-comm a p)) (ℕP′.+-assoc p a q))))

sumI-union : ∀ {n} {P Q T : Fin n → Set q} (P? : ∀ k → Dec (P k)) (Q? : ∀ k → Dec (Q k)) (T? : ∀ k → Dec (T k)) (f : Fin n → ℕ) →
  (∀ k → T k → P k ⊎ Q k) → sumI T? f ≤ sumI P? f + sumI Q? f
sumI-union {n = zero} P? Q? T? f u = z≤n
sumI-union {n = suc n} P? Q? T? f u with T? f0 | P? f0 | Q? f0
... | no _ | yes _ | yes _ = Arith.A1 (f f0) (sumI (λ k → P? (fs k)) (λ k → f (fs k))) (sumI (λ k → Q? (fs k)) (λ k → f (fs k))) (sumI (λ k → T? (fs k)) (λ k → f (fs k))) (sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k)))
... | no _ | yes _ | no _ = Arith.A2 (f f0) (sumI (λ k → P? (fs k)) (λ k → f (fs k))) (sumI (λ k → Q? (fs k)) (λ k → f (fs k))) (sumI (λ k → T? (fs k)) (λ k → f (fs k))) (sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k)))
... | no _ | no _ | yes _ = Arith.A3 (f f0) (sumI (λ k → P? (fs k)) (λ k → f (fs k))) (sumI (λ k → Q? (fs k)) (λ k → f (fs k))) (sumI (λ k → T? (fs k)) (λ k → f (fs k))) (sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k)))
... | no _ | no _ | no _ = sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k))
... | yes _ | yes _ | no _ = Arith.A4 (f f0) (sumI (λ k → P? (fs k)) (λ k → f (fs k))) (sumI (λ k → Q? (fs k)) (λ k → f (fs k))) (sumI (λ k → T? (fs k)) (λ k → f (fs k))) (sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k)))
... | yes _ | yes _ | yes _ = Arith.A5 (f f0) (sumI (λ k → P? (fs k)) (λ k → f (fs k))) (sumI (λ k → Q? (fs k)) (λ k → f (fs k))) (sumI (λ k → T? (fs k)) (λ k → f (fs k))) (sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k)))
... | yes _ | no _ | yes _ = Arith.A6 (f f0) (sumI (λ k → P? (fs k)) (λ k → f (fs k))) (sumI (λ k → Q? (fs k)) (λ k → f (fs k))) (sumI (λ k → T? (fs k)) (λ k → f (fs k))) (sumI-union (λ k → P? (fs k)) (λ k → Q? (fs k)) (λ k → T? (fs k)) (λ k → f (fs k)) (λ k → u (fs k)))
... | yes t₀ | no np | no nq = ⊥-elim ([ np , nq ]′ (u f0 t₀))

-- Sums over Fin (a + b) and over Fin (m₁ · m₂).
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; quotient; remainder; splitAt)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Nat.Base using (_*_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (subst)

sumI-++ : ∀ a b {P : Fin (a + b) → Set q} (P? : ∀ k → Dec (P k)) (f : Fin (a + b) → ℕ) →
  sumI P? f ≡ sumI (λ i → P? (i ↑ˡ b)) (λ i → f (i ↑ˡ b)) + sumI (λ j → P? (a ↑ʳ j)) (λ j → f (a ↑ʳ j))
sumI-++ zero b P? f = refl
sumI-++ (suc a) b P? f with P? f0
... | yes _ = trans (cong (f f0 +_) (sumI-++ a b (λ k → P? (fs k)) (λ k → f (fs k)))) (sym (ℕP′.+-assoc (f f0) _ _))
... | no _ = sumI-++ a b (λ k → P? (fs k)) (λ k → f (fs k))

-- Counting pairs: #{x : Fin (m₁ m₂) | R (quotient x) (remainder x)} = Σ_i #{k | R i k}.
private
  quot-↑ˡ : ∀ m₁ m₂ (k : Fin m₂) → quotient {suc m₁} m₂ (k ↑ˡ (m₁ * m₂)) ≡ f0
  quot-↑ˡ m₁ m₂ k = cong (λ s → proj₂ ([ (λ x → x , f0) , (λ y → proj₁ (Data.Fin.Base.quotRem {m₁} m₂ y) , fs (proj₂ (Data.Fin.Base.quotRem {m₁} m₂ y))) ]′ s)) (splitAt-↑ˡ m₂ k (m₁ * m₂))
    where import Data.Fin.Base
  rem-↑ˡ : ∀ m₁ m₂ (k : Fin m₂) → remainder {suc m₁} m₂ (k ↑ˡ (m₁ * m₂)) ≡ k
  rem-↑ˡ m₁ m₂ k = cong (λ s → proj₁ ([ (λ x → x , f0) , (λ y → proj₁ (Data.Fin.Base.quotRem {m₁} m₂ y) , fs (proj₂ (Data.Fin.Base.quotRem {m₁} m₂ y))) ]′ s)) (splitAt-↑ˡ m₂ k (m₁ * m₂))
    where import Data.Fin.Base
  quot-↑ʳ : ∀ m₁ m₂ (y : Fin (m₁ * m₂)) → quotient {suc m₁} m₂ (m₂ ↑ʳ y) ≡ fs (quotient {m₁} m₂ y)
  quot-↑ʳ m₁ m₂ y = cong (λ s → proj₂ ([ (λ x → x , f0) , (λ y′ → proj₁ (Data.Fin.Base.quotRem {m₁} m₂ y′) , fs (proj₂ (Data.Fin.Base.quotRem {m₁} m₂ y′))) ]′ s)) (splitAt-↑ʳ m₂ (m₁ * m₂) y)
    where import Data.Fin.Base
  rem-↑ʳ : ∀ m₁ m₂ (y : Fin (m₁ * m₂)) → remainder {suc m₁} m₂ (m₂ ↑ʳ y) ≡ remainder {m₁} m₂ y
  rem-↑ʳ m₁ m₂ y = cong (λ s → proj₁ ([ (λ x → x , f0) , (λ y′ → proj₁ (Data.Fin.Base.quotRem {m₁} m₂ y′) , fs (proj₂ (Data.Fin.Base.quotRem {m₁} m₂ y′))) ]′ s)) (splitAt-↑ʳ m₂ (m₁ * m₂) y)
    where import Data.Fin.Base

sumI-prod : ∀ m₁ m₂ {R : Fin m₁ → Fin m₂ → Set q} (R? : ∀ i k → Dec (R i k)) →
  sumI (λ x → R? (quotient m₂ x) (remainder {m₁} m₂ x)) (λ _ → 1) ≡ sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → sumI (R? i) (λ _ → 1))
sumI-prod zero m₂ R? = refl
sumI-prod (suc m₁) m₂ {R} R? =
  trans (sumI-++ m₂ (m₁ * m₂) (λ x → R? (quotient m₂ x) (remainder {suc m₁} m₂ x)) (λ _ → 1))
    (cong₂ _+_
      (sumI-cong _ (R? f0) (λ _ → 1) (λ k r → subst₂ R (quot-↑ˡ m₁ m₂ k) (rem-↑ˡ m₁ m₂ k) r)
                                      (λ k r → subst₂ R (sym (quot-↑ˡ m₁ m₂ k)) (sym (rem-↑ˡ m₁ m₂ k)) r))
      (trans (sumI-cong _ (λ y → R? (fs (quotient m₂ y)) (remainder {m₁} m₂ y)) (λ _ → 1)
                (λ y r → subst₂ R (quot-↑ʳ m₁ m₂ y) (rem-↑ʳ m₁ m₂ y) r)
                (λ y r → subst₂ R (sym (quot-↑ʳ m₁ m₂ y)) (sym (rem-↑ʳ m₁ m₂ y)) r))
             (sumI-prod m₁ m₂ (λ i k → R? (fs i) k))))
  where open import Relation.Binary.PropositionalEquality using (cong₂; subst₂)

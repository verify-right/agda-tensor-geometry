{-# OPTIONS --safe --without-K #-}
-- Jordan–Hölder in a strictly valued modular lattice: unrefinable chains have equal length.
--
-- `Unref a m`: a < m and no element lies strictly between. `Chain a b n`: a = c₀, c₁, …, cₙ ≈ b with every step
-- unrefinable. Steps need not have valuation difference one. Theorem `jordan-hölder`: two chains from a to b
-- have the same length (Jordan 1870, Hölder 1889; here via the diamond property of a valued lattice).
--   `diamond`: Unref a c, Unref a d, c ≰ d ⇒ Unref c (c ∨ d). Proof by valuations: for c ≤ z ≤ c∨d either
--   d ≤ z (so z ≥ c∨d) or z∧d ≈ a, and then val z + val d = val(z∨d) + val(z∧d) = val(c∨d) + val a = val c + val d,
--   so val z = val c and z ≈ c by strictness.
--   `extend`: from Chain c b m and Unref c e, e ≤ b, obtain Chain e b k with m = 1 + k.
-- `cover⇒unref`: covers (valuation rises by one) are unrefinable, so `HN.JordanHolder` cover chains are chains.
-- Established mathematics (Jordan–Hölder theorem for modular lattices, e.g. Grätzer, General Lattice Theory,
-- Thm. 2 of §IV.2 or Birkhoff, Lattice Theory, Ch. III); here a constructive proof with a strict ℕ-valuation and
-- decidable order. The payoff version of Chen–Jeannin `JordanHolder/Length.lean` (slope-like affine payoffs on
-- chains with constant step payoff) is not ported.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.JordanHolderUnrefinable {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-cancelʳ-≡; +-cancelˡ-≡; +-comm; +-assoc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong₂)
open import Lattice.Valued L using (Valuation; Strict; module Valuation; val-cong)

module Core (V : Valuation) (strict : Strict V) (dec : ∀ a b → Dec (a ≤ b)) where
  open Valuation V

  Unref : A → A → Set (c ⊔ ℓ₂)
  Unref a m = (a ≤ m) × ¬ (m ≤ a) × (∀ z → a ≤ z → z ≤ m → (z ≤ a) ⊎ (m ≤ z))

  data Chain : A → A → ℕ → Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    stop : ∀ {a b} → a ≈ b → Chain a b 0
    step : ∀ {a m b n} → Unref a m → Chain m b n → Chain a b (suc n)

  open PE using (cong; sym) renaming (trans to ptrans; refl to prefl)
  private
    ≈⇒≥ : ∀ {a b} → a ≈ b → b ≤ a
    ≈⇒≥ e = reflexive (Eq.sym e)

  -- Chains respect ≈ at the start.
  chain-cong : ∀ {a a′ b n} → a ≈ a′ → Chain a b n → Chain a′ b n
  chain-cong e (stop r) = stop (Eq.trans (Eq.sym e) r)
  chain-cong e (step (a≤m , m≰a , bt) ch) =
    step (trans (≈⇒≥ e) a≤m , (λ m≤a′ → m≰a (trans m≤a′ (≈⇒≥ e))) ,
          (λ z a′≤z z≤m → case bt z (trans (reflexive e) a′≤z) z≤m of λ
             { (inj₁ z≤a) → inj₁ (trans z≤a (reflexive e)) ; (inj₂ m≤z) → inj₂ m≤z })) ch
    where open import Function.Base using (case_of_)

  chain-≤ : ∀ {a b n} → Chain a b n → a ≤ b
  chain-≤ (stop e) = reflexive e
  chain-≤ (step (a≤m , _) ch) = trans a≤m (chain-≤ ch)

  -- Diamond: two distinct unrefinable steps above a meet again at the join.
  diamond : ∀ {a c d} → Unref a c → Unref a d → ¬ (c ≤ d) → ¬ (d ≤ c) → Unref c (c ∨ d)
  diamond {a} {c} {d} (a≤c , c≰a , bc) (a≤d , d≰a , bd) c≰d d≰c = x≤x∨y c d , c∨d≰c , mid
    where
    c∨d≰c : ¬ ((c ∨ d) ≤ c)
    c∨d≰c h = d≰c (trans (y≤x∨y c d) h)
    meet≈a : ∀ {z} → a ≤ z → z ≤ c ∨ d → ¬ (d ≤ z) → (z ∧ d) ≤ a
    meet≈a {z} a≤z z≤cd d≰z with bd (z ∧ d) (∧-greatest a≤z a≤d) (x∧y≤y z d)
    ... | inj₁ h = h
    ... | inj₂ d≤zd = ⊥-elim (d≰z (trans d≤zd (x∧y≤x z d)))
    cd≤a : (c ∧ d) ≤ a
    cd≤a = meet≈a a≤c (x≤x∨y c d) d≰c
    mid : ∀ z → c ≤ z → z ≤ c ∨ d → (z ≤ c) ⊎ ((c ∨ d) ≤ z)
    mid z c≤z z≤cd with dec d z
    ... | yes d≤z = inj₂ (∨-least c≤z d≤z)
    ... | no d≰z = inj₁ (strict-≤ c≤z vz)
      where
      a≤z = trans a≤c c≤z
      zd≤a = meet≈a a≤z z≤cd d≰z
      zd≈a : (z ∧ d) ≈ a
      zd≈a = antisym zd≤a (∧-greatest a≤z a≤d)
      cd≈a : (c ∧ d) ≈ a
      cd≈a = antisym cd≤a (∧-greatest a≤c a≤d)
      zd∨ : (z ∨ d) ≈ (c ∨ d)
      zd∨ = antisym (∨-least z≤cd (y≤x∨y c d)) (∨-least (trans c≤z (x≤x∨y z d)) (y≤x∨y z d))
      eq₁ : val (c ∨ d) + val a ≡ val z + val d
      eq₁ = ptrans (cong₂ _+_ (sym (val-cong V zd∨)) (sym (val-cong V zd≈a))) (modular z d)
      eq₂ : val (c ∨ d) + val a ≡ val c + val d
      eq₂ = ptrans (cong₂ _+_ prefl (sym (val-cong V cd≈a))) (modular c d)
      vz : val c ≡ val z
      vz = +-cancelʳ-≡ (val d) (val c) (val z) (ptrans (sym eq₂) eq₁)
      strict-≤ : c ≤ z → val c ≡ val z → z ≤ c
      strict-≤ h e = reflexive (Eq.sym (strict h e))

  ∨-sym : ∀ {x y} → (x ∨ y) ≈ (y ∨ x)
  ∨-sym = antisym (∨-least (y≤x∨y _ _) (x≤x∨y _ _)) (∨-least (y≤x∨y _ _) (x≤x∨y _ _))

  unref-cong : ∀ {a m m′} → Unref a m → m ≈ m′ → Unref a m′
  unref-cong (a≤m , m≰a , bt) e =
    trans a≤m (reflexive e) , (λ h → m≰a (trans (reflexive e) h)) ,
    (λ z a≤z z≤m′ → case bt z a≤z (trans z≤m′ (≈⇒≥ e)) of λ
       { (inj₁ h) → inj₁ h ; (inj₂ h) → inj₂ (trans (≈⇒≥ e) h) })
    where open import Function.Base using (case_of_)

  -- Two unrefinable steps from the same point, one below the other, are ≈-equal.
  unref-≈ : ∀ {a m e} → Unref a m → Unref a e → e ≤ m → m ≈ e
  unref-≈ (_ , _ , bt) (a≤e , e≰a , _) e≤m with bt _ a≤e e≤m
  ... | inj₁ e≤a = ⊥-elim (e≰a e≤a)
  ... | inj₂ m≤e = antisym m≤e e≤m

  extend : ∀ {c b m e} → Chain c b m → Unref c e → e ≤ b → Σ ℕ λ k → m ≡ suc k × Chain e b k
  extend (stop r) (_ , e≰c , _) e≤b = ⊥-elim (e≰c (trans e≤b (≈⇒≥ r)))
  extend {c} {b} {e = e} (step {m = c′} u ch) ue e≤b with dec e c′
  ... | yes e≤c′ = _ , PE.refl , chain-cong (unref-≈ u ue e≤c′) ch
  ... | no e≰c′ with dec c′ e
  ...   | yes c′≤e = ⊥-elim (e≰c′ (reflexive (unref-≈ ue u c′≤e)))
  ...   | no c′≰e with extend ch (diamond u ue c′≰e e≰c′) (∨-least (chain-≤ ch) e≤b)
  ...     | k , eq , ch′ = suc k , PE.cong suc eq ,
            step (unref-cong (diamond ue u e≰c′ c′≰e) ∨-sym) ch′

  P : ℕ → Set (c ⊔ ℓ₁ ⊔ ℓ₂)
  P K = ∀ {a b n} → Chain a b K → Chain a b n → K ≡ n

  jh : ∀ L {a b n} → Chain a b L → Chain a b n → L ≡ n
  jh L = <-rec P go L
    where
    open import Data.Nat.Induction using (<-rec)
    open import Data.Nat.Base using (_<_)
    open import Data.Nat.Properties using (n<1+n; <-trans)
    go : ∀ L → (∀ {K} → K < L → P K) → P L
    go .0 ih (stop _) (stop _) = PE.refl
    go .0 ih (stop r) (step (_ , m≰a , _) ch) = ⊥-elim (m≰a (trans (chain-≤ ch) (≈⇒≥ r)))
    go _ ih (step (_ , m≰a , _) ch) (stop r) = ⊥-elim (m≰a (trans (chain-≤ ch) (≈⇒≥ r)))
    go .(suc m) ih {b = b} (step {m = m₁} {n = m} u₁ ch₁) (step {m = m₂} {n = n} u₂ ch₂)
      with dec m₁ m₂ | dec m₂ m₁
    ... | yes m₁≤m₂ | _ = PE.cong suc (ih (n<1+n m) ch₁ (chain-cong (unref-≈ u₂ u₁ m₁≤m₂) ch₂))
    ... | no _ | yes m₂≤m₁ = PE.cong suc (ih (n<1+n m) ch₁ (chain-cong (Eq.sym (unref-≈ u₁ u₂ m₂≤m₁)) ch₂))
    ... | no m₁≰m₂ | no m₂≰m₁
        with extend ch₁ (diamond u₁ u₂ m₁≰m₂ m₂≰m₁) (∨-least (chain-≤ ch₁) (chain-≤ ch₂))
           | extend ch₂ (unref-cong (diamond u₂ u₁ m₂≰m₁ m₁≰m₂) ∨-sym) (∨-least (chain-≤ ch₁) (chain-≤ ch₂))
    ... | k₁ , e₁ , c₁ | k₂ , e₂ , c₂ =
          PE.cong suc (PE.trans e₁ (PE.trans (PE.cong suc (ih lt c₁ c₂′)) (PE.sym e₂)))
      where
      lt : k₁ < suc m
      lt = PE.subst (λ t → k₁ < suc t) (PE.sym e₁) (<-trans (n<1+n k₁) (n<1+n (suc k₁)))
      c₂′ = c₂

  jordan-hölder : ∀ {a b m n} → Chain a b m → Chain a b n → m ≡ n
  jordan-hölder {m = m} = jh m

  -- A cover (valuation rises by one) is unrefinable, so cover chains are chains.
  cover⇒unref : ∀ {a m} → a ≤ m → val m ≡ suc (val a) → Unref a m
  cover⇒unref {a} {m} a≤m e = a≤m , m≰a , bt
    where
    open import Data.Nat.Properties using (≤-antisym; 1+n≰n; _≟_; ≤∧≢⇒<)
    open import Data.Nat.Base using () renaming (_≤_ to _≤ₙ_)
    m≰a : ¬ (m ≤ a)
    m≰a h = 1+n≰n (PE.subst (λ t → t ≤ₙ val a) e (val-mono h))
    bt : ∀ z → a ≤ z → z ≤ m → (z ≤ a) ⊎ (m ≤ z)
    bt z a≤z z≤m with val z ≟ val a
    ... | yes vz = inj₁ (reflexive (Eq.sym (strict a≤z (PE.sym vz))))
    ... | no vz≢ = inj₂ (reflexive (Eq.sym (strict z≤m (PE.sym (PE.trans e (PE.sym eq))))))
      where
      vz≥ : suc (val a) ≤ₙ val z
      vz≥ = ≤∧≢⇒< (val-mono a≤z) (λ va≡vz → vz≢ (PE.sym va≡vz))
      vz≤ : val z ≤ₙ suc (val a)
      vz≤ = PE.subst (val z ≤ₙ_) e (val-mono z≤m)
      eq : val z ≡ suc (val a)
      eq = ≤-antisym vz≤ vz≥

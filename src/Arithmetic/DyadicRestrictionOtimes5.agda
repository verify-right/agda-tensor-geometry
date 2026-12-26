{-# OPTIONS --safe --without-K #-}
-- ⊗-compatibility of `_⪯[_]_` and `_⪯M_` for tensors of bounded entry height, with explicit linear budgets.
--
-- Correspondence with the paper: UNRESOLVED.  `_⪯[_]_` is the reading of Definition 5.1 fixed in
-- `Arithmetic.DyadicRestriction`.  This module does not claim that the result is Lemma 5.3 of
-- "Arithmetic tensor geometry" (OpenAI, Dec. 2026).
--
-- Assumptions: Y and X′ have entries in 2^(-a)ℤ-multiples of height 2^β (`Bounded a β`), the legs of X and X′
-- have dimensions ≤ 2^σ and ≤ 2^σ′, and the budgets of X ⪯[B] Y and X′ ⪯[B′] Y′ are linear:
-- B k c n ≤ K k c · n, B′ k c n ≤ K′ k c · n.
--
-- Result (`⪯[]-otimes`).  X ⊗ X′ ⪯[B″] Y ⊗ Y′ with, writing L = length ds, k₁ = k + suc k,
--     c₁ = a + β + suc c ,   K  = K k₁ c₁ ,
--     c₂ = L·(1 + σ + 2K) + a + β + suc c + 1 ,   K′ = K′ k₁ c₂ ,
--     B″ k c n = hBudget σ σ′ n (B k₁ c₁ n) (B′ k₁ c₂ n)  ≤  (K + K′ + 4 + 3σ + 3σ′) · n .
-- The denominator-loss and norm-amplification of the inputs are taken at the rates c₁, c₂ (linear in c, a, β, L, K);
-- the output budget is linear in n with slope K + K′ + 4 + 3σ + 3σ′.
module Arithmetic.DyadicRestrictionOtimes5 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)
open import Arithmetic.DyadicRestriction using (Approx; _⪯[_]_; Linear; _⪯M_)
open import Arithmetic.DyadicRestrictionTransitive using (Div2-mono)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction using (Dims)
open import Arithmetic.DyadicRestrictionOtimes3
open import Arithmetic.DyadicRestrictionOtimes4
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip)
open import Tensor.Legwise using (module Ops)
open Ops CS using (kron)

------------------------------------------------------------------------
-- Rates

c₁ᵖ : ℕ → ℕ → ℕ → ℕ
c₁ᵖ a β c = a +ₙ β +ₙ suc c

c₂ᵖ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
c₂ᵖ L σ K a β c = L ×ₙ (suc (σ +ₙ 2 ×ₙ K)) +ₙ a +ₙ β +ₙ suc c +ₙ 1

------------------------------------------------------------------------
-- Arithmetic of the rate conditions

≤-via : ∀ {x r y} → x +ₙ r ≡ y → x ≤ y
≤-via {x} {r} eq = NP.≤-trans (NP.m≤m+n x r) (NP.≤-reflexive eq)

private
  D1 : ∀ a β c n → n ×ₙ a +ₙ suc c ×ₙ n ≤ suc (c₁ᵖ a β c) ×ₙ n
  D1 a β c n = ≤-via {r = n +ₙ β ×ₙ n} (solve 4 (λ a β c n → (n :* a :+ (con 1 :+ c) :* n) :+ (n :+ β :* n)
    := (con 1 :+ ((a :+ β) :+ (con 1 :+ c))) :* n) refl a β c n)

  S1 : ∀ a β c n′ → suc n′ ×ₙ β +ₙ suc (suc c ×ₙ suc n′) ≤ suc (c₁ᵖ a β c) ×ₙ suc n′
  S1 a β c n′ = ≤-via {r = a ×ₙ suc n′ +ₙ n′} (solve 4 (λ a β c n′ → ((con 1 :+ n′) :* β :+ (con 1 :+ (con 1 :+ c) :* (con 1 :+ n′))) :+ (a :* (con 1 :+ n′) :+ n′)
    := (con 1 :+ ((a :+ β) :+ (con 1 :+ c))) :* (con 1 :+ n′)) refl a β c n′)

  D2 : ∀ L σ K a β c n h → h ≤ K ×ₙ n →
       denP L n a h +ₙ suc c ×ₙ n ≤ suc (c₂ᵖ L σ K a β c) ×ₙ n
  D2 L σ K a β c n h hle =
    NP.≤-trans (NP.+-mono-≤ (NP.+-mono-≤ (NP.*-monoʳ-≤ L hle) (NP.≤-refl {n ×ₙ a})) (NP.≤-refl {suc c ×ₙ n}))
    (≤-via {r = n +ₙ n +ₙ L ×ₙ n +ₙ L ×ₙ σ ×ₙ n +ₙ L ×ₙ (K ×ₙ n) +ₙ β ×ₙ n}
      (solve 7 (λ L σ K a β c n →
         (L :* (K :* n) :+ n :* a) :+ (con 1 :+ c) :* n :+ (n :+ n :+ L :* n :+ L :* σ :* n :+ L :* (K :* n) :+ β :* n)
         := (con 1 :+ (L :* (con 1 :+ (σ :+ con 2 :* K)) :+ a :+ β :+ (con 1 :+ c) :+ con 1)) :* n) refl L σ K a β c n))

  S2 : ∀ L σ K a β c n′ h → h ≤ K ×ₙ suc n′ →
       magP L (suc n′) β σ h +ₙ suc (suc c ×ₙ suc n′) ≤ suc (c₂ᵖ L σ K a β c) ×ₙ suc n′
  S2 L σ K a β c n′ h hle =
    NP.≤-trans (NP.+-mono-≤ (NP.+-mono-≤ (NP.*-monoʳ-≤ L (NP.+-monoʳ-≤ (suc n′ +ₙ σ ×ₙ suc n′) (NP.+-mono-≤ hle hle))) (NP.≤-refl {suc n′ +ₙ suc n′ ×ₙ β})) (NP.≤-refl {suc (suc c ×ₙ suc n′)}))
    (≤-via {r = a ×ₙ suc n′ +ₙ n′}
      (solve 7 (λ L σ K a β c n′ →
         (L :* ((con 1 :+ n′) :+ σ :* (con 1 :+ n′) :+ (K :* (con 1 :+ n′) :+ K :* (con 1 :+ n′))) :+ ((con 1 :+ n′) :+ (con 1 :+ n′) :* β))
           :+ (con 1 :+ (con 1 :+ c) :* (con 1 :+ n′)) :+ (a :* (con 1 :+ n′) :+ n′)
         := (con 1 :+ (L :* (con 1 :+ (σ :+ con 2 :* K)) :+ a :+ β :+ (con 1 :+ c) :+ con 1)) :* (con 1 :+ n′)) refl L σ K a β c n′))

  hBudget-mono : ∀ σ σ′ n {h₁ h₁′ h₂ h₂′} → h₁ ≤ h₁′ → h₂ ≤ h₂′ → hBudget σ σ′ n h₁ h₂ ≤ hBudget σ σ′ n h₁′ h₂′
  hBudget-mono σ σ′ n p q =
    NP.+-monoˡ-≤ (σ ×ₙ n +ₙ σ′ ×ₙ n) (NP.+-monoˡ-≤ ((n +ₙ σ ×ₙ n) +ₙ (n +ₙ σ′ ×ₙ n))
      (NP.+-monoˡ-≤ _ (NP.+-mono-≤ p q)))

-- The output budget is linear in n.
hBudget-linear : ∀ σ σ′ n {h₁ h₂ K K′} → h₁ ≤ K ×ₙ n → h₂ ≤ K′ ×ₙ n →
  hBudget σ σ′ n h₁ h₂ ≤ (K +ₙ K′ +ₙ 4 +ₙ 3 ×ₙ σ +ₙ 3 ×ₙ σ′) ×ₙ n
hBudget-linear σ σ′ n {K = K} {K′} p q =
  NP.≤-trans (hBudget-mono σ σ′ n p q)
    (NP.≤-reflexive (solve 5 (λ σ σ′ n K K′ →
      (((K :* n :+ K′ :* n) :+ ((con 0 :+ con 0) :+ ((n :+ n) :+ (σ :* n :+ σ′ :* n)))) :+ ((n :+ σ :* n) :+ (n :+ σ′ :* n))) :+ (σ :* n :+ σ′ :* n)
      := (K :+ K′ :+ con 4 :+ con 3 :* σ :+ con 3 :* σ′) :* n) refl σ σ′ n K K′))

------------------------------------------------------------------------
-- The budget and the theorem

-- Constants chosen from the linear bounds on B.
module _ {ds : Shape} (σ a β : ℕ) {B : ℕ → ℕ → ℕ → ℕ} (LB : Linear B) where
  K₁ : ℕ → ℕ → ℕ
  K₁ k c = proj₁ (LB (k +ₙ suc k) (c₁ᵖ a β c))

  c₂ : ℕ → ℕ → ℕ
  c₂ k c = c₂ᵖ (length ds) σ (K₁ k c) a β c

⊗Budget : ∀ {ds} (σ σ′ a β : ℕ) {B B′ : ℕ → ℕ → ℕ → ℕ} → Linear B → (ℕ → ℕ → ℕ → ℕ)
⊗Budget {ds} σ σ′ a β {B} {B′} LB k c n =
  hBudget σ σ′ n (B (k +ₙ suc k) (c₁ᵖ a β c) n) (B′ (k +ₙ suc k) (c₂ {ds} σ a β LB k c) n)

⪯[]-otimes : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {σ σ′ a β}
  {X Y : Tensor ds} {X′ Y′ : Tensor es} {B B′ : ℕ → ℕ → ℕ → ℕ} →
  Dims σ ds → Dims σ′ es → Bounded a β Y → Bounded a β X′ →
  (LB : Linear B) → X ⪯[ B ] Y → X′ ⪯[ B′ ] Y′ →
  kron z X X′ ⪯[ ⊗Budget {ds} σ σ′ a β {B} {B′} LB ] kron z Y Y′
⪯[]-otimes {ds} z {σ} {σ′} {a} {β} {X} {Y} {X′} {Y′} {B} {B′} dσ dσ′ bY bX′ LB x x′ k c =
  suc (proj₁ (x (k +ₙ suc k) (c₁ᵖ a β c)) +ₙ proj₁ (x′ (k +ₙ suc k) (c₂ {ds} σ a β LB k c)))
  , λ { (suc n′) (s≤s le) → body n′ le }
  where
  k₁ = k +ₙ suc k
  c₁′ = c₁ᵖ a β c
  c₂′ = c₂ {ds} σ a β LB k c
  K = K₁ {ds} σ a β LB k c
  hK : ∀ n → B k₁ c₁′ n ≤ K ×ₙ n
  hK = proj₂ (LB k₁ c₁′)
  N₁ = proj₁ (x k₁ c₁′)
  N₂ = proj₁ (x′ k₁ c₂′)
  body : ∀ n′ → N₁ +ₙ N₂ ≤ n′ →
    Approx (⊗Budget {ds} σ σ′ a β {B} {B′} LB k c (suc n′)) k (suc c) (suc n′) (kron z X X′) (kron z Y Y′)
  body n′ le = Approx-otimes z {σ = σ} {σ′ = σ′} {a = a} {β = β} {k = k} {c = suc c} {n = suc n′} dσ dσ′ bY bX′
    (D1 a β c (suc n′)) (S1 a β c n′)
    (D2 (length ds) σ K a β c (suc n′) _ (hK (suc n′))) (S2 (length ds) σ K a β c n′ _ (hK (suc n′)))
    (proj₂ (x k₁ c₁′) (suc n′) (NP.≤-trans (NP.m≤m+n N₁ N₂) (NP.≤-trans le (NP.n≤1+n n′))))
    (proj₂ (x′ k₁ c₂′) (suc n′) (NP.≤-trans (NP.m≤n+m N₂ N₁) (NP.≤-trans le (NP.n≤1+n n′))))

-- Definition 5.1 reading `_⪯M_`: the output budget is linear with slope K + K′ + 4 + 3σ + 3σ′.
⊗Budget-linear : ∀ {ds} (σ σ′ a β : ℕ) {B B′ : ℕ → ℕ → ℕ → ℕ} (LB : Linear B) (LB′ : Linear B′) →
  Linear (⊗Budget {ds} σ σ′ a β {B} {B′} LB)
⊗Budget-linear {ds} σ σ′ a β {B} {B′} LB LB′ k c =
  K₁ {ds} σ a β LB k c +ₙ proj₁ (LB′ (k +ₙ suc k) (c₂ {ds} σ a β LB k c)) +ₙ 4 +ₙ 3 ×ₙ σ +ₙ 3 ×ₙ σ′
  , λ n → hBudget-linear σ σ′ n {K = K₁ {ds} σ a β LB k c} {K′ = proj₁ (LB′ (k +ₙ suc k) (c₂ {ds} σ a β LB k c))} (proj₂ (LB (k +ₙ suc k) (c₁ᵖ a β c)) n)
                                (proj₂ (LB′ (k +ₙ suc k) (c₂ {ds} σ a β LB k c)) n)

⪯M-otimes : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {σ σ′ a β}
  {X Y : Tensor ds} {X′ Y′ : Tensor es} →
  Dims σ ds → Dims σ′ es → Bounded a β Y → Bounded a β X′ →
  X ⪯M Y → X′ ⪯M Y′ → kron z X X′ ⪯M kron z Y Y′
⪯M-otimes {ds} z {σ} {σ′} {a} {β} dσ dσ′ bY bX′ (B , LB , x) (B′ , LB′ , x′) =
  ⊗Budget {ds} σ σ′ a β {B} {B′} LB , ⊗Budget-linear {ds} σ σ′ a β LB LB′ , ⪯[]-otimes z {σ} {σ′} {a} {β} dσ dσ′ bY bX′ LB x x′

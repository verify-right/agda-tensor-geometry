{-# OPTIONS --safe --without-K #-}
-- Product-weighted counting of subsets of {1,…,n} and the Harris–Kleitman
-- correlation inequality (HK-1, HK-2).
--
-- A coordinate weight ωᵢ = (αᵢ, βᵢ) gives a subset U ⊆ [n] the weight
-- W(U) = Π_{i∉U} αᵢ · Π_{i∈U} βᵢ, and a predicate P the mass
-- WS(P) = Σ_{U∈P} W(U).  Harris' inequality for down-sets P, Q:
--     WS(P)·WS(Q) ≤ WS(P∩Q)·WS(⊤)       (weights ≥ 0).
-- Taking α = β = 1 gives Kleitman's |P||Q| ≤ 2ⁿ|P∩Q|; α = 1, β = σᵢ gives
-- the partition-function form Z_P(σ)Z_Q(σ) ≤ Z_{P∩Q}(σ)·Π(1+σᵢ).
-- The proof is induction on n splitting the first coordinate; the step is
-- the algebraic identity
--   (α+β)(αa₀b₀+βa₁b₁) − (αa₀+βa₁)(αb₀+βb₁) = αβ(a₀−a₁)(b₀−b₁).
-- References: T. E. Harris, Math. Proc. Cambridge Philos. Soc. 56 (1960);
-- D. J. Kleitman, J. Combin. Theory 1 (1966).  Proof of the product form:
-- Alon–Spencer, The Probabilistic Method, §6.3 (Kleitman's lemma).
module Arithmetic.CubeWeighted where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _-_; _≤_; nonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeSums
open import Arithmetic.CubeWalsh using (pow2)

------------------------------------------------------------------------
-- Weights and masses

Pred : ℕ → Set
Pred n = Cube n → Bool

ind : Bool → ℚ
ind true  = 1ℚ
ind false = 0ℚ

Wt : ℕ → Set
Wt n = Vec (ℚ × ℚ) n

wprod : ∀ {n} → Wt n → Cube n → ℚ
wprod []              []      = 1ℚ
wprod ((α , β) ∷ ω) (u ∷ U) = (if u then β else α) * wprod ω U

WS : ∀ {n} → Pred n → Wt n → ℚ
WS {n} P ω = sumV (λ U → ind (P U) * wprod ω U)

_∧ᵖ_ : ∀ {n} → Pred n → Pred n → Pred n
(P ∧ᵖ Q) U = P U ∧ Q U

⊤ᵖ : ∀ {n} → Pred n
⊤ᵖ _ = true

-- Splitting off the first coordinate.
WS-step : ∀ {n} (P : Pred (suc n)) α β (ω : Wt n) →
  WS P ((α , β) ∷ ω)
  ≡ α * WS (λ S → P (false ∷ S)) ω + β * WS (λ S → P (true ∷ S)) ω
WS-step {n} P α β ω =
  cong₂ _+_ (trans (sumV-cong {n} (λ U → mv (ind (P (false ∷ U))) α (wprod ω U)))
                   (sumV-scale n α (λ U → ind (P (false ∷ U)) * wprod ω U)))
            (trans (sumV-cong {n} (λ U → mv (ind (P (true ∷ U))) β (wprod ω U)))
                   (sumV-scale n β (λ U → ind (P (true ∷ U)) * wprod ω U)))
  where mv : ∀ i a w → i * (a * w) ≡ a * (i * w)
        mv = solve-∀

------------------------------------------------------------------------
-- Nonnegativity and monotonicity

NN : ∀ {n} → Wt n → Set
NN []              = ⊤
NN ((α , β) ∷ ω) = (0ℚ ≤ α × 0ℚ ≤ β) × NN ω

nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
nn* {a} {b} 0≤a 0≤b = QP.nonNegative⁻¹ (a * b) {{QP.nonNeg*nonNeg⇒nonNeg a {{nonNegative 0≤a}} b {{nonNegative 0≤b}}}}

nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
nn+ {a} {b} 0≤a 0≤b = QP.≤-trans (QP.≤-reflexive refl) (QP.+-mono-≤ 0≤a 0≤b)

0≤1 : 0ℚ ≤ 1ℚ
0≤1 = QP.nonNegative⁻¹ 1ℚ

0≤ind : ∀ b → 0ℚ ≤ ind b
0≤ind true  = 0≤1
0≤ind false = QP.≤-refl

wprod-nn : ∀ {n} (ω : Wt n) → NN ω → ∀ U → 0ℚ ≤ wprod ω U
wprod-nn []              _                 []       = 0≤1
wprod-nn ((α , β) ∷ ω) ((a , b) , nω) (false ∷ U) = nn* a (wprod-nn ω nω U)
wprod-nn ((α , β) ∷ ω) ((a , b) , nω) (true ∷ U)  = nn* b (wprod-nn ω nω U)

WS-nn : ∀ {n} (P : Pred n) (ω : Wt n) → NN ω → 0ℚ ≤ WS P ω
WS-nn {zero}  P []              _ = nn* (0≤ind (P [])) 0≤1
WS-nn {suc n} P ((α , β) ∷ ω) ((a , b) , nω) =
  subst (0ℚ ≤_) (sym (WS-step P α β ω)) (nn+ (nn* a (WS-nn (λ S → P (false ∷ S)) ω nω)) (nn* b (WS-nn (λ S → P (true ∷ S)) ω nω)))

ind-mono : ∀ b c → (b ≡ true → c ≡ true) → ind b ≤ ind c
ind-mono false c _ = 0≤ind c
ind-mono true  c f = QP.≤-reflexive (cong ind (sym (f refl)))

-- P ⊑ Q: every member of P is a member of Q.
_⊑ᵖ_ : ∀ {n} → Pred n → Pred n → Set
P ⊑ᵖ Q = ∀ U → P U ≡ true → Q U ≡ true

WS-mono : ∀ {n} {P Q : Pred n} (ω : Wt n) → NN ω → P ⊑ᵖ Q → WS P ω ≤ WS Q ω
WS-mono {n} ω nω le = sumV-mono n (λ U → QP.*-monoʳ-≤-nonNeg (wprod ω U) {{nonNegative (wprod-nn ω nω U)}} (ind-mono _ _ (le U)))

------------------------------------------------------------------------
-- Down-sets

-- U ⊆ V as subsets of [n].
_⊆ᶜ_ : ∀ {n} → Cube n → Cube n → Set
_⊆ᶜ_ {zero}  []           []           = ⊤
_⊆ᶜ_ {suc n} (false ∷ U) (_ ∷ V)       = U ⊆ᶜ V
_⊆ᶜ_ {suc n} (true ∷ U)  (true ∷ V)    = U ⊆ᶜ V
_⊆ᶜ_ {suc n} (true ∷ U)  (false ∷ V)   = ⊥

⊆ᶜ-refl : ∀ {n} (U : Cube n) → U ⊆ᶜ U
⊆ᶜ-refl []           = tt
⊆ᶜ-refl (false ∷ U) = ⊆ᶜ-refl U
⊆ᶜ-refl (true ∷ U)  = ⊆ᶜ-refl U

DownClosed : ∀ {n} → Pred n → Set
DownClosed P = ∀ U V → U ⊆ᶜ V → P V ≡ true → P U ≡ true

-- Both slices of a down-set are down-sets, and the 1-slice lies in the 0-slice.
down₀ : ∀ {n} {P : Pred (suc n)} → DownClosed P → DownClosed (λ S → P (false ∷ S))
down₀ d U V UV = d (false ∷ U) (false ∷ V) UV

down₁ : ∀ {n} {P : Pred (suc n)} → DownClosed P → DownClosed (λ S → P (true ∷ S))
down₁ d U V UV = d (true ∷ U) (true ∷ V) UV

slice-⊑ : ∀ {n} {P : Pred (suc n)} → DownClosed P → (λ S → P (true ∷ S)) ⊑ᵖ (λ S → P (false ∷ S))
slice-⊑ d S = d (false ∷ S) (true ∷ S) (⊆ᶜ-refl S)

∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true {true} {true} _ = refl , refl

true-∧ : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
true-∧ refl refl = refl

down∧ : ∀ {n} {P Q : Pred n} → DownClosed P → DownClosed Q → DownClosed (P ∧ᵖ Q)
down∧ {P = P} {Q = Q} dp dq U V UV h =
  true-∧ (dp U V UV (proj₁ (∧-true h))) (dq U V UV (proj₂ (∧-true h)))

------------------------------------------------------------------------
-- Harris' inequality

private
  -- The algebraic heart: (αa₀+βa₁)(αb₀+βb₁) ≤ (αc₀+βc₁)(αT+βT).
  harris-step : ∀ {α β a₀ a₁ b₀ b₁ c₀ c₁ T} → 0ℚ ≤ α → 0ℚ ≤ β → a₁ ≤ a₀ → b₁ ≤ b₀ →
    a₀ * b₀ ≤ c₀ * T → a₁ * b₁ ≤ c₁ * T →
    (α * a₀ + β * a₁) * (α * b₀ + β * b₁) ≤ (α * c₀ + β * c₁) * (α * T + β * T)
  harris-step {α} {β} {a₀} {a₁} {b₀} {b₁} {c₀} {c₁} {T} 0≤α 0≤β a₁≤a₀ b₁≤b₀ ih₀ ih₁ =
    QP.≤-trans lhs≤mid (QP.≤-trans mid≤ (QP.≤-reflexive (ring α β c₀ c₁ T)))
    where
    ident : ∀ α β a₀ a₁ b₀ b₁ → ((α * a₀ + β * a₁) * (α * b₀ + β * b₁)) + ((α * β) * ((a₀ - a₁) * (b₀ - b₁)))
            ≡ (α + β) * (α * (a₀ * b₀) + β * (a₁ * b₁))
    ident = solve-∀
    ring : ∀ α β c₀ c₁ T → (α + β) * (α * (c₀ * T) + β * (c₁ * T)) ≡ (α * c₀ + β * c₁) * (α * T + β * T)
    ring = solve-∀
    L = (α * a₀ + β * a₁) * (α * b₀ + β * b₁)
    M = (α + β) * (α * (a₀ * b₀) + β * (a₁ * b₁))
    D = (α * β) * ((a₀ - a₁) * (b₀ - b₁))
    0≤D : 0ℚ ≤ D
    0≤D = nn* (nn* 0≤α 0≤β) (nn* (diff-nn a₁≤a₀) (diff-nn b₁≤b₀))
      where diff-nn : ∀ {x y} → x ≤ y → 0ℚ ≤ y - x
            diff-nn {x} {y} le = QP.≤-trans (QP.≤-reflexive (sym (QP.+-inverseʳ x))) (QP.+-monoˡ-≤ (Q.- x) le)
    eq : L + D ≡ M
    eq = ident α β a₀ a₁ b₀ b₁
    lhs≤mid : L ≤ M
    lhs≤mid = QP.≤-trans (QP.≤-reflexive (sym (QP.+-identityʳ L))) (QP.≤-trans (QP.+-monoʳ-≤ L 0≤D) (QP.≤-reflexive eq))
    mid≤ : M ≤ (α + β) * (α * (c₀ * T) + β * (c₁ * T))
    mid≤ = QP.*-monoˡ-≤-nonNeg (α + β) {{nonNegative (nn+ 0≤α 0≤β)}}
             (QP.+-mono-≤ (QP.*-monoˡ-≤-nonNeg α {{nonNegative 0≤α}} ih₀) (QP.*-monoˡ-≤-nonNeg β {{nonNegative 0≤β}} ih₁))

-- Harris–Kleitman: down-sets are positively correlated under product weights.
harris : ∀ {n} (ω : Wt n) → NN ω → (P Q : Pred n) → DownClosed P → DownClosed Q →
  WS P ω * WS Q ω ≤ WS (P ∧ᵖ Q) ω * WS ⊤ᵖ ω
harris {zero}  []              _ P Q _ _ = QP.≤-reflexive (cases (P []) (Q []))
  where cases : ∀ p q → (ind p * 1ℚ) * (ind q * 1ℚ) ≡ (ind (p ∧ q) * 1ℚ) * (ind true * 1ℚ)
        cases true  true  = refl
        cases true  false = refl
        cases false true  = refl
        cases false false = refl
harris {suc n} ((α , β) ∷ ω) ((0≤α , 0≤β) , nω) P Q dp dq =
  subst₂ _≤_ (cong₂ _*_ (sym (WS-step P α β ω)) (sym (WS-step Q α β ω)))
             (cong₂ _*_ (sym (WS-step (P ∧ᵖ Q) α β ω)) (sym (WS-step ⊤ᵖ α β ω)))
    (harris-step 0≤α 0≤β
       (WS-mono ω nω (slice-⊑ dp)) (WS-mono ω nω (slice-⊑ dq))
       (harris ω nω (λ S → P (false ∷ S)) (λ S → Q (false ∷ S)) (down₀ dp) (down₀ dq))
       (harris ω nω (λ S → P (true ∷ S)) (λ S → Q (true ∷ S)) (down₁ dp) (down₁ dq)))
  where open import Relation.Binary.PropositionalEquality using (subst₂)

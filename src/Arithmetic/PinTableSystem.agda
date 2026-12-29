{-# OPTIONS --safe --without-K #-}
-- The rational systems of the finite pin table (R12-GLN-CAMPAIGN §3, "Finally enumerate the
-- finitely many supports and winning targets").
--
-- Unknowns: one rational value vᵢ for each of n classes.  A diagram lists
--   * the unit index i0 (v i0 = 0) and a distinguished index iD (v iD ≥ L),
--   * upper bounds vᵢ ≤ u,
--   * sums (i,j,k): v k = v i + v j,
--   * finite rules (x,r) → {(yₗ,sₗ)}: v x ≤ r + (v yⱼ − sⱼ) for the winning target j.
-- A choice is a support σ (which classes are bounded below) and a winning target for each rule
-- (nothing for an unbounded left side).  The system of a choice keeps the rows of bounded
-- classes.  An inconsistent choice (unit or iD unbounded, a sum whose support is not
-- σ k = σ i ∧ σ j, a bounded rule left side without a bounded winner) contributes the
-- unsatisfiable row 0 ≤ −1, so exact solutions occur only for consistent choices.
-- `choices` lists every choice (`choices-complete`).
module Arithmetic.PinTableSystem where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; allFin; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-allFin; ∈-map⁺; ∈-cartesianProductWith⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; -_)
open import Data.Vec.Base as Vec using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (refl)

open import Arithmetic.FarkasComplete using (Row; row; 0ᵛ)
open import Arithmetic.FarkasLinRows

record Rule (n : ℕ) : Set where
  field
    k  : ℕ
    xi : Fin n
    r  : ℚ
    yi : Fin k → Fin n
    ss : Fin k → ℚ

record Diagram (n : ℕ) : Set where
  field
    i0 iD : Fin n
    L     : ℚ
    highs : List (Fin n × ℚ)
    sums  : List (Fin n × Fin n × Fin n)
    rules : List (Rule n)

-- Winning target of a rule.
Win : ∀ {n} → Rule n → Set
Win ρ = Maybe (Fin (Rule.k ρ))

Wins : ∀ {n} → List (Rule n) → Set
Wins rs = All Win rs

Support : ℕ → Set
Support n = Vec Bool n

module _ {n : ℕ} (D : Diagram n) where
  open Diagram D

  bad : Row n
  bad = row 0ᵛ (- 1ℚ)

  fixed0 : Bool → Fin n → List (Row n)
  fixed0 true i = row3 1ℚ i 0ℚ i 0ℚ i 0ℚ ∷ row3 (- 1ℚ) i 0ℚ i 0ℚ i 0ℚ ∷ []
  fixed0 false _ = bad ∷ []

  lowRow : Bool → List (Row n)
  lowRow true = row3 (- 1ℚ) iD 0ℚ iD 0ℚ iD (- L) ∷ []
  lowRow false = bad ∷ []

  highRow : Bool → Fin n × ℚ → List (Row n)
  highRow true (i , u) = row3 1ℚ i 0ℚ i 0ℚ i u ∷ []
  highRow false _ = []

  -- Sum (i,j,k) with supports si, sj, sk.
  sumRow : Bool → Bool → Bool → Fin n → Fin n → Fin n → List (Row n)
  sumRow true  true  true  i j k = row3 1ℚ i 1ℚ j (- 1ℚ) k 0ℚ ∷ row3 (- 1ℚ) i (- 1ℚ) j 1ℚ k 0ℚ ∷ []
  sumRow true  true  false _ _ _ = bad ∷ []
  sumRow true  false true  _ _ _ = bad ∷ []
  sumRow true  false false _ _ _ = []
  sumRow false _     true  _ _ _ = bad ∷ []
  sumRow false _     false _ _ _ = []

  -- Rule with support of the left side, of the chosen winner.
  ruleRow : (ρ : Rule n) → Bool → Win ρ → (Fin (Rule.k ρ) → Bool) → List (Row n)
  ruleRow ρ true  nothing  _ = bad ∷ []
  ruleRow ρ false nothing  _ = []
  ruleRow ρ false (just j) _ = []
  ruleRow ρ true  (just j) sy with sy j
  ... | true  = row3 1ℚ (Rule.xi ρ) (- 1ℚ) (Rule.yi ρ j) 0ℚ (Rule.xi ρ) (Rule.r ρ + - Rule.ss ρ j) ∷ []
  ... | false = bad ∷ []

  ruleRows : (σ : Support n) → (rs : List (Rule n)) → Wins rs → List (Row n)
  ruleRows σ [] All.[] = []
  ruleRows σ (ρ ∷ rs) (w All.∷ ws) =
    ruleRow ρ (lookup σ (Rule.xi ρ)) w (λ l → lookup σ (Rule.yi ρ l)) ++ ruleRows σ rs ws

  highRows : Support n → List (Fin n × ℚ) → List (Row n)
  highRows σ [] = []
  highRows σ ((i , u) ∷ hs) = highRow (lookup σ i) (i , u) ++ highRows σ hs

  sumRows : Support n → List (Fin n × Fin n × Fin n) → List (Row n)
  sumRows σ [] = []
  sumRows σ ((i , j , k) ∷ ss) = sumRow (lookup σ i) (lookup σ j) (lookup σ k) i j k ++ sumRows σ ss

  system : Support n → Wins rules → List (Row n)
  system σ ws =
    fixed0 (lookup σ i0) i0 ++ lowRow (lookup σ iD) ++
    highRows σ highs ++ sumRows σ sums ++ ruleRows σ rules ws

-- All supports and all winning targets.
private
  consS : ∀ {n} → Bool → Support n → Support (ℕ.suc n)
  consS b σ = b Vec.∷ σ

  consW : ∀ {n} {ρ : Rule n} {rs} → Win ρ → Wins rs → Wins (ρ ∷ rs)
  consW w ws = w All.∷ ws

bools : List Bool
bools = true ∷ false ∷ []

bools-complete : ∀ b → b ∈ bools
bools-complete true = here refl
bools-complete false = there (here refl)

supports : ∀ n → List (Support n)
supports ℕ.zero = (Vec.[]) ∷ []
supports (ℕ.suc n) = cartesianProductWith consS bools (supports n)

supports-complete : ∀ {n} (σ : Support n) → σ ∈ supports n
supports-complete Vec.[] = here refl
supports-complete (b Vec.∷ σ) = ∈-cartesianProductWith⁺ consS (bools-complete b) (supports-complete σ)

wins1 : ∀ {n} (ρ : Rule n) → List (Win ρ)
wins1 ρ = nothing ∷ map just (allFin (Rule.k ρ))

wins1-complete : ∀ {n} {ρ : Rule n} (w : Win ρ) → w ∈ wins1 ρ
wins1-complete nothing = here refl
wins1-complete (just j) = there (∈-map⁺ just (∈-allFin j))

allWins : ∀ {n} (rs : List (Rule n)) → List (Wins rs)
allWins [] = (All.[]) ∷ []
allWins (ρ ∷ rs) = cartesianProductWith consW (wins1 ρ) (allWins rs)

allWins-complete : ∀ {n} {rs : List (Rule n)} (ws : Wins rs) → ws ∈ allWins rs
allWins-complete All.[] = here refl
allWins-complete {n} {rs = ρ ∷ rs} (w All.∷ ws) = ∈-cartesianProductWith⁺ consW (wins1-complete {n} {ρ} w) (allWins-complete {n} ws)

choices : ∀ {n} (D : Diagram n) → List (Support n × Wins (Diagram.rules D))
choices {n} D = cartesianProductWith _,_ (supports n) (allWins (Diagram.rules D))

choices-complete : ∀ {n} (D : Diagram n) (c : Support n × Wins (Diagram.rules D)) → c ∈ choices D
choices-complete D (σ , ws) = ∈-cartesianProductWith⁺ _,_ (supports-complete σ) (allWins-complete ws)

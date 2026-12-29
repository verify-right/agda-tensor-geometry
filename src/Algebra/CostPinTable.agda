{-# OPTIONS --safe --without-K #-}
-- Exact finite pin table (R12-GLN-CAMPAIGN §3, "Finite theorem").
--
-- Let R0 be a cost relation on a commutative monoid with a supplied upper cost for each class.
-- Take finitely many classes xs i with
--   * a unit class (xs i0 ≈ ε), bounded below by 0 in the saturation of R0,
--   * a distinguished class xs iD bounded below by L in the saturation of R0,
--   * upper costs C0 (xs i) u,
--   * sums xs k ≈ xs i ∙ xs j,
--   * finite rules (xs x, r) → {(xs yₗ, sₗ)} valid for all catalysts in R0.
-- Then the rational system of some support σ and some winning targets (Arithmetic.PinTableSystem)
-- has an exact solution v: v i0 = 0, v iD ≥ L, v i ≤ u for bounded classes, v k = v i + v j for
-- sums, v x − r ≤ v yⱼ − sⱼ for the winning target j of each rule with bounded left side.
-- The rows of inconsistent choices are unsatisfiable, so the solved choice is consistent.
-- No excluded middle, global functional or compactness is used.
--
-- Proof.  Under ¬¬ pin the distinguished class (`pin-step-req`), the unit and all xs i
-- (Algebra.CostPinTower).  In the final relation, for every ε > 0 the brackets of
-- Algebra.CostFiniteTable.entries give an ε-relaxed solution of the system of the support they
-- determine (Algebra.CostPinTableRelax.relaxed-of-entries).  Arithmetic.FarkasEnum.exact-of-¬¬enum
-- takes the finite union over all choices.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostPinTable {c ℓ p} (M : CommutativeMonoid c ℓ) (R0 : CostRelation M p) where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁺; ∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; ½; _+_; _*_; _<_; Positive; positive)
open import Data.Rational.Properties using (<⇒≤; positive⁻¹; pos*pos⇒pos; ≤-refl)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open CommutativeMonoid M using (Carrier; _∙_; ε; _≈_)
open CostRelation R0 using () renaming (C to C0)
import Algebra.CostSatLift as SL
import Algebra.CostFiniteTable as FT
import Algebra.CostPinTower as PT
import Algebra.CostPSaturation as PS
import Algebra.CostPinTableRelax as RX
open import Arithmetic.PinTableSystem
open import Arithmetic.FarkasComplete using (Row; Sat)
open import Arithmetic.FarkasRobust using (SatRelax)
open import Arithmetic.FarkasEnum using (exact-of-¬¬enum; Relaxed)

module _ {n} (xs : Fin n → Carrier) (D : Diagram n) where
  open Diagram D

  record Input : Set (c ⊔ˡ ℓ ⊔ˡ p) where
    field
      cost0  : ∀ x → Σ ℚ (C0 x)
      unitEq : xs i0 ≈ ε
      ulb0   : Saturation.LowerBound M R0 ε 0ℚ
      Dlb0   : Saturation.LowerBound M R0 (xs iD) L
      highOk : ∀ {i u} → (i , u) ∈ highs → C0 (xs i) u
      sumOk  : ∀ {i j k} → (i , j , k) ∈ sums → xs k ≈ xs i ∙ xs j
      ruleOk : ∀ {ρ} → ρ ∈ rules → SL.Valid M R0 {Rule.k ρ} (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ)

  -- ε-relaxed solutions exist, not-not.
  module _ (I : Input) where
    open Input I

    private
      δ-pos : ∀ eps → 0ℚ < eps → 0ℚ < ½ * eps
      δ-pos eps 0<eps = positive⁻¹ (½ * eps) {{pos*pos⇒pos ½ eps {{positive 0<eps}}}}

      halves : ∀ e → ½ * e + ½ * e ≡ e
      halves = solve-∀

    open PT M R0 using (base; pin-step; pin-step-req; Tower; pin-list)

    -- Start tower: D pinned with its lower bound, then the unit.
    R1 : CostRelation M (c ⊔ˡ p)
    R1 = PS.PSat.saturationP M R0 {xs iD} {L} {proj₁ (cost0 (xs iD))} Dlb0 (proj₂ (cost0 (xs iD)))
    T1 : Tower R1 (xs iD ∷ []) ((xs iD , L) ∷ [])
    T1 = pin-step-req R0 {a = xs iD} {s0 = L} {u0 = proj₁ (cost0 (xs iD))} (base ulb0) Dlb0 (proj₂ (cost0 (xs iD)))
    R2 : CostRelation M (c ⊔ˡ p)
    R2 = PS.PSat.saturationP M R1 {ε} {0ℚ} {0ℚ} (Tower.ulb T1) (CostRelation.unit R1)
    T2 : Tower R2 (ε ∷ xs iD ∷ []) ((xs iD , L) ∷ [])
    T2 = pin-step R1 {a = ε} {s0 = 0ℚ} {u0 = 0ℚ} T1 (Tower.ulb T1) (CostRelation.unit R1)

    approx : ∀ eps → 0ℚ < eps → ¬¬ (∃ λ c → c ∈ choices D × Relaxed eps (system D (proj₁ c) (proj₂ c)))
    approx eps 0<eps = ¬¬-bind (pin-list cost0 R2 T2 (tabulate xs)) go
      where
        δ = ½ * eps
        0<δ = δ-pos eps 0<eps
        go : Σ (CostRelation M (c ⊔ˡ p)) (λ R'' → Tower R'' (tabulate xs ++ ε ∷ xs iD ∷ []) ((xs iD , L) ∷ []))
           → ¬¬ (∃ λ c → c ∈ choices D × Relaxed eps (system D (proj₁ c) (proj₂ c)))
        go (R'' , T) = ¬¬-map fin (FT.entries M R'' cost'' xs 1 δ 0<δ)
          where
            module X = RX M R''
            cost'' : ∀ x → Σ ℚ (CostRelation.C R'' x)
            cost'' x = proj₁ (cost0 x) , Tower.cont T (proj₂ (cost0 x))
            pinned'' : ∀ {i s} → Saturation.LowerBound M R'' (xs i) s → Saturation.Pinned M R'' (xs i)
            pinned'' {i} {s} lb with Tower.pins T (∈-++⁺ˡ (∈-tabulate⁺ i))
            ... | inj₁ un = ⊥-elim (X.unb-lb un lb)
            ... | inj₂ (_ , _ , pn) = pn
            Hy : RX.Hyp M R'' xs D
            Hy = record
              { cost = cost''
              ; pinned = pinned''
              ; unitEq = unitEq
              ; ulb = Tower.ulb T
              ; Dlb = Tower.lbs T (here refl)
              ; highOk = λ m → Tower.cont T (highOk m)
              ; sumOk = sumOk
              ; ruleOk = λ {ρ} m → SL.valid-sat M R'' {Rule.k ρ} {xs (Rule.xi ρ)} {Rule.r ρ} {λ l → xs (Rule.yi ρ l)} {Rule.ss ρ}
                  (Tower.valid T {Rule.k ρ} {xs (Rule.xi ρ)} {Rule.r ρ} {λ l → xs (Rule.yi ρ l)} {Rule.ss ρ} (ruleOk m))
              }
            fin : (∀ i → FT.Entry M R'' (xs i) 1 δ) → _
            fin E = (X.σ Hy δ eps (halves eps) (<⇒≤ 0<δ) E , X.winsOf Hy δ eps (halves eps) (<⇒≤ 0<δ) E (Diagram.rules D))
                  , choices-complete D _ , _ , λ {r} m → All.lookup (X.relaxed-of-entries Hy δ eps (halves eps) (<⇒≤ 0<δ) E) m

    -- Exact finite pin table.
    pin-table : ∃ λ c → c ∈ choices D × ∃ λ v → All (Sat v) (system D (proj₁ c) (proj₂ c))
    pin-table = exact-of-¬¬enum (λ c → system D (proj₁ c) (proj₂ c)) (choices D) approx

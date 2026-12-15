{-# OPTIONS --safe --without-K #-}
-- Approximate lifts of an interval of a valued lattice.
--
-- Let B ≤ M in a lattice L with valuation v, and f : L → L′ a monotone map into a lattice
-- with valuation v′ that preserves meets of elements of the interval [B, M] and satisfies,
-- for each S in the interval, the length law with a residual r S ∈ ℕ:
--     v′ (f S) + v B = v S + r S ,     r S ≤ η.
-- (Additively: v′(f S) = v S − v B + r S, with no truncated subtraction.)
-- Results:
--   * relative sizes: rel′ (f S) (f T) + r (S ∧ T) = rel S T + r S, so the distortion
--     is at most η in each direction (not 2η);
--   * joins: v′ (f (S ∨ T)) + r S + r T = v′ (f S ∨ f T) + r (S ∨ T) + r (S ∧ T), so the defect
--     v′ (f (S ∨ T)) − v′ (f S ∨ f T) ≥ 0 is at most 2η, and is 0 when η = 0.
-- Source: `lift_length_bounds` (RationalAbc/LocalEstimate/LiftLength.lean) and
-- Edition/P/Auxiliary/I/IntervalSubmodulesAndFiltrations.lean in alpoge-lean-deobfuscated
-- (revision a642af06, reading edition). This is a finite reconstruction of the lattice-level
-- bookkeeping with ℕ-valued lengths; it does not include the arithmetic context of the source.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.ApproxLift {c ℓ₁ ℓ₂ c′ ℓ₁′ ℓ₂′}
  (L : Lattice c ℓ₁ ℓ₂) (L′ : Lattice c′ ℓ₁′ ℓ₂′) where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; _+_; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
import Lattice.Valued L as V
import Lattice.Valued L′ as V′
private
  module A = Lattice L
  module B′ = Lattice L′
  open import Data.Nat.Solver using (module +-*-Solver)

module _ (VA : V.Valuation) (VB : V′.Valuation) (Bot Top : A.Carrier) where
  private
    v  = V.Valuation.val VA
    v′ = V′.Valuation.val VB

  In : A.Carrier → Set ℓ₂
  In S = (Bot A.≤ S) × (S A.≤ Top)

  record ApproxLift (f : A.Carrier → B′.Carrier) (r : A.Carrier → ℕ) (η : ℕ) : Set (c ⊔ ℓ₂ ⊔ ℓ₁′ ⊔ ℓ₂′) where
    field
      mono   : ∀ {S T} → S A.≤ T → f S B′.≤ f T
      meet   : ∀ {S T} → In S → In T → f (S A.∧ T) B′.≈ (f S B′.∧ f T)
      length : ∀ {S} → In S → v′ (f S) + v Bot ≡ v S + r S
      bound  : ∀ {S} → In S → r S ≤ₙ η

  -- Arithmetic of the relative-size identity.
  distortion-nat : ∀ X Z y w b rs rm → X + b ≡ y + rs → Z + b ≡ w + rm → Z ≤ₙ X → w ≤ₙ y →
    (X ∸ Z) + rm ≡ (y ∸ w) + rs
  distortion-nat X Z y w b rs rm hX hZ ZX wy = +-cancelʳ-≡ w _ _ (P.trans lhs (P.trans mid rhs))
    where
    open P.≡-Reasoning
    open +-*-Solver
    d = X ∸ Z
    e = y ∸ w
    dZ : d + Z ≡ X
    dZ = m∸n+n≡m ZX
    ew : e + w ≡ y
    ew = m∸n+n≡m wy
    lhs : (d + rm) + w ≡ d + (w + rm)
    lhs = solve 3 (λ d rm w → (d :+ rm) :+ w := d :+ (w :+ rm)) P.refl d rm w
    mid : d + (w + rm) ≡ (e + w) + rs
    mid = begin
      d + (w + rm) ≡⟨ P.cong (d +_) (P.sym hZ) ⟩
      d + (Z + b)  ≡⟨ P.sym (+-assoc d Z b) ⟩
      (d + Z) + b  ≡⟨ P.cong (_+ b) dZ ⟩
      X + b        ≡⟨ hX ⟩
      y + rs       ≡⟨ P.cong (_+ rs) (P.sym ew) ⟩
      (e + w) + rs ∎
    rhs : (e + w) + rs ≡ (e + rs) + w
    rhs = solve 3 (λ e w rs → (e :+ w) :+ rs := (e :+ rs) :+ w) P.refl e w rs

  -- Arithmetic of the join defect.
  join-nat : ∀ M′ rS rT J r∨ r∧ N c0 a b vS vT v∨ v∧ →
    a + c0 ≡ vS + rS → b + c0 ≡ vT + rT → M′ + c0 ≡ v∨ + r∨ → N + c0 ≡ v∧ + r∧ →
    v∨ + v∧ ≡ vS + vT → J + N ≡ a + b → (M′ + rS) + rT ≡ (J + r∨) + r∧
  join-nat M′ rS rT J r∨ r∧ N c0 a b vS vT v∨ v∧ hA hB hM hN modA modB =
    +-cancelʳ-≡ (N + (c0 + c0)) _ _ (begin
      ((M′ + rS) + rT) + (N + (c0 + c0))
        ≡⟨ solve 6 (λ M rS rT N c0 d → ((M :+ rS) :+ rT) :+ (N :+ (c0 :+ c0)) := ((M :+ c0) :+ (N :+ c0)) :+ (rS :+ rT)) P.refl M′ rS rT N c0 c0 ⟩
      ((M′ + c0) + (N + c0)) + (rS + rT)
        ≡⟨ P.cong₂ (λ x y → (x + y) + (rS + rT)) hM hN ⟩
      ((v∨ + r∨) + (v∧ + r∧)) + (rS + rT)
        ≡⟨ solve 6 (λ v∨ r∨ v∧ r∧ rS rT → ((v∨ :+ r∨) :+ (v∧ :+ r∧)) :+ (rS :+ rT) := (v∨ :+ v∧) :+ (((r∨ :+ r∧) :+ rS) :+ rT)) P.refl v∨ r∨ v∧ r∧ rS rT ⟩
      (v∨ + v∧) + (((r∨ + r∧) + rS) + rT)
        ≡⟨ P.cong (_+ (((r∨ + r∧) + rS) + rT)) modA ⟩
      (vS + vT) + (((r∨ + r∧) + rS) + rT)
        ≡⟨ solve 6 (λ vS vT r∨ r∧ rS rT → (vS :+ vT) :+ (((r∨ :+ r∧) :+ rS) :+ rT) := ((vS :+ rS) :+ (vT :+ rT)) :+ (r∨ :+ r∧)) P.refl vS vT r∨ r∧ rS rT ⟩
      ((vS + rS) + (vT + rT)) + (r∨ + r∧)
        ≡⟨ P.cong₂ (λ x y → (x + y) + (r∨ + r∧)) (P.sym hA) (P.sym hB) ⟩
      ((a + c0) + (b + c0)) + (r∨ + r∧)
        ≡⟨ solve 5 (λ a b c0 r∨ r∧ → ((a :+ c0) :+ (b :+ c0)) :+ (r∨ :+ r∧) := (a :+ b) :+ ((c0 :+ c0) :+ (r∨ :+ r∧))) P.refl a b c0 r∨ r∧ ⟩
      (a + b) + ((c0 + c0) + (r∨ + r∧))
        ≡⟨ P.cong (_+ ((c0 + c0) + (r∨ + r∧))) (P.sym modB) ⟩
      (J + N) + ((c0 + c0) + (r∨ + r∧))
        ≡⟨ solve 5 (λ J N c0 r∨ r∧ → (J :+ N) :+ ((c0 :+ c0) :+ (r∨ :+ r∧)) := ((J :+ r∨) :+ r∧) :+ (N :+ (c0 :+ c0))) P.refl J N c0 r∨ r∧ ⟩
      ((J + r∨) + r∧) + (N + (c0 + c0)) ∎)
    where
    open P.≡-Reasoning
    open +-*-Solver

  In-∧ : ∀ {S T} → In S → In T → In (S A.∧ T)
  In-∧ (lS , uS) (lT , uT) = A.∧-greatest lS lT , A.trans (A.x∧y≤x _ _) uS

  In-∨ : ∀ {S T} → In S → In T → In (S A.∨ T)
  In-∨ (lS , uS) (lT , uT) = A.trans lS (A.x≤x∨y _ _) , A.∨-least uS uT

  module _ {f : A.Carrier → B′.Carrier} {r : A.Carrier → ℕ} {η : ℕ} (AL : ApproxLift f r η) where
    open ApproxLift AL

    -- v′ of the lifted meet equals v′ of the meet of the lifts.
    v′-meet : ∀ {S T} → In S → In T → v′ (f (S A.∧ T)) ≡ v′ (f S B′.∧ f T)
    v′-meet hS hT = V′.val-cong VB (meet hS hT)

    rel-distortion : ∀ {S T} → In S → In T →
      V′.rel VB (f S) (f T) + r (S A.∧ T) ≡ V.rel VA S T + r S
    rel-distortion {S} {T} hS hT =
      P.subst₂ (λ x y → x + r (S A.∧ T) ≡ y + r S)
        (P.sym (P.trans (V′.rel-meet VB (f S) (f T)) (P.cong (v′ (f S) ∸_) (P.sym (v′-meet hS hT)))))
        (P.sym (V.rel-meet VA S T))
        (distortion-nat (v′ (f S)) (v′ (f (S A.∧ T))) (v S) (v (S A.∧ T)) (v Bot) (r S) (r (S A.∧ T))
          (length hS) (length (In-∧ hS hT))
          (V′.Valuation.val-mono VB (mono (A.x∧y≤x S T)))
          (V.Valuation.val-mono VA (A.x∧y≤x S T)))

    rel-distortion-≤ : ∀ {S T} → In S → In T →
      (V′.rel VB (f S) (f T) ≤ₙ V.rel VA S T + η) × (V.rel VA S T ≤ₙ V′.rel VB (f S) (f T) + η)
    rel-distortion-≤ {S} {T} hS hT = up , down
      where
      eq = rel-distortion hS hT
      up : V′.rel VB (f S) (f T) ≤ₙ V.rel VA S T + η
      up = ≤-trans (m≤m+n _ (r (S A.∧ T))) (≤-trans (≤-reflexive eq) (+-monoʳ-≤ _ (bound hS)))
      down : V.rel VA S T ≤ₙ V′.rel VB (f S) (f T) + η
      down = ≤-trans (m≤m+n _ (r S)) (≤-trans (≤-reflexive (P.sym eq)) (+-monoʳ-≤ _ (bound (In-∧ hS hT))))

    -- The lift of a join dominates the join of the lifts; the defect is r S + r T ... below.
    join-defect : ∀ {S T} → In S → In T →
      (v′ (f (S A.∨ T)) + r S) + r T ≡ (v′ (f S B′.∨ f T) + r (S A.∨ T)) + r (S A.∧ T)
    join-defect {S} {T} hS hT =
      join-nat (v′ (f (S A.∨ T))) (r S) (r T) (v′ (f S B′.∨ f T)) (r (S A.∨ T)) (r (S A.∧ T))
        (v′ (f (S A.∧ T))) (v Bot) (v′ (f S)) (v′ (f T)) (v S) (v T) (v (S A.∨ T)) (v (S A.∧ T))
        (length hS) (length hT) (length (In-∨ hS hT)) (length (In-∧ hS hT))
        (V.Valuation.modular VA S T)
        (P.trans (P.cong (λ x → v′ (f S B′.∨ f T) + x) (v′-meet hS hT)) (V′.Valuation.modular VB (f S) (f T)))

    join-≤ : ∀ {S T} → (f S B′.∨ f T) B′.≤ f (S A.∨ T)
    join-≤ {S} {T} = B′.∨-least (mono (A.x≤x∨y S T)) (mono (A.y≤x∨y S T))

    -- Two-sided bound on the join defect: 0 ≤ v′(f(S ∨ T)) − v′(f S ∨ f T) ≤ 2η.
    join-defect-≤ : ∀ {S T} → In S → In T →
      (v′ (f S B′.∨ f T) ≤ₙ v′ (f (S A.∨ T))) × (v′ (f (S A.∨ T)) ≤ₙ v′ (f S B′.∨ f T) + (η + η))
    join-defect-≤ {S} {T} hS hT = V′.Valuation.val-mono VB join-≤ , upper
      where
      eq = join-defect hS hT
      upper : v′ (f (S A.∨ T)) ≤ₙ v′ (f S B′.∨ f T) + (η + η)
      upper = ≤-trans (≤-trans (m≤m+n _ (r S)) (m≤m+n _ (r T)))
        (≤-trans (≤-reflexive eq)
          (≤-trans (+-mono-≤ (+-monoʳ-≤ _ (bound (In-∨ hS hT))) (bound (In-∧ hS hT)))
                   (≤-reflexive (+-assoc _ η η))))

    -- Exact lengths (η = 0) preserve joins, provided the target valuation is strict.
    join-exact : η ≡ 0 → V′.Strict VB → ∀ {S T} → In S → In T → (f S B′.∨ f T) B′.≈ f (S A.∨ T)
    join-exact P.refl strict {S} {T} hS hT = strict join-≤ (≤-antisym lower upper)
      where
      d = join-defect-≤ hS hT
      lower = proj₁ d
      upper : v′ (f (S A.∨ T)) ≤ₙ v′ (f S B′.∨ f T)
      upper = ≤-trans (proj₂ d) (≤-reflexive (+-identityʳ _))

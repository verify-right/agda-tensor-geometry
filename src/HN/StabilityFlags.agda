{-# OPTIONS --safe --without-K #-}
-- Stability of Harder–Narasimhan flags under a change of degree.
--
-- Setting: a modular ℕ-valued lattice (`Lattice.Valued`) and two integer degrees D₁, D₂ with
-- supermodularity. h₁, h₂ are HN series of D₁, D₂ over the same interval [a, b], with chains
-- F₁, F₂, integer grades gᵢ = Nᵢ·(slope of step i) (Nᵢ = `denom hᵢ`), normalised degrees
-- Kᵢ x = Nᵢ (Dᵢ x − Dᵢ a), and ID_Φ(F, g) = Σⱼ gⱼ (Φ Fⱼ₊₁ − Φ Fⱼ).
--
-- `Main.Both.stability`:   d²(F₁,F₂) ≤ ID_{K₁−K₂}(F₁, g₁) − ID_{K₁−K₂}(F₂, g₂),
-- with d² = Σ mᵢⱼ (g₁ᵢ − g₂ⱼ)² from the joint grades mᵢⱼ of the two chains. Proof: apply
-- `HN.Objective` twice, h₁ against F₂ and h₂ against F₁, and add (`HN.Stability.stability`):
-- the squared norms cancel, d² is symmetric (`Lattice.Polarization.D2-transpose`, with the
-- joint-grade table symmetric by `Sym.m-sym`), and the integrated degrees are additive in Φ.
-- No normalisation is needed for the inequality itself; it is needed for d² to be a distance
-- between filtrations with the same units.
--
-- `Normalised.Result.stability`: with N₁ = k₁+1, N₂ = k₂+1 and N = N₁N₂ (not minimised),
-- D₁ is scaled by N₂ and D₂ by N₁ (`HN.Rescale`), so both flags have grades N·slope and
-- Kᵢ = N (Dᵢ − Dᵢ a). Then, with Δ = D₁ − D₂ and gg₁ = N₂·gradeC h₁, gg₂ = N₁·gradeC h₂,
--     dist² ≤ N · (ID_Δ(F₁, gg₁) − ID_Δ(F₂, gg₂)),
-- stated on the original chains. `lipschitz-bound`: if X² ≤ L2·dist² for the right side X and
-- L2 ≥ 0 (X ≤ L·d in squared form), then dist² ≤ L2, i.e. d ≤ L, without square roots.
-- `Denominator.denom-suc` supplies k₁, k₂ for any two series.
-- Example: `Presentation.F2StabilityExample` (d² = 2 ≤ 4).
-- Source: Cornut §6 (quantitative stability of HN filtrations); here from `HN.Objective`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.StabilityFlags {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Nat.Properties using (+-cancelʳ-≡)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)
open import Finite.SumZ
import Lattice.JointGrade as JG
import Lattice.Polarization as Pol
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg)
open import Data.Product.Base using (_,_; proj₁)
open import Lattice.Valued L using (Strict)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Chainwise L as CW
import HN.Flag L as FL
import HN.GradeOrder L as GO
import HN.Rescale L as RS
import HN.Objective L as Obj
import HN.Stability as St
import HN.Apartment as Ap
import HN.PerturbationBound L as PB
import Lattice.PolarizationZero as Sq
open import Data.Integer.Properties using ()

-- Sums over equal ranges with pointwise equal terms.
sum-cong-len : ∀ {p p′} {f f′ : ℕ → ℤ} → p ≡ p′ → (∀ i → i <ₙ p → f i ≡ f′ i) → sumZ p f ≡ sumZ p′ f′
sum-cong-len PE.refl h = sumZ-cong _ h

D2-cong : ∀ {p p′ q q′} (m m′ : ℕ → ℕ → ℕ) R S R′ S′ (h h′ g g′ : ℕ → ℤ) → p ≡ p′ → q ≡ q′ →
  (∀ i j → i <ₙ p → j <ₙ q → m i j ≡ m′ i j) → (∀ i → i <ₙ p → h i ≡ h′ i) → (∀ j → j <ₙ q → g j ≡ g′ j) →
  Pol.D2 p q m R S h g ≡ Pol.D2 p′ q′ m′ R′ S′ h′ g′
D2-cong m m′ R S R′ S′ h h′ g g′ PE.refl PE.refl em eh eg =
  sumZ-cong _ λ i i<p → sumZ-cong _ λ j j<q →
    PE.cong₂ (λ mm (x , y) → (+ mm) * ((x - y) * (x - y))) (em i j i<p j<q) (PE.cong₂ _,_ (eh i i<p) (eg j j<q))
  where open import Data.Product.Base using (_,_)

-- The joint-grade table of two chains is symmetric (via the balanced identity).
module Sym (V : Valuation) (C F : ℕ → A) (C↑ : ∀ i → C i ≤ C (suc i)) (F↑ : ∀ j → F j ≤ F (suc j)) where
  open Valuation V
  open import Data.Nat.Tactic.RingSolver using () renaming (solve-∀ to solveℕ)

  private
    val-comm : ∀ x y → val (x ∧ y) ≡ val (y ∧ x)
    val-comm x y = Data.Nat.Properties.≤-antisym (val-mono (∧-greatest (x∧y≤y _ _) (x∧y≤x _ _))) (val-mono (∧-greatest (x∧y≤y _ _) (x∧y≤x _ _)))
    e₁ : ∀ u x y → (u ℕ.+ x) ℕ.+ y ≡ u ℕ.+ (x ℕ.+ y)
    e₁ = solveℕ
    e₂ : ∀ v x y → (v ℕ.+ y) ℕ.+ x ≡ v ℕ.+ (x ℕ.+ y)
    e₂ = solveℕ

  m-sym : ∀ i j → JG.Chains.m L V C F C↑ F↑ i j ≡ JG.Chains.m L V F C F↑ C↑ j i
  m-sym i j = +-cancelʳ-≡ (r i (suc j) ℕ.+ r (suc i) j) _ _
    (PE.trans (PE.sym (e₁ (JG.Chains.m L V C F C↑ F↑ i j) (r i (suc j)) (r (suc i) j))) (PE.trans h₁ (PE.trans (PE.sym h₂′) (e₂ (JG.Chains.m L V F C F↑ C↑ j i) (r i (suc j)) (r (suc i) j)))))
    where
    r = JG.Chains.r L V C F C↑ F↑
    r′ = JG.Chains.r L V F C F↑ C↑
    h₁ = JG.Chains.balanced L V C F C↑ F↑ i j
    h₂ = JG.Chains.balanced L V F C F↑ C↑ j i
    h₂′ : JG.Chains.m L V F C F↑ C↑ j i ℕ.+ r (suc i) j ℕ.+ r i (suc j) ≡ r (suc i) (suc j) ℕ.+ r i j
    h₂′ = PE.trans (PE.cong₂ (λ s t → JG.Chains.m L V F C F↑ C↑ j i ℕ.+ s ℕ.+ t)
                      (PE.sym (val-comm (F j) (C (suc i)))) (PE.sym (val-comm (F (suc j)) (C i))))
            (PE.trans h₂ (PE.cong₂ ℕ._+_ (val-comm (F (suc j)) (C (suc i))) (val-comm (F j) (C i))))

------------------------------------------------------------------------
-- Two HN series over the same interval [a, b], for two degree functionals D₁ and D₂.
module Main (V : Valuation)
            (D₁ : A → ℤ) (cong₁ : ∀ {x y} → x ≈ y → D₁ x ≡ D₁ y) (super₁ : ∀ x y → D₁ x + D₁ y ≤ᶻ D₁ (x ∧ y) + D₁ (x ∨ y))
            (D₂ : A → ℤ) (cong₂ : ∀ {x y} → x ≈ y → D₂ x ≡ D₂ y) (super₂ : ∀ x y → D₂ x + D₂ y ≤ᶻ D₂ (x ∧ y) + D₂ (x ∨ y))
            (strict : Strict V) {a b : A} where
  open Valuation V
  module S₁ = Ser.Core V strict D₁ cong₁ super₁
  module S₂ = Ser.Core V strict D₂ cong₂ super₂
  module C₁ = CW.Core V strict D₁ cong₁ super₁
  module C₂ = CW.Core V strict D₂ cong₂ super₂
  module F₁ = FL.Core V strict D₁ cong₁ super₁
  module F₂ = FL.Core V strict D₂ cong₂ super₂
  module G₁ = GO.Core V strict D₁ cong₁ super₁
  module G₂ = GO.Core V strict D₂ cong₂ super₂
  module O₁ = Obj.Core V strict D₁ cong₁ super₁
  module O₂ = Obj.Core V strict D₂ cong₂ super₂

  module Both (h₁ : S₁.HN a b) (h₂ : S₂.HN a b) where
    n₁ = F₁.lenH h₁
    n₂ = F₂.lenH h₂
    Fc₁ = F₁.chainH h₁
    Fc₂ = F₂.chainH h₂
    g₁ = G₁.gradeC h₁
    g₂ = G₂.gradeC h₂

    -- the normalised degrees K = N (D − D a)
    K₁ K₂ Φ : A → ℤ
    K₁ x = + C₁.denom h₁ * (D₁ x - D₁ a)
    K₂ x = + C₂.denom h₂ * (D₂ x - D₂ a)
    Φ x = K₁ x - K₂ x

    -- integrated degree of a graded chain for an arbitrary ℤ-valued Δ
    IDof : (A → ℤ) → ℕ → (ℕ → ℤ) → (ℕ → A) → ℤ
    IDof Δ n g C = sumZ n (λ j → g j * (Δ (C (suc j)) - Δ (C j)))

    -- h₁ against the chain of h₂, and h₂ against the chain of h₁
    module P₁ = O₁.Pairing h₁ Fc₂ (F₂.chain-up h₂)
    module Q₁ = P₁.Graded n₂ g₂
    module E₁ = Q₁.Flag (F₂.chain-lo h₂) (F₂.chain-hi h₂) refl (F₂.chain-end h₂) (G₂.gradeC-desc h₂)
    module P₂ = O₂.Pairing h₂ Fc₁ (F₁.chain-up h₁)
    module Q₂ = P₂.Graded n₁ g₁
    module E₂ = Q₂.Flag (F₁.chain-lo h₁) (F₁.chain-hi h₁) refl (F₁.chain-end h₁) (G₁.gradeC-desc h₁)

    module SY = Sym V Fc₁ Fc₂ (F₁.chain-up h₁) (F₂.chain-up h₂)

    agree₁ : ∀ i → i <ₙ n₁ → g₁ i ≡ F₁.gradeH h₁ i 
    agree₁ i lt = G₁.gradeC-agree h₁ i lt
    agree₂ : ∀ j → j <ₙ n₂ → g₂ j ≡ F₂.gradeH h₂ j
    agree₂ j lt = G₂.gradeC-agree h₂ j lt

    -- squared distance of the two flags, from the joint grades of the chains
    D2eq : E₂.D2 ≡ E₁.D2
    D2eq = PE.sym (PE.trans (Pol.D2-transpose n₁ n₂ P₁.mt P₁.Rk P₁.Sk (F₁.gradeH h₁) g₂)
      (D2-cong (λ j i → P₁.mt i j) P₂.mt P₁.Sk P₁.Rk P₂.Rk P₂.Sk g₂ (F₂.gradeH h₂) (F₁.gradeH h₁) g₁ PE.refl PE.refl
        (λ i j _ _ → SY.m-sym j i) (λ i lt → agree₂ i lt) (λ j lt → PE.sym (agree₁ j lt))))

    -- squared norms agree: each is Σ rank · grade² of one of the two chains
    normF₂≡normH₁ : E₂.normF ≡ E₁.normH
    normF₂≡normH₁ = sumZ-cong n₁ λ j lt → PE.cong (λ t → + P₁.Rk j * t * t) (agree₁ j lt)
      where open import Data.Product.Base using ()

    normH₂≡normF₁ : E₂.normH ≡ E₁.normF
    normH₂≡normF₁ = sumZ-cong n₂ λ i lt → PE.cong (λ t → + P₂.Rk i * t * t) (PE.sym (agree₂ i lt))

    -- integrated degrees: the HN grades may be replaced by the clamped ones
    IDH₁≡ : E₁.IDH ≡ IDof K₁ n₁ g₁ Fc₁
    IDH₁≡ = sumZ-cong n₁ λ i lt → PE.cong (λ t → t * (K₁ (Fc₁ (suc i)) - K₁ (Fc₁ i))) (PE.sym (agree₁ i lt))

    IDH₂≡ : E₂.IDH ≡ IDof K₂ n₂ g₂ Fc₂
    IDH₂≡ = sumZ-cong n₂ λ i lt → PE.cong (λ t → t * (K₂ (Fc₂ (suc i)) - K₂ (Fc₂ i))) (PE.sym (agree₂ i lt))

    IDof-sub : ∀ n g C → IDof Φ n g C ≡ IDof K₁ n g C - IDof K₂ n g C
    IDof-sub n g C = PE.trans (sumZ-cong n λ j _ → r (g j) (K₁ (C (suc j))) (K₂ (C (suc j))) (K₁ (C j)) (K₂ (C j)))
                       (sumZ-sub n (λ j → g j * (K₁ (C (suc j)) - K₁ (C j))) (λ j → g j * (K₂ (C (suc j)) - K₂ (C j))))
      where r : ∀ g x₁ x₂ y₁ y₂ → g * ((x₁ - x₂) - (y₁ - y₂)) ≡ g * (x₁ - y₁) - g * (x₂ - y₂)
            r = solve-∀

    -- Stability: d²(F₁,F₂) ≤ (K₁−K₂)(F₁) − (K₁−K₂)(F₂).
    stability : E₁.D2 ≤ᶻ IDof Φ n₁ g₁ Fc₁ - IDof Φ n₂ g₂ Fc₂
    stability = ≤-trans (St.stability E₁.D2 E₁.normH E₁.normF E₁.IDH Q₁.ID Q₂.ID E₂.IDH E₁.objective-gap gap₂)
      (≤-reflexive (PE.cong₂ _-_ left₁ left₂))
      where
      left₁ : E₁.IDH - Q₂.ID ≡ IDof Φ n₁ g₁ Fc₁
      left₁ = PE.trans (PE.cong (λ t → t - IDof K₂ n₁ g₁ Fc₁) IDH₁≡) (PE.sym (IDof-sub n₁ g₁ Fc₁))
      left₂ : Q₁.ID - E₂.IDH ≡ IDof Φ n₂ g₂ Fc₂
      left₂ = PE.trans (PE.cong (λ t → IDof K₁ n₂ g₂ Fc₂ - t) IDH₂≡) (PE.sym (IDof-sub n₂ g₂ Fc₂))
      gap₂ : E₁.D2 ≤ᶻ (E₁.normH - (+ 2) * Q₂.ID) - (E₁.normF - (+ 2) * E₂.IDH)
      gap₂ = PE.subst₂ _≤ᶻ_ D2eq (PE.cong₂ (λ x y → (x - (+ 2) * Q₂.ID) - (y - (+ 2) * E₂.IDH)) normF₂≡normH₁ normH₂≡normF₁)
               E₂.objective-gap

------------------------------------------------------------------------
-- Common normalisation: N = N₁N₂.  D₁ is scaled by N₂ and D₂ by N₁ (`HN.Rescale`), so that
-- both flags carry the grades N·slope and both normalised degrees equal N·(D − D a).

-- The joint-grade cell depends only on four chain elements.
module Cell (V : Valuation) where
  open Valuation V
  cell : A → A → A → A → ℕ
  cell c₀ c₁ f₀ f₁ = Lattice.Valued.rel L V (c₁ ∧ f₁) ((c₀ ∧ f₁) ∨ (c₁ ∧ f₀))
    where import Lattice.Valued

  cell-cong : ∀ {c₀ c₀′ c₁ c₁′ f₀ f₀′ f₁ f₁′} → c₀ ≡ c₀′ → c₁ ≡ c₁′ → f₀ ≡ f₀′ → f₁ ≡ f₁′ →
              cell c₀ c₁ f₀ f₁ ≡ cell c₀′ c₁′ f₀′ f₁′
  cell-cong PE.refl PE.refl PE.refl PE.refl = PE.refl

  m-cong : ∀ (C C′ F F′ : ℕ → A) C↑ C′↑ F↑ F′↑ i j → C i ≡ C′ i → C (suc i) ≡ C′ (suc i) → F j ≡ F′ j → F (suc j) ≡ F′ (suc j) →
           JG.Chains.m L V C F C↑ F↑ i j ≡ JG.Chains.m L V C′ F′ C′↑ F′↑ i j
  m-cong C C′ F F′ C↑ C′↑ F↑ F′↑ i j e₀ e₁ f₀ f₁ = cell-cong e₀ e₁ f₀ f₁

module Normalised (V : Valuation) (strict : Strict V)
            (D₁ : A → ℤ) (cong₁ : ∀ {x y} → x ≈ y → D₁ x ≡ D₁ y) (super₁ : ∀ x y → D₁ x + D₁ y ≤ᶻ D₁ (x ∧ y) + D₁ (x ∨ y))
            (D₂ : A → ℤ) (cong₂ : ∀ {x y} → x ≈ y → D₂ x ≡ D₂ y) (super₂ : ∀ x y → D₂ x + D₂ y ≤ᶻ D₂ (x ∧ y) + D₂ (x ∨ y))
            (k₁ k₂ : ℕ) {a b : A} where
  open Valuation V
  open Cell V
  module S₁ = Ser.Core V strict D₁ cong₁ super₁
  module S₂ = Ser.Core V strict D₂ cong₂ super₂
  module C₁ = CW.Core V strict D₁ cong₁ super₁
  module C₂ = CW.Core V strict D₂ cong₂ super₂
  module F₁ = FL.Core V strict D₁ cong₁ super₁
  module F₂ = FL.Core V strict D₂ cong₂ super₂
  module G₁ = GO.Core V strict D₁ cong₁ super₁
  module G₂ = GO.Core V strict D₂ cong₂ super₂
  module R₁ = RS.Core V strict D₁ cong₁ super₁ k₂   -- D₁ · N₂
  module R₂ = RS.Core V strict D₂ cong₂ super₂ k₁   -- D₂ · N₁
  module M = Main V R₁.D′ R₁.D′-cong R₁.D′-super R₂.D′ R₂.D′-cong R₂.D′-super strict {a} {b}

  N : ℤ
  N = (+ suc k₁) * (+ suc k₂)

  Δ : A → ℤ
  Δ x = D₁ x - D₂ x

  module Result (h₁ : S₁.HN a b) (h₂ : S₂.HN a b)
                (e₁ : C₁.denom h₁ ≡ suc k₁) (e₂ : C₂.denom h₂ ≡ suc k₂) where
    h₁′ = R₁.scale-top h₁
    h₂′ = R₂.scale-top h₂
    module B = M.Both h₁′ h₂′
    n₁ = F₁.lenH h₁
    n₂ = F₂.lenH h₂
    Fc₁ = F₁.chainH h₁
    Fc₂ = F₂.chainH h₂
    -- grades N·slope of the two flags
    gg₁ gg₂ : ℕ → ℤ
    gg₁ i = + suc k₂ * G₁.gradeC h₁ i
    gg₂ j = + suc k₁ * G₂.gradeC h₂ j
    -- joint multiplicities of the two chains
    mt : ℕ → ℕ → ℕ
    mt = JG.Chains.m L V Fc₁ Fc₂ (F₁.chain-up h₁) (F₂.chain-up h₂)
    -- squared distance of the flags
    dist² : ℤ
    dist² = Pol.D2 n₁ n₂ mt (F₁.rankH h₁) (F₂.rankH h₂) gg₁ gg₂
    IDof : (A → ℤ) → ℕ → (ℕ → ℤ) → (ℕ → A) → ℤ
    IDof Δ′ n g C = sumZ n (λ j → g j * (Δ′ (C (suc j)) - Δ′ (C j)))

    open import Data.Nat.Properties using ()
    <-lenT₁ : ∀ i → i <ₙ M.F₁.lenH h₁′ → i <ₙ n₁
    <-lenT₁ i lt = PE.subst (i <ₙ_) (R₁.lenT h₁) lt
    <-lenT₂ : ∀ j → j <ₙ M.F₂.lenH h₂′ → j <ₙ n₂
    <-lenT₂ j lt = PE.subst (j <ₙ_) (R₂.lenT h₂) lt

    dist≡ : B.E₁.D2 ≡ dist²
    dist≡ = D2-cong B.P₁.mt mt B.P₁.Rk B.P₁.Sk (F₁.rankH h₁) (F₂.rankH h₂) (M.F₁.gradeH h₁′) gg₁ (M.G₂.gradeC h₂′) gg₂
      (R₁.lenT h₁) (R₂.lenT h₂)
      (λ i j _ _ → m-cong (M.F₁.chainH h₁′) Fc₁ (M.F₂.chainH h₂′) Fc₂ (M.F₁.chain-up h₁′) (F₁.chain-up h₁) (M.F₂.chain-up h₂′) (F₂.chain-up h₂) i j
         (R₁.chainT h₁ i) (R₁.chainT h₁ (suc i)) (R₂.chainT h₂ j) (R₂.chainT h₂ (suc j)))
      (λ i lt → PE.trans (R₁.gradeT h₁ i) (PE.cong (+ suc k₂ *_) (PE.sym (G₁.gradeC-agree h₁ i (<-lenT₁ i lt)))))
      (λ j lt → PE.trans (M.G₂.gradeC-agree h₂′ j lt)
                  (PE.trans (R₂.gradeT h₂ j) (PE.cong (+ suc k₁ *_) (PE.sym (G₂.gradeC-agree h₂ j (<-lenT₂ j lt))))))

    private
      Φ-ring : ∀ n₁ n₂ x₁ x₂ a₁ a₂ → n₁ * (n₂ * x₁ - n₂ * a₁) - n₂ * (n₁ * x₂ - n₁ * a₂)
                                      ≡ (n₁ * n₂) * ((x₁ - x₂) - (a₁ - a₂))
      Φ-ring = solve-∀
      term-ring : ∀ g n x y a → g * (n * (x - a) - n * (y - a)) ≡ n * (g * (x - y))
      term-ring = solve-∀
      sub-ring : ∀ n x y → n * x - n * y ≡ n * (x - y)
      sub-ring = solve-∀

    -- both normalised degrees are N·(D − D a)
    Φ-law : ∀ x → B.Φ x ≡ N * (Δ x - Δ a)
    Φ-law x = PE.trans (PE.cong₂ (λ n₁ n₂ → (+ n₁) * (R₁.D′ x - R₁.D′ a) - (+ n₂) * (R₂.D′ x - R₂.D′ a))
                          (PE.trans (R₁.denomT h₁) e₁) (PE.trans (R₂.denomT h₂) e₂))
                (Φ-ring (+ suc k₁) (+ suc k₂) (D₁ x) (D₂ x) (D₁ a) (D₂ a))

    IDΦ : ∀ {n′ n} → n′ ≡ n → (g′ g : ℕ → ℤ) (C′ C : ℕ → A) → (∀ j → j <ₙ n′ → g′ j ≡ g j) → (∀ j → C′ j ≡ C j) →
          B.IDof B.Φ n′ g′ C′ ≡ N * IDof Δ n g C
    IDΦ {n′} {n} en g′ g C′ C eg eC =
      PE.trans (sum-cong-len en λ j lt →
        PE.trans (PE.cong₂ _*_ (eg j lt) (PE.cong₂ _-_ (PE.cong B.Φ (eC (suc j))) (PE.cong B.Φ (eC j))))
          (PE.trans (PE.cong (g j *_) (PE.cong₂ _-_ (Φ-law (C (suc j))) (Φ-law (C j))))
            (term-ring (g j) N (Δ (C (suc j))) (Δ (C j)) (Δ a))))
        (sumZ-scale n N (λ j → g j * (Δ (C (suc j)) - Δ (C j))))

    stability : dist² ≤ᶻ N * (IDof Δ n₁ gg₁ Fc₁ - IDof Δ n₂ gg₂ Fc₂)
    stability = PE.subst₂ _≤ᶻ_ dist≡ rhs B.stability
      where
      rhs : B.IDof B.Φ B.n₁ B.g₁ B.Fc₁ - B.IDof B.Φ B.n₂ B.g₂ B.Fc₂ ≡ N * (IDof Δ n₁ gg₁ Fc₁ - IDof Δ n₂ gg₂ Fc₂)
      rhs = PE.trans (PE.cong₂ _-_
              (IDΦ (R₁.lenT h₁) B.g₁ gg₁ B.Fc₁ Fc₁
                 (λ i lt → PE.trans (M.G₁.gradeC-agree h₁′ i lt) (PE.trans (R₁.gradeT h₁ i) (PE.cong (+ suc k₂ *_) (PE.sym (G₁.gradeC-agree h₁ i (<-lenT₁ i lt))))))
                 (R₁.chainT h₁))
              (IDΦ (R₂.lenT h₂) B.g₂ gg₂ B.Fc₂ Fc₂
                 (λ j lt → PE.trans (M.G₂.gradeC-agree h₂′ j lt) (PE.trans (R₂.gradeT h₂ j) (PE.cong (+ suc k₁ *_) (PE.sym (G₂.gradeC-agree h₂ j (<-lenT₂ j lt))))))
                 (R₂.chainT h₂)))
            (sub-ring N (IDof Δ n₁ gg₁ Fc₁) (IDof Δ n₂ gg₂ Fc₂))

    -- Lipschitz form (squared quantities only): if X is the right-hand side and X² ≤ L²·d², then d² ≤ L².
    X : ℤ
    X = N * (IDof Δ n₁ gg₁ Fc₁ - IDof Δ n₂ gg₂ Fc₂)

    lipschitz-bound : ∀ L2 → 0ℤ ≤ᶻ L2 → X * X ≤ᶻ L2 * dist² → dist² ≤ᶻ L2
    lipschitz-bound L2 0≤L2 XX = St.lipschitz dist² X L2
      (Pol.D2-nonneg n₁ n₂ mt (F₁.rankH h₁) (F₂.rankH h₂) gg₁ gg₂) stability XX 0≤L2

    -- Rank-Lipschitz perturbations (`HN.PerturbationBound`): if |Δ y − Δ x| ≤ Bd·(val y − val x) for x ≤ y,
    -- then dist² ≤ N²·Bd²·rank, rank = val (Fc₁ n₁) − val a.
    Δ-cong : ∀ {x y} → x ≈ y → Δ x ≡ Δ y
    Δ-cong e = PE.cong₂ _-_ (cong₁ e) (cong₂ e)

    ends : Fc₁ n₁ ≈ Fc₂ n₂
    ends = antisym (trans (F₁.chain-hi h₁ n₁) (F₂.chain-end h₂)) (trans (F₂.chain-hi h₂ n₂) (F₁.chain-end h₁))

    dec₁ : ∀ k → suc k <ₙ n₁ → gg₁ (suc k) ≤ᶻ gg₁ k
    dec₁ k _ = *-monoˡ-≤-nonNeg (+ suc k₂) (G₁.gradeC-desc h₁ k)
    dec₂ : ∀ k → suc k <ₙ n₂ → gg₂ (suc k) ≤ᶻ gg₂ k
    dec₂ k _ = *-monoˡ-≤-nonNeg (+ suc k₁) (G₂.gradeC-desc h₂ k)

    perturbation-bound : ∀ (Bd : ℤ) → PB.Pairs.Lip V Δ Bd →
      dist² ≤ᶻ ((N * N) * (Bd * Bd)) * (+ val (Fc₁ n₁) - + val (Fc₁ 0))
    perturbation-bound Bd lip = lipschitz-bound L2 0≤L2 XX
      where
      module SG = PB.Signed V Δ Δ-cong Bd lip Fc₁ Fc₂ (F₁.chain-up h₁) (F₂.chain-up h₂) n₁ n₂ Eq.refl ends gg₁ gg₂ dec₁ dec₂
      Y : ℤ
      Y = SG.IDs gg₁ n₁ Fc₁ - SG.IDs gg₂ n₂ Fc₂
      L2 : ℤ
      L2 = ((N * N) * (Bd * Bd)) * (+ val (Fc₁ n₁) - + val (Fc₁ 0))
      0≤L2 : 0ℤ ≤ᶻ L2
      0≤L2 = PB.prod-nonneg _ _ (PB.prod-nonneg _ _ (Sq.square-nonneg N) (Sq.square-nonneg Bd)) (PE.subst (0ℤ ≤ᶻ_) SG.Rk≡ SG.Rk≥0)
      ring₁ : ∀ n y → (n * y) * (n * y) ≡ (n * n) * (y * y)
      ring₁ = solve-∀
      ring₂ : ∀ nn bb r d → nn * (bb * (r * d)) ≡ ((nn * bb) * r) * d
      ring₂ = solve-∀
      XX : X * X ≤ᶻ L2 * dist²
      XX = ≤-trans (≤-reflexive (ring₁ N Y))
             (≤-trans (PB.mono-left (N * N) _ _ (Sq.square-nonneg N) SG.signed-main)
               (≤-reflexive (PE.trans (ring₂ (N * N) (Bd * Bd) SG.G.Rk dist²) (PE.cong (λ t → ((N * N) * (Bd * Bd)) * t * dist²) SG.Rk≡))))

    -- On a common apartment where Δ = D₁ − D₂ is additive over atoms (`HN.Apartment`):
    -- dist² ≤ N²·Σ_k δ_k².
    apartment-stability : ∀ (ℓ : ℕ) (ι κ : ℕ → ℕ) (ι<n : ∀ k → k <ₙ ℓ → ι k <ₙ n₁) (κ<n : ∀ k → k <ₙ ℓ → κ k <ₙ n₂) (δ : ℕ → ℤ) →
      (∀ i j → i <ₙ n₁ → j <ₙ n₂ → + mt i j ≡ sumZ ℓ (λ k → Ap.δ₀ (ι k) i * Ap.δ₀ (κ k) j)) →
      (∀ i → i <ₙ n₁ → Δ (Fc₁ (suc i)) - Δ (Fc₁ i) ≡ sumZ ℓ (λ k → Ap.δ₀ (ι k) i * δ k)) →
      (∀ j → j <ₙ n₂ → Δ (Fc₂ (suc j)) - Δ (Fc₂ j) ≡ sumZ ℓ (λ k → Ap.δ₀ (κ k) j * δ k)) →
      dist² ≤ᶻ (N * N) * sumZ ℓ (λ k → δ k * δ k)
    apartment-stability ℓ ι κ ι<n κ<n δ count add₁ add₂ =
      Ap.Bound.apartment-bound n₁ n₂ ℓ ι κ ι<n κ<n mt (F₁.rankH h₁) (F₂.rankH h₂) gg₁ gg₂ δ N
        (λ i → Δ (Fc₁ i)) (λ j → Δ (Fc₂ j)) count add₁ add₂ stability

------------------------------------------------------------------------
-- The denominator of an HN series is positive, so the normalisation applies to any pair of series.

module Denominator (V : Valuation) (strict : Strict V)
       (D : A → ℤ) (cong : ∀ {x y} → x ≈ y → D x ≡ D y) (super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  module SD = Ser.Core V strict D cong super
  module CD = CW.Core V strict D cong super
  open import Data.Product.Base using (Σ)
  open import Data.Nat.Properties using (*-mono-≤; m<n⇒0<n∸m)

  denom-pos : ∀ {p q a b} (h : SD.HNFrom p q a b) → 1 ℕ.≤ CD.denom h
  denom-pos (SD.nilF _) = ℕ.s≤s ℕ.z≤n
  denom-pos (SD.stepF {a} {m} sem _ _ rest) = *-mono-≤ (m<n⇒0<n∸m (proj₂ (proj₁ sem))) (denom-pos rest)
    where open import Data.Product.Base using (proj₂)

  denom-suc : ∀ {p q a b} (h : SD.HNFrom p q a b) → Σ ℕ λ k → CD.denom h ≡ suc k
  denom-suc h = go _ (denom-pos h) PE.refl
    where go : ∀ n → 1 ℕ.≤ n → ∀ {m} → n ≡ m → Σ ℕ λ k → m ≡ suc k
          go (suc k) _ PE.refl = k , PE.refl

{-# OPTIONS --safe --without-K #-}
-- Rank-Lipschitz perturbations of a degree function along two flags.
--
-- Let val be a modular ℕ-valuation and Δ : L → ℤ a perturbation (in the application,
-- Δ = D₁ − D₂). Δ is B-Lipschitz for the rank if
--     |Δ y − Δ x| ≤ B·(val y − val x)     for x ≤ y.                       (`Lip`)
-- Then for arbitrary F, G, through F ∧ G,
--     |Δ F − Δ G| ≤ B·(val F + val G − 2 val (F ∧ G))                      (`pair-bound`)
-- (B times the rank distance). For two flags (chains with common ends) and ℕ-grades
-- n, n′, Abel summation over threshold pieces (`HN.ThresholdBound`) and the rectangular
-- threshold identity (`HN.LayerCake`) give
--     |Σⱼ nⱼ ΔΦ₁ − Σⱼ n′ⱼ ΔΦ₂| ≤ B·Σᵢⱼ mᵢⱼ |nᵢ − n′ⱼ|,
-- and weighted Cauchy–Schwarz bounds the square of the right side by B²·(Σ m)·Σ m (nᵢ−n′ⱼ)².
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.PerturbationBound {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties as ℕP using (+-cancelʳ-≡; ≤-antisym; ≤-total)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
open Data.Integer.Base using (∣_∣)
open import Data.Integer.Properties as ℤP using (+-mono-≤; ≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg)
open import Data.Integer.Tactic.RingSolver
open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Empty using (⊥-elim)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; Strict)
import Lattice.JointGrade as JG
open JG using (rect)
open import Finite.SumZ
open import Finite.WeightedCS using (weighted-cs)
open import HN.LayerCake
open import HN.ThresholdBound
import Lattice.PolarizationZero as SQ

module Pairs (V : Valuation) (Δ : A → ℤ) (B : ℤ) where
  open Valuation V

  -- B-Lipschitz for the rank, on comparable pairs
  Lip : Set (c ⊔ ℓ₂)
  Lip = ∀ {x y} → x ≤ y → (Δ y - Δ x ≤ᶻ B * (+ val y - + val x)) × (Δ x - Δ y ≤ᶻ B * (+ val y - + val x))

  rd : A → A → ℤ
  rd F G = (+ val F + + val G) - (+ 2) * + val (F ∧ G)

  private
    ring₁ : ∀ b f g m → b * (f - m) + b * (g - m) ≡ b * ((f + g) - (+ 2) * m)
    ring₁ = solve-∀
    ring₁′ : ∀ b f g m → b * (g - m) + b * (f - m) ≡ b * ((f + g) - (+ 2) * m)
    ring₁′ = solve-∀
    ring₂ : ∀ f g a → (f - a) + (a - g) ≡ f - g
    ring₂ = solve-∀

  -- |Δ F − Δ G| ≤ B·rd(F,G), as two inequalities
  pair-bound : Lip → ∀ F G → (Δ F - Δ G ≤ᶻ B * rd F G) × (Δ G - Δ F ≤ᶻ B * rd F G)
  pair-bound lip F G = up , down
    where
    M = F ∧ G
    lF = lip (x∧y≤x F G)
    lG = lip (x∧y≤y F G)
    up : Δ F - Δ G ≤ᶻ B * rd F G
    up = ≤-trans (≤-reflexive (PE.sym (ring₂ (Δ F) (Δ G) (Δ M))))
           (≤-trans (+-mono-≤ (proj₁ lF) (proj₂ lG)) (≤-reflexive (ring₁ B (+ val F) (+ val G) (+ val M))))
    down : Δ G - Δ F ≤ᶻ B * rd F G
    down = ≤-trans (≤-reflexive (PE.sym (ring₂ (Δ G) (Δ F) (Δ M))))
           (≤-trans (+-mono-≤ (proj₁ lG) (proj₂ lF)) (≤-reflexive (ring₁′ B (+ val F) (+ val G) (+ val M))))

------------------------------------------------------------------------
-- Integer lemmas

sumZ-mono : ∀ n {f g : ℕ → ℤ} → (∀ i → i <ₙ n → f i ≤ᶻ g i) → sumZ n f ≤ᶻ sumZ n g
sumZ-mono zero _ = ℤP.≤-refl
sumZ-mono (suc n) h = +-mono-≤ (sumZ-mono n λ i i<n → h i (ℕP.m<n⇒m<1+n i<n)) (h n (ℕP.n<1+n n))

prod-nonneg : ∀ x y → 0ℤ ≤ᶻ x → 0ℤ ≤ᶻ y → 0ℤ ≤ᶻ x * y
prod-nonneg (+ a) (+ b) _ _ = PE.subst (0ℤ ≤ᶻ_) (ℤP.pos-* a b) (Data.Integer.Base.+≤+ ℕ.z≤n)
prod-nonneg -[1+ _ ] _ ()
prod-nonneg (+ _) -[1+ _ ] _ ()

-- −c ≤ T ≤ c ⇒ T² ≤ c²
square-bound : ∀ T c → T ≤ᶻ c → (0ℤ - T) ≤ᶻ c → T * T ≤ᶻ c * c
square-bound T c up down = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) eq (prod-nonneg _ _ (ℤP.i≤j⇒0≤j-i up) (ℤP.i≤j⇒0≤j-i down)))
  where
  eq : (c - T) * (c - (0ℤ - T)) ≡ c * c - T * T
  eq = lem T c
    where lem : ∀ T c → (c - T) * (c - (0ℤ - T)) ≡ c * c - T * T
          lem = solve-∀

-- multiplication by a nonnegative integer is monotone
mono-left : ∀ k x y → 0ℤ ≤ᶻ k → x ≤ᶻ y → k * x ≤ᶻ k * y
mono-left k x y 0≤k x≤y = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (lem k y x) (prod-nonneg k (y - x) 0≤k (ℤP.i≤j⇒0≤j-i x≤y)))
  where lem : ∀ k y x → k * (y - x) ≡ k * y - k * x
        lem = solve-∀

dist-sq : ∀ x y → + dist x y * + dist x y ≡ (+ x - + y) * (+ x - + y)
dist-sq x y with ≤-total x y
... | inj₁ le = PE.trans (PE.cong (λ t → t * t) (dd le)) (lem (+ x) (+ (y ∸ x)) (+ y) (PE.trans (PE.sym (ℤP.pos-+ x (y ∸ x))) (PE.cong +_ (ℕP.m+[n∸m]≡n le))))
  where
  dd : x ≤ₙ y → + dist x y ≡ + (y ∸ x)
  dd le = PE.cong +_ (PE.trans (PE.cong (_+ₙ (y ∸ x)) (ℕP.m≤n⇒m∸n≡0 le)) PE.refl)
  lem : ∀ X D Y → X + D ≡ Y → D * D ≡ (X - Y) * (X - Y)
  lem X D Y PE.refl = sq X D
    where sq : ∀ X D → D * D ≡ (X - (X + D)) * (X - (X + D))
          sq = solve-∀
... | inj₂ ge = PE.trans (PE.cong (λ t → t * t) (dd ge)) (lem (+ y) (+ (x ∸ y)) (+ x) (PE.trans (PE.sym (ℤP.pos-+ y (x ∸ y))) (PE.cong +_ (ℕP.m+[n∸m]≡n ge))))
  where
  dd : y ≤ₙ x → + dist x y ≡ + (x ∸ y)
  dd ge = PE.cong +_ (PE.trans (PE.cong (λ t → t +ₙ (y ∸ x)) PE.refl) (PE.trans (PE.cong ((x ∸ y) +ₙ_) (ℕP.m≤n⇒m∸n≡0 ge)) (ℕP.+-identityʳ _)))
  lem : ∀ Y D X → Y + D ≡ X → D * D ≡ (X - Y) * (X - Y)
  lem Y D X PE.refl = sq Y D
    where sq : ∀ Y D → D * D ≡ ((Y + D) - Y) * ((Y + D) - Y)
          sq = solve-∀

------------------------------------------------------------------------
-- Two flags with common ends

module Flags (V : Valuation) (Δ : A → ℤ) (Δcong : ∀ {x y} → x ≈ y → Δ x ≡ Δ y) (B : ℤ)
             (lip : Pairs.Lip V Δ B)
             (C₁ C₂ : ℕ → A) (C₁↑ : ∀ i → C₁ i ≤ C₁ (suc i)) (C₂↑ : ∀ j → C₂ j ≤ C₂ (suc j))
             (p q : ℕ) (e0 : C₁ 0 ≈ C₂ 0) (e1 : C₁ p ≈ C₂ q) where
  open Valuation V
  open Pairs V Δ B
  module J = JG.Chains L
  m : ℕ → ℕ → ℕ
  m = J.m V C₁ C₂ C₁↑ C₂↑

  val-cong : ∀ {x y} → x ≈ y → val x ≡ val y
  val-cong e = ≤-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

  chain-mono : ∀ (C : ℕ → A) → (∀ i → C i ≤ C (suc i)) → ∀ j i → i ≤ₙ j → C i ≤ C j
  chain-mono C C↑ zero .zero ℕ.z≤n = refl
  chain-mono C C↑ (suc j) i le with ℕP.<-cmp i (suc j)
  ... | tri< lt _ _ = trans (chain-mono C C↑ j i (ℕP.≤-pred lt)) (C↑ j)
  ... | tri≈ _ PE.refl _ = refl
  ... | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt le)

  -- bottoms and tops
  bot₁ : ∀ j → C₁ 0 ≤ C₂ j
  bot₁ j = trans (reflexive e0) (chain-mono C₂ C₂↑ j 0 ℕ.z≤n)
  bot₂ : ∀ i → C₂ 0 ≤ C₁ i
  bot₂ i = trans (reflexive (Eq.sym e0)) (chain-mono C₁ C₁↑ i 0 ℕ.z≤n)
  top₁ : ∀ i → i ≤ₙ p → C₁ i ≤ C₂ q
  top₁ i le = trans (chain-mono C₁ C₁↑ p i le) (reflexive e1)
  top₂ : ∀ j → j ≤ₙ q → C₂ j ≤ C₁ p
  top₂ j le = trans (chain-mono C₂ C₂↑ q j le) (reflexive (Eq.sym e1))

  v₀ : ℕ
  v₀ = val (C₁ 0)

  meet-le : ∀ {x y} → x ≤ y → val (x ∧ y) ≡ val x
  meet-le le = ≤-antisym (val-mono (x∧y≤x _ _)) (val-mono (∧-greatest refl le))
  meet-ge : ∀ {x y} → y ≤ x → val (x ∧ y) ≡ val y
  meet-ge le = ≤-antisym (val-mono (x∧y≤y _ _)) (val-mono (∧-greatest le refl))

  -- the joint table has rectangular sums equal to val (C₁ a ∧ C₂ b) − val C₁ 0
  rect-val : ∀ a b → rect m a b +ₙ v₀ ≡ val (C₁ a ∧ C₂ b)
  rect-val a b = +-cancelʳ-≡ v₀ _ _ step
    where
    ra0 : J.r V C₁ C₂ C₁↑ C₂↑ a 0 ≡ v₀
    ra0 = PE.trans (meet-ge (bot₂ a)) (PE.sym (val-cong e0))
    r0b : J.r V C₁ C₂ C₁↑ C₂↑ 0 b ≡ v₀
    r0b = meet-le (bot₁ b)
    r00 : J.r V C₁ C₂ C₁↑ C₂↑ 0 0 ≡ v₀
    r00 = meet-le (bot₁ 0)
    step : (rect m a b +ₙ v₀) +ₙ v₀ ≡ val (C₁ a ∧ C₂ b) +ₙ v₀
    step = PE.trans (PE.cong₂ (λ x y → (rect m a b +ₙ x) +ₙ y) (PE.sym ra0) (PE.sym r0b))
             (PE.trans (J.reconstruct V C₁ C₂ C₁↑ C₂↑ a b) (PE.cong (val (C₁ a ∧ C₂ b) +ₙ_) r00))

  -- the total multiplicity is the rank of the flag
  rank-total : + rect m p q ≡ + val (C₁ p) - + v₀
  rank-total = PE.trans (cancel′ (+ rect m p q) (+ v₀))
                 (PE.trans (PE.cong (λ t → t - + v₀) (PE.sym (ℤP.pos-+ (rect m p q) v₀)))
                   (PE.cong (λ t → + t - + v₀) (PE.trans (rect-val p q) (meet-le (top₁ p ℕP.≤-refl)))))
    where
    cancel′ : ∀ x v → x ≡ (x + v) - v
    cancel′ = solve-∀

  -- the rank distance of the pieces C₁ a, C₂ b in terms of the table
  rd-rect : ∀ a b → a ≤ₙ p → b ≤ₙ q →
    rd (C₁ a) (C₂ b) ≡ (+ rect m a q + + rect m p b) - (+ 2) * + rect m a b
  rd-rect a b a≤p b≤q = PE.trans (cong₃′ (λ x y z → (+ x + + y) - (+ 2) * + z) (PE.sym vA) (PE.sym vB) (PE.sym vAB))
                          (PE.trans (cong₃′ (λ x y z → (x + y) - (+ 2) * z) (ℤP.pos-+ (rect m a q) v₀) (ℤP.pos-+ (rect m p b) v₀) (ℤP.pos-+ (rect m a b) v₀))
                            (ringV (+ rect m a q) (+ rect m p b) (+ rect m a b) (+ v₀)))
    where
    cong₃′ : ∀ {X Y Z W : Set} (f : X → Y → Z → W) {a a′ b b′ c c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
    cong₃′ f PE.refl PE.refl PE.refl = PE.refl
    vA : rect m a q +ₙ v₀ ≡ val (C₁ a)
    vA = PE.trans (rect-val a q) (meet-le (top₁ a a≤p))
    vB : rect m p b +ₙ v₀ ≡ val (C₂ b)
    vB = PE.trans (rect-val p b) (meet-ge (top₂ b b≤q))
    vAB : rect m a b +ₙ v₀ ≡ val (C₁ a ∧ C₂ b)
    vAB = rect-val a b
    ringV : ∀ x y z v → ((x + v) + (y + v)) - (+ 2) * (z + v) ≡ (x + y) - (+ 2) * z
    ringV = solve-∀

  module Grades (W : ℕ) (n n′ : ℕ → ℕ) (d : DecOn p n) (d′ : DecOn q n′)
                (nW : ∀ j → j <ₙ p → n j ≤ₙ W) (n′W : ∀ j → j <ₙ q → n′ j ≤ₙ W) where
    nc nc′ : ℕ → ℕ
    nc = cap p n
    nc′ = cap q n′
    Φ₁ Φ₂ : ℕ → ℤ
    Φ₁ j = Δ (C₁ j)
    Φ₂ j = Δ (C₂ j)
    c₁ c₂ : ℕ → ℕ
    c₁ s = cnt nc (suc s) p
    c₂ s = cnt nc′ (suc s) q

    -- weighted degree difference of the two graded flags
    Dn : ℤ
    Dn = sumZ p (λ j → + n j * (Φ₁ (suc j) - Φ₁ j)) - sumZ q (λ j → + n′ j * (Φ₂ (suc j) - Φ₂ j))

    -- total rank distance Σᵢⱼ mᵢⱼ |nᵢ − n′ⱼ| and total multiplicity
    R Rk Q : ℤ
    R = sum2 p q (λ i j → + m i j * + dist (n i) (n′ j))
    Rk = sum2 p q (λ i j → + m i j)
    Q = sum2 p q (λ i j → + m i j * ((+ n i - + n′ j) * (+ n i - + n′ j)))

    Rk≥0 : 0ℤ ≤ᶻ Rk
    Rk≥0 = SQ.sumZ-nonneg p _ λ i _ → SQ.sumZ-nonneg q _ λ j _ → Data.Integer.Base.+≤+ ℕ.z≤n

    Rk≡ : Rk ≡ + val (C₁ p) - + v₀
    Rk≡ = PE.trans (Internal.rect-pos p q m) rank-total

    nWc : ∀ j → j <ₙ p → nc j ≤ₙ W
    nWc j lt = PE.subst (_≤ₙ W) (PE.sym (cap-agree p n j lt)) (nW j lt)
    n′Wc : ∀ j → j <ₙ q → nc′ j ≤ₙ W
    n′Wc j lt = PE.subst (_≤ₙ W) (PE.sym (cap-agree q n′ j lt)) (n′W j lt)

    stair₁ : sumZ p (λ j → + n j * (Φ₁ (suc j) - Φ₁ j)) ≡ sumZ W (λ s → Φ₁ (c₁ s) - Φ₁ 0)
    stair₁ = PE.trans (sumZ-cong p λ j lt → PE.cong (λ t → + t * (Φ₁ (suc j) - Φ₁ j)) (PE.sym (cap-agree p n j lt)))
               (stair p W nc Φ₁ (cap-dec p n d) nWc)
    stair₂ : sumZ q (λ j → + n′ j * (Φ₂ (suc j) - Φ₂ j)) ≡ sumZ W (λ s → Φ₂ (c₂ s) - Φ₂ 0)
    stair₂ = PE.trans (sumZ-cong q λ j lt → PE.cong (λ t → + t * (Φ₂ (suc j) - Φ₂ j)) (PE.sym (cap-agree q n′ j lt)))
               (stair q W nc′ Φ₂ (cap-dec q n′ d′) n′Wc)

    T : ℤ
    T = sumZ W (λ s → Φ₁ (c₁ s) - Φ₂ (c₂ s))

    Dn≡T : Dn ≡ T
    Dn≡T = PE.trans (PE.cong₂ _-_ stair₁ stair₂)
             (PE.trans (PE.sym (sumZ-sub W (λ s → Φ₁ (c₁ s) - Φ₁ 0) (λ s → Φ₂ (c₂ s) - Φ₂ 0)))
               (sumZ-cong W λ s _ → PE.trans (PE.cong (λ z → (Φ₁ (c₁ s) - Φ₁ 0) - (Φ₂ (c₂ s) - z)) (PE.sym (Δcong e0))) (lem (Φ₁ (c₁ s)) (Φ₂ (c₂ s)) (Φ₁ 0))))
      where lem : ∀ a b z → (a - z) - (b - z) ≡ a - b
            lem = solve-∀

    -- the threshold pieces' rank distances sum to R
    rdsum : sumZ W (λ s → rd (C₁ (c₁ s)) (C₂ (c₂ s))) ≡ R
    rdsum = PE.trans (sumZ-cong W λ s _ → rd-rect (c₁ s) (c₂ s) (cnt≤ nc (suc s) p) (cnt≤ nc′ (suc s) q))
              (PE.trans (rect-threshold p q W m nc nc′ (cap-dec p n d) (cap-dec q n′ d′) nWc n′Wc)
                (sumZ-cong p λ i i<p → sumZ-cong q λ j j<q → PE.cong₂ (λ x y → + m i j * + dist x y) (cap-agree p n i i<p) (cap-agree q n′ j j<q)))

    up-T : T ≤ᶻ B * R
    up-T = ≤-trans (sumZ-mono W λ s _ → proj₁ (pair-bound lip (C₁ (c₁ s)) (C₂ (c₂ s))))
             (≤-reflexive (PE.trans (sumZ-scale W B (λ s → rd (C₁ (c₁ s)) (C₂ (c₂ s)))) (PE.cong (B *_) rdsum)))

    -- Σ (b − a) = 0 − Σ (a − b)
    swap-T : sumZ W (λ s → Φ₂ (c₂ s) - Φ₁ (c₁ s)) ≡ 0ℤ - T
    swap-T = PE.trans (sumZ-cong W λ s _ → lem (Φ₂ (c₂ s)) (Φ₁ (c₁ s)))
               (PE.trans (sumZ-sub W (λ s → 0ℤ) (λ s → Φ₁ (c₁ s) - Φ₂ (c₂ s))) (PE.cong (_- T) (zeros W)))
      where lem : ∀ a b → a - b ≡ 0ℤ - (b - a)
            lem = solve-∀
            zeros : ∀ k → sumZ k (λ _ → 0ℤ) ≡ 0ℤ
            zeros zero = PE.refl
            zeros (suc k) = PE.trans (PE.cong (_+ 0ℤ) (zeros k)) PE.refl

    down-T : (0ℤ - T) ≤ᶻ B * R
    down-T = PE.subst (_≤ᶻ B * R) swap-T
      (≤-trans (sumZ-mono W λ s _ → proj₂ (pair-bound lip (C₁ (c₁ s)) (C₂ (c₂ s))))
        (≤-reflexive (PE.trans (sumZ-scale W B (λ s → rd (C₁ (c₁ s)) (C₂ (c₂ s)))) (PE.cong (B *_) rdsum))))

    -- |Δ-weighted degree difference| ≤ B·R
    first-power : Dn * Dn ≤ᶻ (B * R) * (B * R)
    first-power = PE.subst (λ t → t * t ≤ᶻ (B * R) * (B * R)) (PE.sym Dn≡T) (square-bound T (B * R) up-T down-T)

    -- weighted Cauchy–Schwarz: R² ≤ (Σ m)·Σ m (nᵢ − n′ⱼ)²
    R² : R * R ≤ᶻ Rk * Q
    R² = PE.subst (λ t → R * R ≤ᶻ Rk * t) Q≡ (weighted-cs p q m (λ i j → + dist (n i) (n′ j)))
      where
      Q≡ : sum2 p q (λ i j → + m i j * (+ dist (n i) (n′ j) * + dist (n i) (n′ j))) ≡ Q
      Q≡ = sumZ-cong p λ i _ → sumZ-cong q λ j _ → PE.cong (+ m i j *_) (dist-sq (n i) (n′ j))

    -- The squared perturbation: (Dn)² ≤ B²·(Σ m)·Σ m (nᵢ − n′ⱼ)²
    main : Dn * Dn ≤ᶻ (B * B) * (Rk * Q)
    main = ≤-trans first-power (≤-trans (≤-reflexive (sq B R)) (mono-left (B * B) (R * R) (Rk * Q) (SQ.square-nonneg B) R²))
      where
      sq : ∀ b r → (b * r) * (b * r) ≡ (b * b) * (r * r)
      sq = solve-∀

------------------------------------------------------------------------
-- Cover-based bound (finite graded lattices)
--
-- `Lip` on all comparable pairs follows from the bound B on covers x ⋖ z
-- (val z = val x + 1) when every comparable pair x < y has a cover x ⋖ z ≤ y.

module Cover (V : Valuation) (strict : Strict V) (Δ : A → ℤ) (Δcong : ∀ {x y} → x ≈ y → Δ x ≡ Δ y) (B : ℤ) where
  open Valuation V
  open Pairs V Δ B using (Lip)

  -- every strict comparable pair contains a cover above its bottom
  Refine : Set (c ⊔ ℓ₂)
  Refine = ∀ {x y} → x ≤ y → val x <ₙ val y → Σ A λ z → x ≤ z × z ≤ y × val z ≡ suc (val x)

  CoverLip : Set (c ⊔ ℓ₂)
  CoverLip = ∀ {x z} → x ≤ z → val z ≡ suc (val x) →
    (Δ z - Δ x ≤ᶻ B * (+ val z - + val x)) × (Δ x - Δ z ≤ᶻ B * (+ val z - + val x))

  private
    zero-case : ∀ a b → (a ≡ b) → (a - b ≡ 0ℤ)
    zero-case a b PE.refl = z a where z : ∀ a → a - a ≡ 0ℤ
                                      z = solve-∀
    zero-rhs : ∀ B (v : ℤ) → B * (v - v) ≡ 0ℤ
    zero-rhs = solve-∀
    add-rhs : ∀ B a b c → B * (b - a) + B * (c - b) ≡ B * (c - a)
    add-rhs = solve-∀
    add-rhs′ : ∀ B a b c → B * (c - b) + B * (b - a) ≡ B * (c - a)
    add-rhs′ = solve-∀
    tele : ∀ y z x → (y - z) + (z - x) ≡ y - x
    tele = solve-∀
    tele′ : ∀ x z y → (x - z) + (z - y) ≡ x - y
    tele′ = solve-∀

  eq-case : ∀ {x y} → x ≤ y → val x ≡ val y →
    (Δ y - Δ x ≤ᶻ B * (+ val y - + val x)) × (Δ x - Δ y ≤ᶻ B * (+ val y - + val x))
  eq-case {x} {y} x≤y ev = ≤-reflexive (PE.trans (PE.trans (PE.cong (λ t → Δ y - t) (PE.sym Δe)) (zero-case (Δ y) (Δ y) PE.refl)) rhs0)
                         , ≤-reflexive (PE.trans (PE.trans (PE.cong (λ t → t - Δ y) (PE.sym Δe)) (zero-case (Δ y) (Δ y) PE.refl)) rhs0)
    where
    Δe : Δ y ≡ Δ x
    Δe = PE.sym (Δcong (strict x≤y ev))
    rhs0 : 0ℤ ≡ B * (+ val y - + val x)
    rhs0 = PE.sym (PE.trans (PE.cong (λ t → B * (+ val y - + t)) ev) (zero-rhs B (+ val y)))

  -- induction on the rank difference
  go : Refine → CoverLip → ∀ k x y → x ≤ y → val y ≡ val x +ₙ k →
       (Δ y - Δ x ≤ᶻ B * (+ val y - + val x)) × (Δ x - Δ y ≤ᶻ B * (+ val y - + val x))
  go refine cov zero x y x≤y vy = eq-case x≤y (PE.sym (PE.trans vy (ℕP.+-identityʳ _)))
  go refine cov (suc k) x y x≤y vy with refine x≤y (PE.subst (val x <ₙ_) (PE.sym vy) (ℕP.m<m+n (val x) (ℕP.0<1+n {k})))
  ... | z , x≤z , z≤y , vz with cov x≤z vz | go refine cov k z y z≤y (PE.trans vy (PE.sym (PE.trans (PE.cong (_+ₙ k) vz) (PE.sym (ℕP.+-suc (val x) k)))))
  ... | (u₁ , u₂) | (w₁ , w₂) =
    ≤-trans (≤-reflexive (PE.sym (tele (Δ y) (Δ z) (Δ x)))) (≤-trans (+-mono-≤ w₁ u₁) (≤-reflexive (add-rhs′ B (+ val x) (+ val z) (+ val y))))
    , ≤-trans (≤-reflexive (PE.sym (tele′ (Δ x) (Δ z) (Δ y)))) (≤-trans (+-mono-≤ u₂ w₂) (≤-reflexive (add-rhs B (+ val x) (+ val z) (+ val y))))

  cover-lip : Refine → CoverLip → Lip
  cover-lip refine cov {x} {y} x≤y = go refine cov (val y ∸ val x) x y x≤y (PE.sym (ℕP.m+[n∸m]≡n (val-mono x≤y)))

------------------------------------------------------------------------
-- Signed grades: shift by a constant to reach ℕ-grades

sabs : ℕ → (ℕ → ℤ) → ℕ
sabs zero g = 0
sabs (suc k) g = sabs k g +ₙ ∣ g k ∣

sabs-le : ∀ k g j → j <ₙ k → ∣ g j ∣ ≤ₙ sabs k g
sabs-le (suc k) g j lt with ℕP.<-cmp j k
... | tri< j<k _ _ = ℕP.≤-trans (sabs-le k g j j<k) (ℕP.m≤m+n _ _)
... | tri≈ _ PE.refl _ = ℕP.m≤n+m _ _
... | tri> _ _ gt = ⊥-elim (ℕP.<⇒≱ gt (ℕP.≤-pred lt))

drop-+≤+ : ∀ {a b} → + a ≤ᶻ + b → a ≤ₙ b
drop-+≤+ (Data.Integer.Base.+≤+ h) = h

-- |x| ≤ a ⇒ 0 ≤ x + a ≤ a + a
shift-bounds : ∀ x a → ∣ x ∣ ≤ₙ a → (0ℤ ≤ᶻ x + + a) × (x + + a ≤ᶻ + (a +ₙ a))
shift-bounds (+ k) a le = PE.subst (0ℤ ≤ᶻ_) (PE.sym (ℤP.pos-+ k a)) (Data.Integer.Base.+≤+ ℕ.z≤n)
                        , PE.subst (_≤ᶻ + (a +ₙ a)) (PE.sym (ℤP.pos-+ k a)) (Data.Integer.Base.+≤+ (ℕP.+-monoˡ-≤ a le))
shift-bounds -[1+ k ] a le = PE.subst (λ z → (0ℤ ≤ᶻ -[1+ k ] + + z) × (-[1+ k ] + + z ≤ᶻ + (z +ₙ z))) (ℕP.m+[n∸m]≡n le) (claim (a ∸ suc k))
  where
  cancel : ∀ X T → (0ℤ - X) + (X + T) ≡ T
  cancel = solve-∀
  claim : ∀ t → (0ℤ ≤ᶻ -[1+ k ] + + (suc k +ₙ t)) × (-[1+ k ] + + (suc k +ₙ t) ≤ᶻ + ((suc k +ₙ t) +ₙ (suc k +ₙ t)))
  claim t = PE.subst (0ℤ ≤ᶻ_) (PE.sym eq) (Data.Integer.Base.+≤+ ℕ.z≤n)
          , PE.subst (_≤ᶻ + ((suc k +ₙ t) +ₙ (suc k +ₙ t))) (PE.sym eq) (Data.Integer.Base.+≤+ (ℕP.≤-trans (ℕP.m≤n+m t (suc k)) (ℕP.m≤m+n (suc k +ₙ t) (suc k +ₙ t))))
    where
    eq : -[1+ k ] + + (suc k +ₙ t) ≡ + t
    eq = PE.trans (PE.cong (λ w → (0ℤ - + suc k) + w) (ℤP.pos-+ (suc k) t)) (cancel (+ suc k) (+ t))

module Signed (V : Valuation) (Δ : A → ℤ) (Δcong : ∀ {x y} → x ≈ y → Δ x ≡ Δ y) (B : ℤ)
              (lip : Pairs.Lip V Δ B)
              (C₁ C₂ : ℕ → A) (C₁↑ : ∀ i → C₁ i ≤ C₁ (suc i)) (C₂↑ : ∀ j → C₂ j ≤ C₂ (suc j))
              (p q : ℕ) (e0 : C₁ 0 ≈ C₂ 0) (e1 : C₁ p ≈ C₂ q)
              (g₁ g₂ : ℕ → ℤ)
              (d₁ : ∀ k → suc k <ₙ p → g₁ (suc k) ≤ᶻ g₁ k) (d₂ : ∀ k → suc k <ₙ q → g₂ (suc k) ≤ᶻ g₂ k) where
  open Valuation V
  open Flags V Δ Δcong B lip C₁ C₂ C₁↑ C₂↑ p q e0 e1

  -- integrated degree Σⱼ gⱼ (Δ C(j+1) − Δ C j)
  IDs : (ℕ → ℤ) → ℕ → (ℕ → A) → ℤ
  IDs g k C = sumZ k (λ j → g j * (Δ (C (suc j)) - Δ (C j)))

  A₀ W : ℕ
  A₀ = sabs p g₁ +ₙ sabs q g₂
  W = A₀ +ₙ A₀

  n n′ : ℕ → ℕ
  n j = ∣ g₁ j + + A₀ ∣
  n′ j = ∣ g₂ j + + A₀ ∣

  b₁ : ∀ j → j <ₙ p → (0ℤ ≤ᶻ g₁ j + + A₀) × (g₁ j + + A₀ ≤ᶻ + W)
  b₁ j lt = shift-bounds (g₁ j) A₀ (ℕP.≤-trans (sabs-le p g₁ j lt) (ℕP.m≤m+n _ _))
  b₂ : ∀ j → j <ₙ q → (0ℤ ≤ᶻ g₂ j + + A₀) × (g₂ j + + A₀ ≤ᶻ + W)
  b₂ j lt = shift-bounds (g₂ j) A₀ (ℕP.≤-trans (sabs-le q g₂ j lt) (ℕP.m≤n+m _ _))

  pos₁ : ∀ j → j <ₙ p → + n j ≡ g₁ j + + A₀
  pos₁ j lt = ℤP.0≤i⇒+∣i∣≡i (proj₁ (b₁ j lt))
  pos₂ : ∀ j → j <ₙ q → + n′ j ≡ g₂ j + + A₀
  pos₂ j lt = ℤP.0≤i⇒+∣i∣≡i (proj₁ (b₂ j lt))

  nW : ∀ j → j <ₙ p → n j ≤ₙ W
  nW j lt = drop-+≤+ (PE.subst (_≤ᶻ + W) (PE.sym (pos₁ j lt)) (proj₂ (b₁ j lt)))
  n′W : ∀ j → j <ₙ q → n′ j ≤ₙ W
  n′W j lt = drop-+≤+ (PE.subst (_≤ᶻ + W) (PE.sym (pos₂ j lt)) (proj₂ (b₂ j lt)))

  dn : DecOn p n
  dn k lt = drop-+≤+ (PE.subst₂ _≤ᶻ_ (PE.sym (pos₁ (suc k) lt)) (PE.sym (pos₁ k (ℕP.<-trans (ℕP.n<1+n k) lt))) (+-mono-≤ (d₁ k lt) ℤP.≤-refl))
  dn′ : DecOn q n′
  dn′ k lt = drop-+≤+ (PE.subst₂ _≤ᶻ_ (PE.sym (pos₂ (suc k) lt)) (PE.sym (pos₂ k (ℕP.<-trans (ℕP.n<1+n k) lt))) (+-mono-≤ (d₂ k lt) ℤP.≤-refl))

  module G = Grades W n n′ dn dn′ nW n′W
  Rk≡ = G.Rk≡
  Rk≥0 = G.Rk≥0

  private
    split : ∀ (x a δ : ℤ) → (x + a) * δ ≡ x * δ + a * δ
    split = solve-∀

  shift-ID : ∀ (g : ℕ → ℤ) (nn : ℕ → ℕ) (k : ℕ) (C : ℕ → A) → (∀ j → j <ₙ k → + nn j ≡ g j + + A₀) →
    sumZ k (λ j → + nn j * (Δ (C (suc j)) - Δ (C j))) ≡ IDs g k C + + A₀ * (Δ (C k) - Δ (C 0))
  shift-ID g nn k C pos =
    PE.trans (sumZ-cong k λ j lt → PE.trans (PE.cong (_* (Δ (C (suc j)) - Δ (C j))) (pos j lt)) (split (g j) (+ A₀) (Δ (C (suc j)) - Δ (C j))))
      (PE.trans (sumZ-add k (λ j → g j * (Δ (C (suc j)) - Δ (C j))) (λ j → + A₀ * (Δ (C (suc j)) - Δ (C j))))
        (PE.cong (λ t → IDs g k C + t) (PE.trans (sumZ-scale k (+ A₀) (λ j → Δ (C (suc j)) - Δ (C j))) (PE.cong (λ t → + A₀ * t) (tel (λ j → Δ (C j)) k)))))

  Dn≡ : G.Dn ≡ IDs g₁ p C₁ - IDs g₂ q C₂
  Dn≡ = PE.trans (PE.cong₂ _-_ (shift-ID g₁ n p C₁ pos₁) (shift-ID g₂ n′ q C₂ pos₂))
          (PE.trans (PE.cong (λ u → (IDs g₁ p C₁ + + A₀ * (u - Δ (C₁ 0))) - (IDs g₂ q C₂ + + A₀ * (Δ (C₂ q) - Δ (C₂ 0)))) (Δcong e1))
            (PE.trans (PE.cong (λ z → (IDs g₁ p C₁ + + A₀ * (Δ (C₂ q) - z)) - (IDs g₂ q C₂ + + A₀ * (Δ (C₂ q) - Δ (C₂ 0)))) (Δcong e0))
              (cancel (IDs g₁ p C₁) (IDs g₂ q C₂) (+ A₀) (Δ (C₂ q)) (Δ (C₂ 0)))))
    where cancel : ∀ i₁ i₂ a u z → (i₁ + a * (u - z)) - (i₂ + a * (u - z)) ≡ i₁ - i₂
          cancel = solve-∀

  -- Σ m (g₁ᵢ − g₂ⱼ)²
  D2g : ℤ
  D2g = sum2 p q (λ i j → + m i j * ((g₁ i - g₂ j) * (g₁ i - g₂ j)))

  Q≡D2g : G.Q ≡ D2g
  Q≡D2g = sumZ-cong p λ i i<p → sumZ-cong q λ j j<q →
    PE.cong (λ t → + m i j * (t * t)) (PE.trans (PE.cong₂ _-_ (pos₁ i i<p) (pos₂ j j<q)) (shift-cancel (g₁ i) (g₂ j) (+ A₀)))
    where shift-cancel : ∀ x y a → (x + a) - (y + a) ≡ x - y
          shift-cancel = solve-∀

  -- Main bound for signed grades, squared form.
  signed-main : (IDs g₁ p C₁ - IDs g₂ q C₂) * (IDs g₁ p C₁ - IDs g₂ q C₂) ≤ᶻ (B * B) * (G.Rk * D2g)
  signed-main = PE.subst₂ (λ u v → u * u ≤ᶻ (B * B) * (G.Rk * v)) Dn≡ Q≡D2g G.main

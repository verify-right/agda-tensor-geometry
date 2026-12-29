{-# OPTIONS --safe --without-K #-}
-- Finite table of a saturated cost relation: per-coordinate case split and rows from brackets.
--
-- Fix a cost relation C on a commutative monoid with a supplied upper cost for every class.
-- Under ¬¬ each class x is either unbounded below (H x r for every rational r) or has a lower
-- bound (`dichotomy`).  A finite family of classes splits simultaneously (`¬¬-all`), and each
-- bounded class gets a bracket [s, u] of width wd with N · wd ≤ δ (`entries`, from
-- `Algebra.CostPSaturation.small-bracket`).  Brackets give the rows of the rational system:
--   `sum-row`   s(x∙y) is within wx + wy of s x + s y (needs y pinned),
--   `rule-row`  for a valid finite rule (x,r) → {(yᵢ,sᵢ)} and a winning target j,
--               s x ≤ r + (s yⱼ + wdⱼ - sⱼ).
-- The rows are the relaxed rows `SatRelax` of `Arithmetic.FarkasRobust`; the remaining step
-- (support enumeration and `Arithmetic.FarkasNotNot.exact-of-¬¬approx`) is in ATG-BLOCKERS.md.
-- Only negation introduction, the ¬¬ monad and decidable ≤ on ℚ are used.
-- Source: plan/reports/R12-GLN-CAMPAIGN.md §3 (finite pinning by rational cuts).
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation

module Algebra.CostFiniteTable {c ℓ p} (M : CommutativeMonoid c ℓ) (R : CostRelation M p) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; _+_; _*_; -_; 0ℚ; Positive; _≤_; _<_)
open import Data.Rational.Properties using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; ≰⇒>; <⇒≤; _≤?_; ≤-total)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality using () renaming (sym to ≡-sym)

open CommutativeMonoid M using (Carrier; _∙_; ε; identityʳ)
open Saturation M R
open CostRelation R using (C; up; add; cong)
open import Algebra.CostPSaturation M R using (small-bracket)

-- A finite family of ¬¬-facts holds simultaneously.
¬¬-all : ∀ {a} {m} {P : Fin m → Set a} → (∀ i → ¬¬ P i) → ¬¬ (∀ i → P i)
¬¬-all {m = ℕ.zero} h = ¬¬-return (λ ())
¬¬-all {m = ℕ.suc m} {P = P} h =
  ¬¬-bind (h zero) (λ p0 →
    ¬¬-map (λ ps → λ { zero → p0 ; (suc i) → ps i })
           (¬¬-all {P = λ i → P (suc i)} (λ i → h (suc i))))

-- H is stable under double negation.
H-¬¬ : ∀ {x r} → ¬¬ H x r → H x r
H-¬¬ nn δ {{pδ}} k = nn (λ h → h δ {{pδ}} k)

-- A refuted H x r makes r a lower bound (upward closure and decidable ≤).
lb-of-¬H : ∀ {x r} → ¬ H x r → LowerBound x r
lb-of-¬H {x} {r} nh u hu with r ≤? u
... | yes q = q
... | no ¬q = ⊥-elim (nh (H-up {x} {u} {r} hu (<⇒≤ (≰⇒> ¬q))))

-- Case split of one coordinate: unbounded below, or a lower bound exists.
Dich : Carrier → Set p
Dich x = (∀ r → H x r) ⊎ Σ ℚ (LowerBound x)

dichotomy : ∀ x → ¬¬ Dich x
dichotomy x k = k (inj₁ (λ r → H-¬¬ {x} {r} (λ nh → k (inj₂ (r , lb-of-¬H {x} {r} nh)))))

-- A coordinate entry: unbounded below, or a bracket of width wd with N · wd ≤ δ.
Entry : Carrier → ℕ → ℚ → Set p
Entry x N δ = (∀ r → H x r) ⊎
  Σ ℚ (λ s → Σ ℚ (λ u → Σ ℚ (λ wd →
    LowerBound x s × C x u × (u ≤ s + wd) × (0ℚ ≤ wd) × (natQ M N * wd ≤ δ))))

entry : (∀ x → Σ ℚ (C x)) → ∀ x N δ → 0ℚ < δ → ¬¬ Entry x N δ
entry cost x N δ 0<δ = ¬¬-bind (dichotomy x) go
  where
    go : Dich x → ¬¬ Entry x N δ
    go (inj₁ un) = ¬¬-return (inj₁ un)
    go (inj₂ (s0 , lb)) =
      ¬¬-map (λ { (s , u , wd , _ , lb' , cu , u≤ , 0≤ , sm) → inj₂ (s , u , wd , lb' , cu , u≤ , 0≤ , sm) })
             (small-bracket N δ 0<δ lb (proj₂ (cost x)))

entries : ∀ {m} (cost : ∀ x → Σ ℚ (C x)) (xs : Fin m → Carrier) N δ → 0ℚ < δ
        → ¬¬ (∀ i → Entry (xs i) N δ)
entries cost xs N δ 0<δ = ¬¬-all (λ i → entry cost (xs i) N δ 0<δ)

-- Sum row.  x, y, x∙y with brackets (sx,ux,wx), (sy,uy,wy), (sz,uz,wz), y pinned:
-- sz ≤ sx + sy + (wx + wy) and sx + sy ≤ sz + wz.
private
  eqA : ∀ sx wx sy wy → (sx + wx) + (sy + wy) ≡ (sx + sy) + (wx + wy)
  eqA = solve-∀

  eqB : ∀ u s → u ≡ (u + - s) + s
  eqB = solve-∀

sum-row-≤ : ∀ {x y sx ux wx sy uy wy sz} → LowerBound (x ∙ y) sz → C x ux → C y uy
          → ux ≤ sx + wx → uy ≤ sy + wy → sz ≤ (sx + sy) + (wx + wy)
sum-row-≤ {x} {y} {sx} {ux} {wx} {sy} {uy} {wy} {sz} lbz cx cy ux≤ uy≤ =
  ≤-trans (lbz _ (C⇒H {x ∙ y} (add cx cy)))
    (≤-trans (+-mono-≤ ux≤ uy≤) (≤-reflexive (eqA sx wx sy wy)))

sum-row-≥ : ∀ {x y sx sy sz uz wz} → LowerBound x sx → Pinned y → LowerBound y sy
          → C (x ∙ y) uz → uz ≤ sz + wz → sx + sy ≤ sz + wz
sum-row-≥ {x} {y} {sx} {sy} {sz} {uz} {wz} lbx py lby cz uz≤ =
  ≤-trans (+-mono-≤ sx≤ (≤-refl {sy}))
    (≤-trans (≤-reflexive (≡-sym (eqB uz sy))) uz≤)
  where
    hx : H x (uz + - sy)
    hx = py sy lby {x} {uz} {uz + - sy} (≤-reflexive (eqB uz sy)) (C⇒H {x ∙ y} cz)
    sx≤ : sx ≤ uz + - sy
    sx≤ = lbx _ hx

-- Rule row.  A rule (x,r) → {(ys i, ss i)} is valid for all catalysts.  If every target has
-- an available cost u i and j wins (u i - ss i ≤ u j - ss j for all i), then every lower
-- bound lx of x satisfies lx ≤ r + (u j - ss j).
record Rule (m : ℕ) : Set (c ⊔ˡ p) where
  field
    x  : Carrier
    r  : ℚ
    ys : Fin m → Carrier
    ss : Fin m → ℚ
    valid : ∀ w t → (∀ i → C (ys i ∙ w) (ss i + t)) → C (x ∙ w) (r + t)

-- Maximum of a nonempty finite family is attained.
max-attained : ∀ {m} (f : Fin (ℕ.suc m) → ℚ) → Σ (Fin (ℕ.suc m)) (λ j → ∀ i → f i ≤ f j)
max-attained {ℕ.zero} f = zero , (λ { zero → ≤-refl })
max-attained {ℕ.suc m} f with max-attained {m} (λ i → f (suc i))
... | j , wj = pick (≤-total (f zero) (f (suc j)))
  where
    pick : f zero ≤ f (suc j) ⊎ f (suc j) ≤ f zero → Σ _ _
    pick (inj₁ q) = suc j , (λ { zero → q ; (suc i) → wj i })
    pick (inj₂ q) = zero , (λ { zero → ≤-refl ; (suc i) → ≤-trans (wj i) q })

rule-row : ∀ {m} (ru : Rule m) (u : Fin m → ℚ) → (∀ i → C (Rule.ys ru i) (u i)) → ∀ j
         → (∀ i → u i + - Rule.ss ru i ≤ u j + - Rule.ss ru j)
         → ∀ {lx} → LowerBound (Rule.x ru) lx → lx ≤ Rule.r ru + (u j + - Rule.ss ru j)
rule-row {m} ru u cu j win {lx} lbx = lbx _ (C⇒H {Rule.x ru} cx)
  where
    open Rule ru
    t : ℚ
    t = u j + - ss j
    step : ∀ i → C (ys i ∙ ε) (ss i + t)
    step i = cong (CommutativeMonoid.sym M (identityʳ (ys i))) (up (cu i) (≤-trans (≤-reflexive (eq (u i) (ss i))) (+-mono-≤ (≤-refl {ss i}) (win i))))
      where eq : ∀ u s → u ≡ s + (u + - s)
            eq = solve-∀
    cx : C x (r + t)
    cx = cong (identityʳ x) (valid ε t step)

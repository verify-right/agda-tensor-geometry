{-# OPTIONS --safe --without-K #-}
-- The jet matrix of the mixed-radix basis G^u·X^v at unit-separated nodes, and its injectivity below a level.
-- Nodes a₀, …, a_{s−1} (pairwise differences units), multiplicity r, G = Π(X − aⱼ). Rows are pairs (node a, order i < r),
-- columns are pairs (power u < r, digit v < s), both flattened to Fin (r·s) by `Data.Fin.combine` with the order i resp.
-- the power u as major index and level. The column index u·s + v is the degree of G^u X^v. The entry is the i-th Hasse
-- jet of G^u X^v at a:
--     Φ ρ κ = coeff (taylor a (G^u X^v)) i.
--   * Φ ρ κ = 0 when i < u (`Polynomial.MixedRadixBasis.mrb-jet-below`): Φ is block lower-triangular for the level;
--   * for i = u the entry is H(a)^u · aᵛ, H(a) = G′(a) a unit (`mrb-jet-diag′`), so the diagonal block at level L is
--     the Vandermonde matrix at the nodes scaled by units, which is injective (`Arithmetic.VandermondeInverse.V-inj`).
-- Hence `LinearAlgebra.LevelTriangular` gives: if Σ_κ Φ ρ κ · wκ = 0 on all rows of order below N ≤ r, then wκ = 0 for
-- all κ with power u < N.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MixedRadixJets {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; coeff; eval; X; eval-*; eval-const; const)
open import Polynomial.ListTaylor R using (taylor; pow)
open import Polynomial.UnitNodeVanishing R using (Sep; Unit)
open import Polynomial.MixedRadixBasis R using (mrb; mrb-jet-below; mrb-jet-diag′; unit-pow)
import Arithmetic.VandermondeInverse R as VI
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective; level-injective-below)
open import LinearAlgebra.LevelTriangularTensor R using (tensor-injective-below)
open import LinearAlgebra.LevelTriangularPower R using (powerLevel; power-injective-below)
open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroˡ; zeroʳ; *-assoc)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityˡ to +ᴿ-identityˡ; *-comm to *ᴿ-comm)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Kronecker commutativeSemiring using (sum-combine; power)
import Data.Fin.Properties as FP
open import Relation.Nullary using (Dec; yes; no)
import Polynomial.IntegerSolver R as PS
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; remQuot; combine)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FPX
open import Data.List.Base using (List; _∷_; length; lookup)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as ≡

eval-X : ∀ a → eval X a ≈ a
eval-X a = PS.solve 1 (λ a → PS.con (+ 0) PS.:+ a PS.:* (PS.con (+ 1) PS.:+ a PS.:* PS.con (+ 0)) PS.:= a) refl a

-- Evaluating Xᵛ is the power.
eval-X-pow : ∀ a v → eval (pow X v) a ≈ VI.pw a v
eval-X-pow a zero = eval-const 1# a
eval-X-pow a (suc v) = trans (eval-* X (pow X v) a) (*ᴿ-cong (eval-X a) (eval-X-pow a v))

sum-zero′ : ∀ {n} (f : Fin n → Carrier) → (∀ p → f p ≈ 0#) → sum f ≈ 0#
sum-zero′ {zero} f z = refl
sum-zero′ {suc n} f z = trans (+ᴿ-cong (z Fin.zero) (sum-zero′ (λ p → f (Fin.suc p)) (λ p → z (Fin.suc p)))) (+ᴿ-identityˡ 0#)

-- A sum of terms vanishing off one index is the term at that index.
sum-single : ∀ {n} (f : Fin n → Carrier) (q : Fin n) → (∀ p → p ≡.≢ q → f p ≈ 0#) → sum f ≈ f q
sum-single {suc n} f Fin.zero off = trans (+ᴿ-cong refl (sum-zero′ (λ p → f (Fin.suc p)) (λ p → off (Fin.suc p) (λ ())))) (CommutativeRing.+-identityʳ R _)
sum-single {suc n} f (Fin.suc q) off = trans (+ᴿ-cong (off Fin.zero (λ ())) (sum-single (λ p → f (Fin.suc p)) q (λ p ne → off (Fin.suc p) (λ e → ne (FP.suc-injective e))))) (+ᴿ-identityˡ _)

member : ∀ (as : List Carrier) (i : Fin (length as)) → Any (lookup as i ≈_) as
member (a ∷ as) Fin.zero = here refl
member (a ∷ as) (Fin.suc i) = there (member as i)

module _ (as : List Carrier) (sep : Sep as) (r : ℕ) where

  s = length as

  node : Fin s → Carrier
  node = lookup as

  -- Row (i, a) and column (u, v), flattened with the order i resp. the power u as major index.
  Φ : Matrix (r ℕ.* s) (r ℕ.* s)
  Φ ρ κ = coeff (taylor (node (proj₂ (remQuot {r} s ρ))) (mrb (toℕ (proj₁ (remQuot {r} s κ))) (toℕ (proj₂ (remQuot {r} s κ))) as))
                (toℕ (proj₁ (remQuot {r} s ρ)))

  level : Fin (r ℕ.* s) → ℕ
  level ρ = toℕ (proj₁ (remQuot {r} s ρ))

  triangular : Triangular Φ level
  triangular ρ κ lt = mrb-jet-below as (node a) (member as a) u v i lt
    where
    a = proj₂ (remQuot {r} s ρ)
    i = toℕ (proj₁ (remQuot {r} s ρ))
    u = toℕ (proj₁ (remQuot {r} s κ))
    v = toℕ (proj₂ (remQuot {r} s κ))

  Φ-comb : ∀ (i : Fin r) (a : Fin s) (u : Fin r) (v : Fin s) →
    Φ (combine i a) (combine u v) ≡.≡ coeff (taylor (node a) (mrb (toℕ u) (toℕ v) as)) (toℕ i)
  Φ-comb i a u v = ≡.cong₂ (λ p q → coeff (taylor (node (proj₂ p)) (mrb (toℕ (proj₁ q)) (toℕ (proj₂ q)) as)) (toℕ (proj₁ p)))
    (FP.remQuot-combine {r} {s} i a) (FP.remQuot-combine {r} {s} u v)

  levelc : ∀ (u : Fin r) (v : Fin s) → level (combine u v) ≡.≡ toℕ u
  levelc u v = ≡.cong (λ p → toℕ (proj₁ p)) (FP.remQuot-combine {r} {s} u v)

  unit-cancel′ : ∀ {h y} → Unit h → h * y ≈ 0# → y ≈ 0#
  unit-cancel′ {h} {y} (h′ , hh) e = trans (sym (CommutativeRing.*-identityˡ R y))
    (trans (*ᴿ-cong (sym (trans (*ᴿ-comm h′ h) hh)) refl) (trans (*-assoc h′ h y) (trans (*ᴿ-cong refl e) (zeroʳ h′))))

  Cofactor : Fin s → Set (c ⊔ ℓ)
  Cofactor a = Σ Poly (λ H → Unit (eval H (node a)) ×
    (∀ u v → coeff (taylor (node a) (mrb u v as)) u ≈ eval (pow H u) (node a) * eval (pow X v) (node a)))

  -- The equation of the row (u₀, a), reduced to the Vandermonde system for the diagonal block.
  row-zero : ∀ (L : ℕ) (w : Fin (r ℕ.* s) → Carrier) (u₀ : Fin r) → toℕ u₀ ≡.≡ L →
    (∀ q → level q ≡.≢ L → w q ≈ 0#) → (∀ ρ → level ρ ≡.≡ L → sum (λ κ′ → Φ ρ κ′ * w κ′) ≈ 0#) →
    ∀ a → Cofactor a → sum (λ v → VI.V as sep a v * w (combine u₀ v)) ≈ 0#
  row-zero L w u₀ eq off img a (H , unit , diag) = unit-cancel′ (unit-pow unit (toℕ u₀)) (trans collapse rowzero)
    where
    hh = eval (pow H (toℕ u₀)) (node a)
    ρ = combine u₀ a
    x : Fin s → Carrier
    x v = w (combine u₀ v)
    rowzero : sum (λ κ′ → Φ ρ κ′ * w κ′) ≈ 0#
    rowzero = img ρ (≡.trans (levelc u₀ a) eq)
    Φ-diag : ∀ v → Φ ρ (combine u₀ v) ≈ hh * VI.pw (node a) (toℕ v)
    Φ-diag v = trans (CommutativeRing.reflexive R (Φ-comb u₀ a u₀ v))
      (trans (diag (toℕ u₀) (toℕ v)) (*ᴿ-cong refl (eval-X-pow (node a) (toℕ v))))
    -- other powers u ≠ u₀ carry w = 0
    outer : sum {r} (λ u → sum {s} (λ v → Φ ρ (combine u v) * w (combine u v))) ≈ sum {s} (λ v → Φ ρ (combine u₀ v) * x v)
    outer = sum-single {r} (λ u → sum {s} (λ v → Φ ρ (combine u v) * w (combine u v))) u₀ λ u ne →
      sum-zero′ {s} (λ v → Φ ρ (combine u v) * w (combine u v)) (λ v → trans (*ᴿ-cong refl (off (combine u v) (λ lv → ne (FP.toℕ-injective (≡.trans (≡.sym (levelc u v)) (≡.trans lv (≡.sym eq))))))) (zeroʳ _))
    collapse : hh * sum (λ v → VI.V as sep a v * x v) ≈ sum (λ κ′ → Φ ρ κ′ * w κ′)
    collapse = trans (*-distribˡ-sum hh (λ v → VI.V as sep a v * x v))
      (sym (trans (sum-combine r {s} (λ κ′ → Φ ρ κ′ * w κ′))
        (trans outer (sum-cong-≋ {s} (λ v → trans (*ᴿ-cong (Φ-diag v) refl) (*-assoc hh (VI.pw (node a) (toℕ v)) (x v)))))))

  diag-injective : (∀ a → Cofactor a) → ∀ L → DiagonalInjective Φ level L
  diag-injective cof L w off img κ = by-level (level κ NP.≟ L)
    where
    u₀ = proj₁ (remQuot {r} s κ)
    v₀ = proj₂ (remQuot {r} s κ)
    by-level : Dec (level κ ≡.≡ L) → w κ ≈ 0#
    by-level (no ne) = off κ ne
    by-level (yes eq) = ≡.subst (λ z → w z ≈ 0#) (FP.combine-remQuot {r} s κ) (main eq)
      where
      main : level κ ≡.≡ L → w (combine u₀ v₀) ≈ 0#
      main e = VI.V-inj as sep (λ v → w (combine u₀ v)) (λ _ → 0#)
        (λ a → trans (row-zero L w u₀ e off img a (cof a)) (sym (sum-zero′ (λ k → VI.V as sep a k * 0#) (λ k → zeroʳ _)))) v₀

  cofactors : ∀ a → Cofactor a
  cofactors a = mrb-jet-diag′ (node a) sep (member as a)

  -- One variable: vanishing jets of order below N force the coefficients with power below N to vanish.
  jets-injective-below : ∀ N (w : Fin (r ℕ.* s) → Carrier) →
    (∀ ρ → level ρ < N → sum (λ κ → Φ ρ κ * w κ) ≈ 0#) → ∀ κ → level κ < N → w κ ≈ 0#
  jets-injective-below N = level-injective-below Φ level N triangular (λ L _ → diag-injective cofactors L)

  -- Two variables: for an array w of mixed-radix coefficients, if every jet of total order i₁ + i₂ < N vanishes at every
  -- pair of nodes, then wκ₁κ₂ = 0 whenever u₁ + u₂ < N.
  bivariate-injective-below : ∀ N (w : Fin (r ℕ.* s) → Fin (r ℕ.* s) → Carrier) →
    (∀ ρ₁ ρ₂ → level ρ₁ ℕ.+ level ρ₂ < N → sum (λ κ₁ → sum (λ κ₂ → Φ ρ₁ κ₁ * Φ ρ₂ κ₂ * w κ₁ κ₂)) ≈ 0#) →
    ∀ κ₁ κ₂ → level κ₁ ℕ.+ level κ₂ < N → w κ₁ κ₂ ≈ 0#
  bivariate-injective-below N = tensor-injective-below Φ level Φ level triangular triangular N
    (λ L _ → diag-injective cofactors L) (λ L _ → diag-injective cofactors L)

  -- Any number k of variables: vanishing jets of total order below N force the mixed-radix coefficients of total power below N
  -- to vanish (`LinearAlgebra.LevelTriangularPower`).
  jets-power-injective-below : ∀ k N (w : Fin ((r ℕ.* s) ^ k) → Carrier) →
    (∀ ρ → powerLevel level k ρ < N → sum (λ κ → power k Φ ρ κ * w κ) ≈ 0#) → ∀ κ → powerLevel level k κ < N → w κ ≈ 0#
  jets-power-injective-below k N = power-injective-below level Φ k triangular N (λ L _ → diag-injective cofactors L)

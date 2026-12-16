{-# OPTIONS --safe --without-K #-}
-- The jet matrix of the mixed-radix basis G^u·X^v at unit-separated nodes, and its injectivity below a level.
-- Nodes a₀, …, a_{s−1} (pairwise differences units), multiplicity r, G = Π(X − aⱼ). Rows are pairs (node a, order i < r),
-- columns are pairs (digit v < s, power u < r), both flattened to Fin (s·r) by `Data.Fin.remQuot` with the order i
-- resp. the power u as minor index and level. The entry is the i-th Hasse jet of G^u X^v at a:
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
open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroˡ; zeroʳ; *-assoc)
  renaming (*-cong to *ᴿ-cong; +-cong to +ᴿ-cong; +-identityˡ to +ᴿ-identityˡ; *-comm to *ᴿ-comm)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Kronecker commutativeSemiring using (sum-combine)
import Data.Fin.Properties as FP
open import Relation.Nullary using (Dec; yes; no)
import Polynomial.IntegerSolver R as PS
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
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

  -- Row (a, i) and column (v, u), both flattened with the order resp. power as minor index.
  Φ : Matrix (s ℕ.* r) (s ℕ.* r)
  Φ ρ κ = coeff (taylor (node (proj₁ (remQuot {s} r ρ))) (mrb (toℕ (proj₂ (remQuot {s} r κ))) (toℕ (proj₁ (remQuot {s} r κ))) as))
                (toℕ (proj₂ (remQuot {s} r ρ)))

  level : Fin (s ℕ.* r) → ℕ
  level ρ = toℕ (proj₂ (remQuot {s} r ρ))

  triangular : Triangular Φ level
  triangular ρ κ lt = trans (≡-coeff) (mrb-jet-below as (node a) (member as a) u v i lt)
    where
    a = proj₁ (remQuot {s} r ρ)
    i = toℕ (proj₂ (remQuot {s} r ρ))
    u = toℕ (proj₂ (remQuot {s} r κ))
    v = toℕ (proj₁ (remQuot {s} r κ))
    ≡-coeff : Φ ρ κ ≈ coeff (taylor (node a) (mrb u v as)) i
    ≡-coeff = refl

  Φ-comb : ∀ (a : Fin s) (i : Fin r) (v : Fin s) (u : Fin r) →
    Φ (combine a i) (combine v u) ≡.≡ coeff (taylor (node a) (mrb (toℕ u) (toℕ v) as)) (toℕ i)
  Φ-comb a i v u = ≡.cong₂ (λ p q → coeff (taylor (node (proj₁ p)) (mrb (toℕ (proj₂ q)) (toℕ (proj₁ q)) as)) (toℕ (proj₂ p)))
    (FP.remQuot-combine {s} {r} a i) (FP.remQuot-combine {s} {r} v u)

  unit-cancel′ : ∀ {h y} → Unit h → h * y ≈ 0# → y ≈ 0#
  unit-cancel′ {h} {y} (h′ , hh) e = trans (sym (CommutativeRing.*-identityˡ R y))
    (trans (*ᴿ-cong (sym (trans (*ᴿ-comm h′ h) hh)) refl) (trans (*-assoc h′ h y) (trans (*ᴿ-cong refl e) (zeroʳ h′))))

  levelc : ∀ (v : Fin s) (u : Fin r) → level (combine v u) ≡.≡ toℕ u
  levelc v u = ≡.cong (λ p → toℕ (proj₂ p)) (FP.remQuot-combine {s} {r} v u)

  Cofactor : Fin s → Set (c ⊔ ℓ)
  Cofactor a = Σ Poly (λ H → Unit (eval H (node a)) ×
    (∀ u v → coeff (taylor (node a) (mrb u v as)) u ≈ eval (pow H u) (node a) * eval (pow X v) (node a)))

  -- The equation of the row (a, u₀), reduced to the Vandermonde system for the diagonal block.
  row-zero : ∀ (L : ℕ) (w : Fin (s ℕ.* r) → Carrier) (u₀ : Fin r) → toℕ u₀ ≡.≡ L →
    (∀ q → level q ≡.≢ L → w q ≈ 0#) → (∀ ρ → level ρ ≡.≡ L → sum (λ κ′ → Φ ρ κ′ * w κ′) ≈ 0#) →
    ∀ a → Cofactor a → sum (λ v → VI.V as sep a v * w (combine v u₀)) ≈ 0#
  row-zero L w u₀ eq off img a (H , unit , diag) = unit-cancel′ (unit-pow unit (toℕ u₀)) (trans collapse rowzero)
    where
    hh = eval (pow H (toℕ u₀)) (node a)
    ρ = combine a u₀
    x : Fin s → Carrier
    x v = w (combine v u₀)
    rowzero : sum (λ κ′ → Φ ρ κ′ * w κ′) ≈ 0#
    rowzero = img ρ (≡.trans (levelc a u₀) eq)
    Φ-diag : ∀ v → Φ ρ (combine v u₀) ≈ hh * VI.pw (node a) (toℕ v)
    Φ-diag v = trans (CommutativeRing.reflexive R (Φ-comb a u₀ v u₀))
      (trans (diag (toℕ u₀) (toℕ v)) (*ᴿ-cong refl (eval-X-pow (node a) (toℕ v))))
    inner : ∀ v → sum (λ u → Φ ρ (combine v u) * w (combine v u)) ≈ Φ ρ (combine v u₀) * x v
    inner v = sum-single (λ u → Φ ρ (combine v u) * w (combine v u)) u₀ λ u ne →
      trans (*ᴿ-cong refl (off (combine v u) (λ lv → ne (FP.toℕ-injective (≡.trans (≡.sym (levelc v u)) (≡.trans lv (≡.sym eq))))))) (zeroʳ _)
    collapse : hh * sum (λ v → VI.V as sep a v * x v) ≈ sum (λ κ′ → Φ ρ κ′ * w κ′)
    collapse = trans (*-distribˡ-sum hh (λ v → VI.V as sep a v * x v))
      (sym (trans (sum-combine s (λ κ′ → Φ ρ κ′ * w κ′))
        (sum-cong-≋ (λ v → trans (inner v) (trans (*ᴿ-cong (Φ-diag v) refl) (*-assoc hh (VI.pw (node a) (toℕ v)) (x v)))))))

  diag-injective : (∀ a → Cofactor a) → ∀ L → DiagonalInjective Φ level L
  diag-injective cof L w off img κ = by-level (level κ NP.≟ L)
    where
    by-level : Dec (level κ ≡.≡ L) → w κ ≈ 0#
    by-level (no ne) = off κ ne
    by-level (yes eq) = ≡.subst (λ z → w z ≈ 0#) (FP.combine-remQuot {s} r κ) (main (proj₁ (remQuot {s} r κ)) (≡.trans (≡.sym (levelc (proj₁ (remQuot {s} r κ)) (proj₂ (remQuot {s} r κ)))) (≡.trans (≡.cong level (FP.combine-remQuot {s} r κ)) eq)))
      where
      main : ∀ v → toℕ (proj₂ (remQuot {s} r κ)) ≡.≡ L → w (combine v (proj₂ (remQuot {s} r κ))) ≈ 0#
      main v e = VI.V-inj as sep (λ v′ → w (combine v′ u₀)) (λ _ → 0#)
        (λ a → trans (row-zero L w u₀ e off img a (cof a)) (sym (sum-zero′ (λ k → VI.V as sep a k * 0#) (λ k → zeroʳ _)))) v
        where u₀ = proj₂ (remQuot {s} r κ)

  cofactors : ∀ a → Cofactor a
  cofactors a = mrb-jet-diag′ (node a) sep (member as a)

  -- One variable: vanishing jets of order below N force the coefficients with power below N to vanish.
  jets-injective-below : ∀ N (w : Fin (s ℕ.* r) → Carrier) →
    (∀ ρ → level ρ < N → sum (λ κ → Φ ρ κ * w κ) ≈ 0#) → ∀ κ → level κ < N → w κ ≈ 0#
  jets-injective-below N = level-injective-below Φ level N triangular (λ L _ → diag-injective cofactors L)

  -- Two variables: for an array w of mixed-radix coefficients, if every jet of total order i₁ + i₂ < N vanishes at every
  -- pair of nodes, then wκ₁κ₂ = 0 whenever u₁ + u₂ < N.
  bivariate-injective-below : ∀ N (w : Fin (s ℕ.* r) → Fin (s ℕ.* r) → Carrier) →
    (∀ ρ₁ ρ₂ → level ρ₁ ℕ.+ level ρ₂ < N → sum (λ κ₁ → sum (λ κ₂ → Φ ρ₁ κ₁ * Φ ρ₂ κ₂ * w κ₁ κ₂)) ≈ 0#) →
    ∀ κ₁ κ₂ → level κ₁ ℕ.+ level κ₂ < N → w κ₁ κ₂ ≈ 0#
  bivariate-injective-below N = tensor-injective-below Φ level Φ level triangular triangular N
    (λ L _ → diag-injective cofactors L) (λ L _ → diag-injective cofactors L)

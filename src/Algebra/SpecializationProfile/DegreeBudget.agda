{-# OPTIONS --safe --without-K #-}
-- The degree budget of a polynomial matrix: if every entry of A has degree at most a, then δ R ≤ a·R.
--
-- Two ingredients:
--   * `le-det`: a j × j minor of a matrix with entries of degree ≤ a has degree ≤ a·j. This is the Leibniz expansion
--     det = Σ_σ ε(σ)·∏ᵢ A(i, σᵢ), where ε(σ) is a constant and each product has degree ≤ a·j. The proof tracks
--     the bound `Le a p` (every coefficient above a vanishes), so it needs no case split on the zero polynomial except in
--     the product rule `le-*`, which uses deg(pq) = deg p + deg q over a field.
--   * `dvd-low`: if t^k divides m, the coefficients of m below t^k vanish, so a nonzero m of degree d has k ≤ d.
-- With `minor-order` of `Algebra.SpecializationProfile` (t^{δ R} divides every R-minor) and `minors-not-vanish` (some
-- R-minor is nonzero) this gives `degree-budget`. The argument is by contradiction, so no minor is exhibited.
-- Reference: the sum-of-orders bound ord_t(det) ≤ deg(det) used for degree-bounded matrices, e.g. eq. (5.2) of the
--   rank-method note on specialization profiles; S. Lang, Algebra, Ch. XIII §4 (Leibniz formula).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.DegreeBudget {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField
  using (Poly; polyRing; Ring; X; coeff; coeff-+; _≈ₚ_; at; coeffs; _+ₚ_; _*ₚ_; -ₚ_; const; zero-*; *-zeroʳ)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; above; leading; View; view; zero-poly; degree; module Domain)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (X-shift)
open import Algebra.UniformizerValuation polyRing using (Dvd; πpow)
open import Algebra.SmithDivisors polyRing using (prefix)
import Algebra.SmithShape polyRing as S
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.Determinant polyRing using (det; box; term; D; weighted)
open import Matrix.Determinant.Sign polyRing using (ε; sgn; Pr)
import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid polyRing) as Sum
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (<-cmp)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as P
import LinearAlgebra.FieldIntegral

private
  module K = CommutativeRing Ring
  module Pl = CommutativeRing polyRing
  open Domain (LinearAlgebra.FieldIntegral.integral isField inverse) using (degree-*)

-- Every coefficient above a vanishes.
record Le (a : ℕ) (p : Poly) : Set where
  constructor le
  field bound : ∀ n → a < n → coeff p n ≡ 𝟘
open Le

le-cong : ∀ {a p q} → p ≈ₚ q → Le a p → Le a q
le-cong e h = le λ n lt → P.trans (P.sym (at e n)) (bound h n lt)

le-mono : ∀ {a b p} → a ≤ b → Le a p → Le b p
le-mono ab h = le λ n lt → bound h n (ℕP.≤-<-trans ab lt)

le-cast : ∀ {a b p} → a ≡ b → Le a p → Le b p
le-cast P.refl h = h

le-zero : ∀ {a} → Le a []
le-zero = le λ n _ → P.refl

le-+ : ∀ {a p q} → Le a p → Le a q → Le a (p +ₚ q)
le-+ {p = p} {q} hp hq = le λ n lt → P.trans (coeff-+ p q n) (P.trans (P.cong₂ _⊕_ (bound hp n lt) (bound hq n lt)) (K.+-identityʳ 𝟘))

le-const : ∀ c → Le 0 (const c)
le-const c = le λ { (suc n) _ → P.refl }

le-neg-const : ∀ c → Le 0 (-ₚ const c)
le-neg-const c = le λ { (suc n) _ → P.refl }

-- A polynomial with Le a has degree ≤ a, or is zero.
degree≤ : ∀ {a p d} → Le a p → Degree p d → d ≤ a
degree≤ {a} {d = d} h D with ℕP.<-cmp d a
... | tri< lt _ _ = ℕP.<⇒≤ lt
... | tri≈ _ eq _ = ℕP.≤-reflexive eq
... | tri> _ _ gt = ⊥-elim (leading D (bound h d gt))

le-* : ∀ {a b p q} → Le a p → Le b q → Le (a + b) (p *ₚ q)
le-* {a} {b} {p} {q} hp hq with view p | view q
... | zero-poly z | _ = le-cong (≈-sym′ (zero-* {p} q z)) le-zero
  where ≈-sym′ : ∀ {x y} → x ≈ₚ y → y ≈ₚ x
        ≈-sym′ e = coeffs λ n → P.sym (at e n)
... | degree _ _ _ | zero-poly z = le-cong (coeffs λ n → P.sym (at (Pl.trans (Pl.*-congˡ {p} z) (*-zeroʳ p)) n)) le-zero
... | degree d Dp _ | degree e Dq _ =
  le-mono (ℕP.+-mono-≤ (degree≤ hp Dp) (degree≤ hq Dq)) (le λ n lt → above (degree-* Dp Dq) n lt)

-- Constants: the sign polynomial ε σ.
le-sgn : ∀ {m} (x y : Fin m) → Le 0 (sgn x y)
le-sgn x y with <-cmp x y
... | tri< _ _ _ = le-const 𝟙
... | tri≈ _ _ _ = le-zero
... | tri> _ _ _ = le-neg-const 𝟙

le-Pr : ∀ {m d} (x : Fin m) (v : Vec (Fin m) d) → Le 0 (Pr x v)
le-Pr x [] = le-const 𝟙
le-Pr x (y ∷ v) = le-* {0} {0} (le-sgn x y) (le-Pr x v)

le-ε : ∀ {m d} (v : Vec (Fin m) d) → Le 0 (ε v)
le-ε [] = le-const 𝟙
le-ε (x ∷ v) = le-* {0} {0} (le-Pr x v) (le-ε v)

-- Sums.
le-sum : ∀ {a n} (f : Fin n → Poly) → (∀ i → Le a (f i)) → Le a (Sum.sum f)
le-sum {n = zero} f h = le-zero
le-sum {n = suc n} f h = le-+ (h Fin.zero) (le-sum (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i)))

le-box : ∀ {a m d} (F : Vec (Fin m) d → Poly) → (∀ v → Le a (F v)) → Le a (box F)
le-box {d = zero} F h = h []
le-box {d = suc d} F h = le-sum _ (λ x → le-box (λ v → F (x ∷ v)) (λ v → h (x ∷ v)))

-- A product of j entries of degree ≤ a has degree ≤ a·j.
le-term : ∀ {a m} d (M : Fin d → Fin m → Poly) → (∀ i x → Le a (M i x)) → ∀ (σ : Vec (Fin m) d) →
  Le (a * d) (term (tabulate M) σ)
le-term {a} zero M h [] = le-cast (P.sym (ℕP.*-zeroʳ a)) (le-const 𝟙)
le-term {a} (suc d) M h (x ∷ σ) = le-cast (P.sym (ℕP.*-suc a d))
  (le-* {a} {a * d} (h Fin.zero x) (le-term d (λ i → M (Fin.suc i)) (λ i → h (Fin.suc i)) σ))

-- Leibniz: a j × j minor of a matrix with entries of degree ≤ a has degree ≤ a·j.
le-det : ∀ {a j} (M : Matrix j j) → (∀ x y → Le a (M x y)) → Le (a * j) (det M)
le-det {a} {j} M h = le-box (λ σ → ε σ Pl.* term (tabulate M) σ) (λ σ → le-* {0} {a * j} (le-ε σ) (le-term j M h σ))

------------------------------------------------------------------------
-- Multiples of t^k have no coefficients below degree k.

dvd-low : ∀ k m → Dvd (πpow T k) m → ∀ n → n < k → coeff m n ≡ 𝟘
dvd-low zero m _ n ()
dvd-low (suc k) m (y , e) n lt = go n lt
  where
  e′ : m ≈ₚ (𝟘 ∷ (πpow T k *ₚ y))
  e′ = Pl.trans e (Pl.trans (Pl.*-assoc X (πpow T k) y) (X-shift (πpow T k *ₚ y)))
  go : ∀ n → n < suc k → coeff m n ≡ 𝟘
  go zero _ = at e′ 0
  go (suc n) (s≤s lt′) = P.trans (at e′ (suc n)) (dvd-low k (πpow T k *ₚ y) (y , Pl.refl) n lt′)

------------------------------------------------------------------------
-- δ R ≤ a·R.

module _ {m n} {M : Matrix m n} (r : S.Result M) where
  -- If every entry of M has degree at most a, then δ R ≤ a·R: the order of a nonzero R-minor is at most its degree.
  degree-budget : ∀ a → (∀ i j → Le a (M i j)) → δ′ r (R r) ≤ a * R r
  degree-budget a h = ℕP.≮⇒≥ λ lt → minors-not-vanish r (λ i j → vanish i j lt)
    where
    vanish : ∀ (i : Fin (R r) → Fin m) (j : Fin (R r) → Fin n) → a * R r < δ′ r (R r) → det (λ u v → M (i u) (j v)) Pl.≈ Pl.0#
    vanish i j lt with view (det (λ u v → M (i u) (j v)))
    ... | zero-poly z = z
    ... | degree d D _ = ⊥-elim (leading D (dvd-low (δ′ r (R r)) _ (minor-order r (R r) ℕP.≤-refl i j) d
          (ℕP.≤-<-trans (degree≤ (le-det (λ u v → M (i u) (j v)) (λ u v → h (i u) (j v))) D) lt)))

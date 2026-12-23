{-# OPTIONS --safe --without-K #-}
-- The bordered minor of A + t·B for A = diag(I_r, 0): degree bound and linear coefficient (over a field K).
--
-- Let Ā, B̄ be (r+1)×(r+1) matrices over K such that Ā has the shape [[0, 0], [0, I_r]] (first row and first column
-- zero, lower right block I_r). In the application Ā is the minor of A = diag(I_r, 0) on the rows {1..r} ∪ {r+i} and the
-- columns {1..r} ∪ {r+j}, and B̄ is the same minor of B. The polynomial matrix `pm Ā B̄` has entries Āᵤᵥ + t·B̄ᵤᵥ.
--   * `degree-bound`: det (pm Ā B̄) has degree ≤ r+1 (`Algebra.SpecializationProfile.DegreeBudget.le-det` with a = 1).
--   * `bordered-coeff`: its coefficient of t is B̄₀₀. The first row of `pm Ā B̄` is t·(B̄₀ᵥ), so det = t·det N with
--     N = [[B̄₀ᵥ], [pm rows]]; the constant coefficient of det N is det N(0) = det [[B̄₀₀, *], [0, I_r]] = B̄₀₀
--     (evaluation at 0 is a ring homomorphism, `Matrix.Determinant.Hom`; first-column expansion `det-block`).
--   * `eval-pm`: evaluation at τ of the polynomial minor is the minor of Ā + τ·B̄.
-- Hence if det(Ā + τB̄) vanishes at r+2 unit-separated nodes (`bordered-zero`), the polynomial of degree ≤ r+1 is zero
-- (`Polynomial.UnitNodeVanishing.zero-of-values`) and B̄₀₀ = 0. Distinct nodes suffice over a field (`sep-of-distinct`).
-- Reference: H. Flanders, On spaces of linear transformations with bounded rank, J. London Math. Soc. 37 (1962) 10-16
--   (the first-order coefficient argument); S. Lang, Algebra, Ch. IV §1 (a polynomial of degree d has at most d roots).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Matrix.BorderedMinor {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField
  using (Poly; polyRing; Ring; X; const; coeff; eval; eval-+; eval-*; eval-const; eval-neg; eval-cong; _+ₚ_; _*ₚ_; _≈ₚ_; at; coeffs; coeff-+)
open import Algebra.SpecializationProfile.DegreeBudget isField _≟_ inverse 1≢0
  using (Le; le; le-det; le-+; le-*; le-const; le-mono; le-cast)
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (X-shift)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.Base (CommutativeRing.semiring Ring) using () renaming (Matrix to KMatrix; I to Iᴷ)
open import Matrix.Determinant polyRing using (det; det-cong; det-row-scale; ∏)
import Matrix.Determinant Ring as DK
import Matrix.Determinant.Block Ring as BK
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Empty using (⊥-elim)
import Polynomial.ListRing Ring as LR
open import Polynomial.UnitNodeVanishing Ring using (Sep; sep-cons; sep-nil; Lt; zero-of-values)
open import Data.List.Relation.Unary.AllPairs as AP using (AllPairs)
import Data.List.Relation.Unary.All as All
open import Algebra.Properties.Ring (CommutativeRing.ring Ring) using (x∙y⁻¹≈ε⇒x≈y)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as P
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_; con)
open import Data.Integer.Base using (+_)

private
  module K = CommutativeRing Ring
  module Pl = CommutativeRing polyRing

------------------------------------------------------------------------
-- Evaluation at τ is a ring homomorphism K[t] → K.

evalHom : ∀ τ → IsRingHomomorphism (CommutativeRing.rawRing polyRing) (CommutativeRing.rawRing Ring) (λ p → eval p τ)
evalHom τ = record
  { -‿homo = λ p → eval-neg p τ
  ; isSemiringHomomorphism = record
    { 1#-homo = eval-const 𝟙 τ
    ; isNearSemiringHomomorphism = record
      { *-homo = λ p q → eval-* p q τ
      ; +-isMonoidHomomorphism = record
        { ε-homo = P.refl
        ; isMagmaHomomorphism = record
          { homo = λ p q → eval-+ p q τ
          ; isRelHomomorphism = record { cong = eval-cong τ } } } } } }

-- eval commutes with det.
det-eval : ∀ τ {n} (M : Fin n → Fin n → Poly) → eval (det M) τ ≡ DK.det (λ i j → eval (M i j) τ)
det-eval τ M = det-hom M
  where open import Matrix.Determinant.Hom polyRing Ring (λ p → eval p τ) (evalHom τ) using (det-hom)

eval-X : ∀ τ → eval X τ ≡ τ
eval-X τ = solve 1 (λ x → con (+ 0) :+ x :* (con (+ 1) :+ x :* con (+ 0)) := x) P.refl τ

coeff0-eval : ∀ p → coeff p 0 ≡ eval p 𝟘
coeff0-eval [] = P.refl
coeff0-eval (a ∷ p) = P.sym (P.trans (P.cong (a ⊕_) (K.zeroˡ (eval p 𝟘))) (K.+-identityʳ a))

------------------------------------------------------------------------
-- The polynomial matrix Ā + t·B̄.

pm : ∀ {m n} → KMatrix m n → KMatrix m n → Matrix m n
pm Ā B̄ x y = const (Ā x y) +ₚ (X *ₚ const (B̄ x y))

eval-pm : ∀ {m n} (Ā B̄ : KMatrix m n) τ x y → eval (pm Ā B̄ x y) τ ≡ Ā x y ⊕ (τ ⊗ B̄ x y)
eval-pm Ā B̄ τ x y = P.trans (eval-+ (const (Ā x y)) (X *ₚ const (B̄ x y)) τ)
  (P.cong₂ _⊕_ (eval-const (Ā x y) τ)
    (P.trans (eval-* X (const (B̄ x y)) τ) (P.cong₂ _⊗_ (eval-X τ) (eval-const (B̄ x y) τ))))

le-X : Le 1 X
le-X = le λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc n)) _ → P.refl }

le-pm : ∀ {m n} (Ā B̄ : KMatrix m n) x y → Le 1 (pm Ā B̄ x y)
le-pm Ā B̄ x y = le-+ (le-mono z≤n (le-const (Ā x y))) (le-* {1} {0} le-X (le-const (B̄ x y)))

-- Degree ≤ r+1.
degree-bound : ∀ {r} (Ā B̄ : KMatrix (suc r) (suc r)) → Le (suc r) (det (pm Ā B̄))
degree-bound {r} Ā B̄ = le-cast (ℕP.*-identityˡ (suc r)) (le-det (pm Ā B̄) (le-pm Ā B̄))

------------------------------------------------------------------------
-- The linear coefficient.

private
  const0+ : ∀ q → const 𝟘 +ₚ q ≈ₚ q
  const0+ q = coeffs λ n → P.trans (coeff-+ (const 𝟘) q n) (P.trans (P.cong (_⊕ coeff q n) (c0 n)) (K.+-identityˡ _))
    where c0 : ∀ n → coeff (const 𝟘) n ≡ 𝟘
          c0 zero = P.refl
          c0 (suc n) = P.refl

  prod1 : ∀ n → ∏ {n = n} (λ _ → const 𝟙) Pl.≈ const 𝟙
  prod1 zero = Pl.refl
  prod1 (suc n) = Pl.trans (Pl.*-cong {const 𝟙} {const 𝟙} Pl.refl (prod1 n)) (Pl.*-identityˡ (const 𝟙))

module _ {r : ℕ} (Ā B̄ : KMatrix (suc r) (suc r))
  (hz : ∀ v → Ā Fin.zero v ≡ 𝟘) (hl : ∀ a → Ā (Fin.suc a) Fin.zero ≡ 𝟘) (hI : ∀ a b → Ā (Fin.suc a) (Fin.suc b) ≡ Iᴷ a b) where

  private
    N : Matrix (suc r) (suc r)
    N Fin.zero v = const (B̄ Fin.zero v)
    N (Fin.suc a) v = pm Ā B̄ (Fin.suc a) v

    xs : Fin (suc r) → Poly
    xs Fin.zero = X
    xs (Fin.suc a) = const 𝟙

    scaled : ∀ u v → pm Ā B̄ u v Pl.≈ (xs u Pl.* N u v)
    scaled Fin.zero v = Pl.trans (P.subst (λ z → (const z +ₚ (X *ₚ const (B̄ Fin.zero v))) ≈ₚ (X *ₚ const (B̄ Fin.zero v)))
                                   (P.sym (hz v)) (const0+ _)) Pl.refl
    scaled (Fin.suc a) v = Pl.sym (Pl.*-identityˡ _)

    ∏xs : ∏ xs Pl.≈ X
    ∏xs = Pl.trans (Pl.*-cong {X} {X} Pl.refl (prod1 r)) (Pl.*-identityʳ X)

    factor : det (pm Ā B̄) Pl.≈ (X Pl.* det N)
    factor = Pl.trans (det-cong {M = pm Ā B̄} {N = λ i j → xs i Pl.* N i j} scaled)
      (Pl.trans (det-row-scale xs N) (Pl.*-cong {∏ xs} {X} {det N} {det N} ∏xs Pl.refl))

    -- N evaluated at 0.
    E : KMatrix (suc r) (suc r)
    E u v = eval (N u v) 𝟘

    E-top : ∀ v → E Fin.zero v ≡ B̄ Fin.zero v
    E-top v = eval-const (B̄ Fin.zero v) 𝟘

    E-low : ∀ a v → E (Fin.suc a) v ≡ Ā (Fin.suc a) v
    E-low a v = P.trans (eval-pm Ā B̄ 𝟘 (Fin.suc a) v) (P.trans (P.cong (Ā (Fin.suc a) v ⊕_) (K.zeroˡ _)) (K.+-identityʳ _))

    detE : DK.det E ≡ B̄ Fin.zero Fin.zero
    detE = P.trans (BK.det-block E (λ i → P.trans (E-low i Fin.zero) (hl i)))
      (P.trans (P.cong₂ _⊗_ (E-top Fin.zero)
          (P.trans (DK.det-cong {M = λ i j → E (Fin.suc i) (Fin.suc j)} {N = Iᴷ} (λ i j → P.trans (E-low i (Fin.suc j)) (hI i j)))
                   (DK.det-identity r)))
        (K.*-identityʳ _))

  -- Coefficient of t in the bordered minor.
  bordered-coeff : coeff (det (pm Ā B̄)) 1 ≡ B̄ Fin.zero Fin.zero
  bordered-coeff = P.trans (at (Pl.trans factor (X-shift (det N))) 1)
    (P.trans (coeff0-eval (det N)) (P.trans (det-eval 𝟘 N) detE))

------------------------------------------------------------------------
-- Vanishing at r+2 nodes forces B̄₀₀ = 0.

private
  coeff≡ : ∀ p n → LR.coeff p n ≡ coeff p n
  coeff≡ [] n = P.refl
  coeff≡ (a ∷ p) zero = P.refl
  coeff≡ (a ∷ p) (suc n) = coeff≡ p n

  eval≡ : ∀ p x → LR.eval p x ≡ eval p x
  eval≡ [] x = P.refl
  eval≡ (a ∷ p) x = P.cong (λ v → a ⊕ (x ⊗ v)) (eval≡ p x)

-- Distinct nodes of a field are unit-separated.
sep-of-distinct : ∀ {ns} → AllPairs _≢_ ns → Sep ns
sep-of-distinct AP.[] = sep-nil
sep-of-distinct (ne AP.∷ rest) = sep-cons (All.map (λ {b} a≢b → unit a≢b) ne) (sep-of-distinct rest)
  where
  unit : ∀ {a b} → a ≢ b → ∃ λ y → (b ⊕ (⊖ a)) ⊗ y ≡ 𝟙
  unit {a} {b} a≢b = inverse (b ⊕ (⊖ a)) (λ e → a≢b (P.sym (x∙y⁻¹≈ε⇒x≈y b a e)))

-- A polynomial of degree ≤ d vanishing at more than d unit-separated nodes is zero.
root-bound : ∀ {d p} ns → Sep ns → d < length ns → Le d p → All (λ τ → eval p τ ≡ 𝟘) ns → ∀ k → coeff p k ≡ 𝟘
root-bound {d} {p} ns sep lt h vs k = P.trans (P.sym (coeff≡ p k)) (LR.at (zero-of-values ns sep p lt′ vs′) k)
  where
  lt′ : Lt (length ns) p
  lt′ i l≤i = P.trans (coeff≡ p i) (Le.bound h i (ℕP.<-≤-trans lt l≤i))
  vs′ : All (λ a → LR.eval p a ≡ 𝟘) ns
  vs′ = All.map (λ {a} e → P.trans (eval≡ p a) e) vs

module _ {r : ℕ} (Ā B̄ : KMatrix (suc r) (suc r))
  (hz : ∀ v → Ā Fin.zero v ≡ 𝟘) (hl : ∀ a → Ā (Fin.suc a) Fin.zero ≡ 𝟘) (hI : ∀ a b → Ā (Fin.suc a) (Fin.suc b) ≡ Iᴷ a b) where

  -- If det(Ā + τB̄) = 0 at r+2 unit-separated nodes τ, then B̄₀₀ = 0.
  bordered-zero : ∀ ns → Sep ns → length ns ≡ suc (suc r) →
    All (λ τ → DK.det (λ u v → Ā u v ⊕ (τ ⊗ B̄ u v)) ≡ 𝟘) ns → B̄ Fin.zero Fin.zero ≡ 𝟘
  bordered-zero ns sep len vs = P.trans (P.sym (bordered-coeff Ā B̄ hz hl hI))
    (root-bound ns sep (P.subst (suc r <_) (P.sym len) (ℕP.n<1+n (suc r))) (degree-bound Ā B̄) (All.map vanish vs) 1)
    where
    vanish : ∀ {τ} → DK.det (λ u v → Ā u v ⊕ (τ ⊗ B̄ u v)) ≡ 𝟘 → eval (det (pm Ā B̄)) τ ≡ 𝟘
    vanish {τ} z = P.trans (det-eval τ (pm Ā B̄)) (P.trans (DK.det-cong (λ u v → eval-pm Ā B̄ τ u v)) z)

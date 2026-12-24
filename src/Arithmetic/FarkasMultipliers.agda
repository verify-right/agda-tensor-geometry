{-# OPTIONS --safe --without-K #-}
-- Farkas' lemma with multiplier-list certificates.
--
-- `Arithmetic.FarkasComplete.farkas` gives a derivation tree `Der S (0 , b)`.
-- Flattening the tree yields multipliers yᵢ ≥ 0 on rows of S with
--   Σ yᵢ aᵢ = 0  (as functions of x)   and   Σ yᵢ bᵢ < 0,
-- which is the certificate checked by `Arithmetic.FarkasCertificate`.
--
--   flatten            Der S r gives weighted rows of S with Σ y a·x = a_r·x, Σ y b = b_r.
--   farkas-multipliers a system has a solution or a multiplier certificate.
--   certificate-excludes-solution
--                      the two alternatives exclude each other (farkas-sound).
--   infeasible⇔certificate
--                      no solution iff a multiplier certificate exists.
--
-- Reference: Schrijver, Theory of Linear and Integer Programming, Cor. 7.1e.
module Arithmetic.FarkasMultipliers where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (map-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Vec.Base using (Vec)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)

open import Arithmetic.FarkasComplete as FC
  using (Row; row; Sat; Der; ax; zero; add; scl; _⊕_; _⊙_; dot; 0ᵛ; dot-0; farkas; der-sound)
import Arithmetic.FarkasCertificate as Cert

module _ {n : ℕ} (S : List (Row n)) where

  private module C = Cert

  -- A row of S with a non-negative multiplier.
  record Weighted : Set where
    constructor weighted
    field
      source : Row n
      member : source ∈ S
      y      : ℚ
      y≥0    : 0ℚ ≤ y

  toCert : Weighted → C.Row {Vec ℚ n}
  toCert (weighted r _ y y≥0) = C.row (dot (Row.a r)) (Row.b r) y y≥0

  combW : List Weighted → Vec ℚ n → ℚ
  combW ws = C.comb (map toCert ws)

  rhsW : List Weighted → ℚ
  rhsW ws = C.rhs (map toCert ws)

  nonneg-* : ∀ {q y} → 0ℚ ≤ q → 0ℚ ≤ y → 0ℚ ≤ q * y
  nonneg-* {q} {y} q≥0 y≥0 =
    Q.nonNegative⁻¹ (q * y) {{Q.nonNeg*nonNeg⇒nonNeg q {{nonNegative q≥0}} y {{nonNegative y≥0}}}}

  scaleW : ∀ {q} → 0ℚ ≤ q → Weighted → Weighted
  scaleW {q} q≥0 (weighted r m y y≥0) = weighted r m (q * y) (nonneg-* q≥0 y≥0)

  ring₃ : ∀ y f c d → (y * f + c) + d ≡ y * f + (c + d)
  ring₃ = solve-∀

  ring₄ : ∀ q y f c → (q * y) * f + q * c ≡ q * (y * f + c)
  ring₄ = solve-∀

  ring₅ : ∀ y b c d → (y * b + c) + d ≡ y * b + (c + d)
  ring₅ = ring₃

  combW-++ : ∀ xs ys x → combW (xs ++ ys) x ≡ combW xs x + combW ys x
  combW-++ [] ys x = sym (Q.+-identityˡ _)
  combW-++ (w ∷ xs) ys x =
    trans (cong (C.Row.y (toCert w) * C.Row.f (toCert w) x +_) (combW-++ xs ys x))
          (sym (ring₃ (C.Row.y (toCert w)) (C.Row.f (toCert w) x) (combW xs x) (combW ys x)))

  rhsW-++ : ∀ xs ys → rhsW (xs ++ ys) ≡ rhsW xs + rhsW ys
  rhsW-++ [] ys = sym (Q.+-identityˡ _)
  rhsW-++ (w ∷ xs) ys =
    trans (cong (C.Row.y (toCert w) * C.Row.b (toCert w) +_) (rhsW-++ xs ys))
          (sym (ring₃ (C.Row.y (toCert w)) (C.Row.b (toCert w)) (rhsW xs) (rhsW ys)))

  combW-scale : ∀ {q} (q≥0 : 0ℚ ≤ q) ws x → combW (map (scaleW q≥0) ws) x ≡ q * combW ws x
  combW-scale {q} q≥0 [] x = sym (Q.*-zeroʳ q)
  combW-scale {q} q≥0 (w ∷ ws) x =
    trans (cong (C.Row.y (toCert (scaleW q≥0 w)) * C.Row.f (toCert w) x +_) (combW-scale q≥0 ws x)) (ring₄ q (C.Row.y (toCert w)) (C.Row.f (toCert w) x) (combW ws x))

  rhsW-scale : ∀ {q} (q≥0 : 0ℚ ≤ q) ws → rhsW (map (scaleW q≥0) ws) ≡ q * rhsW ws
  rhsW-scale {q} q≥0 [] = sym (Q.*-zeroʳ q)
  rhsW-scale {q} q≥0 (w ∷ ws) =
    trans (cong (C.Row.y (toCert (scaleW q≥0 w)) * C.Row.b (toCert w) +_) (rhsW-scale q≥0 ws)) (ring₄ q (C.Row.y (toCert w)) (C.Row.b (toCert w)) (rhsW ws))

  -- Flattening a derivation into multipliers.
  flatten : ∀ {r} → Der S r →
    ∃ λ ws → (∀ x → combW ws x ≡ dot (Row.a r) x) × rhsW ws ≡ Row.b r
  flatten (ax {r} m) = weighted r m 1ℚ (Q.nonNegative⁻¹ 1ℚ) ∷ [] ,
    (λ x → trans (Q.+-identityʳ _) (Q.*-identityˡ _)) ,
    trans (Q.+-identityʳ _) (Q.*-identityˡ _)
  flatten zero = [] , (λ x → sym (dot-0 x)) , refl
  flatten (add {row a b} {row a' b'} d e) with flatten d | flatten e
  ... | ws , hc , hr | ws' , hc' , hr' =
    ws ++ ws' ,
    (λ x → trans (combW-++ ws ws' x)
             (trans (cong₂ _+_ (hc x) (hc' x)) (sym (FC.dot-+ a a' x)))) ,
    trans (rhsW-++ ws ws') (cong₂ _+_ hr hr')
  flatten (scl {q} {row a b} q≥0 d) with flatten d
  ... | ws , hc , hr =
    map (scaleW q≥0) ws ,
    (λ x → trans (combW-scale q≥0 ws x)
             (trans (cong (q *_) (hc x)) (sym (FC.dot-scale q a x)))) ,
    trans (rhsW-scale q≥0 ws) (cong (q *_) hr)

  Certificate : Set
  Certificate = ∃ λ ws → (∀ x → combW ws x ≡ 0ℚ) × rhsW ws < 0ℚ

  -- Theorem (Farkas alternative with multipliers).
  farkas-multipliers : (∃ λ x → All (Sat x) S) ⊎ Certificate
  farkas-multipliers with farkas _ S
  ... | inj₁ sol = inj₁ sol
  ... | inj₂ (b , neg , d) = inj₂ (cert (flatten d) neg)
    where
      cert : ∀ {b} → (∃ λ ws → (∀ x → combW ws x ≡ dot (Row.a (row 0ᵛ b)) x) × rhsW ws ≡ b)
             → b < 0ℚ → Certificate
      cert (ws , hc , hr) neg =
        ws , (λ x → trans (hc x) (dot-0 x)) , Q.<-respˡ-≡ (sym hr) neg

  feasible-toCert : ∀ ws {x} → All (Sat x) S → C.Feasible (map toCert ws) x
  feasible-toCert [] sat = []
  feasible-toCert (w ∷ ws) sat = All.lookup sat (Weighted.member w) ∷ feasible-toCert ws sat

  -- Theorem. A certificate excludes every solution (FarkasCertificate.farkas-sound).
  certificate-excludes-solution : Certificate → ∀ x → All (Sat x) S → ⊥
  certificate-excludes-solution (ws , z , neg) x sat =
    C.farkas-sound (map toCert ws) z neg x (feasible-toCert ws sat)

  -- Theorem. S has no solution iff it has a multiplier certificate.
  infeasible⇔certificate : ((∀ x → All (Sat x) S → ⊥) → Certificate) × (Certificate → ∀ x → All (Sat x) S → ⊥)
  infeasible⇔certificate = from , certificate-excludes-solution
    where
      from : (∀ x → All (Sat x) S → ⊥) → Certificate
      from no with farkas-multipliers
      ... | inj₁ (x , sat) with no x sat
      ... | ()
      from no | inj₂ c = c

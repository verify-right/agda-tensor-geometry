{-# OPTIONS --safe --without-K #-}
-- Upper bounds for the tilted mean A/Z and variance V/Z² at tilt a/b,
-- in cleared form (Lemma 15 (b), (c) of the fermionic state count).
-- Put s = b² − a² (so a² + s = b²) and let T₁, T₂ be the geometric sums of
-- GeometricSizing.  Termwise p = u/(u+v) ≤ u/v and p(1−p) ≤ u/v, hence
--   A·b^{2N} ≤ b·T₁·Z,      Vc·b^{2N} ≤ b·T₂·Z²
-- (induction on N), and the closed forms bound₁, bound₂ give
--   s²·A ≤ b·a·(b²+a²)·Z,   s³·V ≤ b·a·(b⁴+6a²b²+a⁴)·Z².
module Arithmetic.TiltEndpoints where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.TiltModes
open import Arithmetic.GeometricSizing using (T₁; T₂; bound₁; bound₂; n2)

------------------------------------------------------------------------
-- One-mode inductive steps (v = b·P with P = (b²)^N)

core₁ : ∀ {d u P b Tt Z A} → 0ℤ ≤ d → 0ℤ ≤ u → 0ℤ ≤ P → 0ℤ ≤ b → 0ℤ ≤ Z →
  A * P ≤ b * Tt * Z →
  (d * u * Z + (u + b * P) * A) * ((b * b) * P) ≤ b * ((b * b) * Tt + d * u) * ((u + b * P) * Z)
core₁ {d} {u} {P} {b} {Tt} {Z} {A} pd pu pP pb pZ IH =
  drop-rem {y = R} (e d u P b Tt Z A) nn
  where
  R = (u + b * P) * (b * b) * (b * Tt * Z - A * P) + b * d * u * u * Z
  nn : 0ℤ ≤ R
  nn = 0≤+ (0≤* (0≤* (0≤+ pu (0≤* pb pP)) (0≤* pb pb)) (ℤ.i≤j⇒0≤j-i IH))
           (0≤* (0≤* (0≤* (0≤* pb pd) pu) pu) pZ)
  e : ∀ d u P b Tt Z A →
      (d * u * Z + (u + b * P) * A) * ((b * b) * P) + ((u + b * P) * (b * b) * (b * Tt * Z - A * P) + b * d * u * u * Z)
      ≡ b * ((b * b) * Tt + d * u) * ((u + b * P) * Z)
  e = solve-∀

core₂ : ∀ {d u P b Tt Z Vv} → 0ℤ ≤ d → 0ℤ ≤ u → 0ℤ ≤ P → 0ℤ ≤ b → 0ℤ ≤ Z →
  Vv * P ≤ b * Tt * (Z * Z) →
  (d * d * u * (b * P) * (Z * Z) + ((u + b * P) * (u + b * P)) * Vv) * ((b * b) * P)
  ≤ b * ((b * b) * Tt + d * d * u) * (((u + b * P) * Z) * ((u + b * P) * Z))
core₂ {d} {u} {P} {b} {Tt} {Z} {Vv} pd pu pP pb pZ IH =
  drop-rem {y = R} (e d u P b Tt Z Vv) nn
  where
  R = (u + b * P) * (u + b * P) * (b * b) * (b * Tt * (Z * Z) - Vv * P)
      + b * d * d * u * u * (u + + 2 * (b * P)) * (Z * Z)
  nn : 0ℤ ≤ R
  nn = 0≤+ (0≤* (0≤* (0≤* (0≤+ pu (0≤* pb pP)) (0≤+ pu (0≤* pb pP))) (0≤* pb pb)) (ℤ.i≤j⇒0≤j-i IH))
           (0≤* (0≤* (0≤* (0≤* (0≤* (0≤* pb pd) pd) pu) pu)
                      (0≤+ pu (0≤* n2 (0≤* pb pP)))) (0≤* pZ pZ))
  e : ∀ d u P b Tt Z Vv →
      (d * d * u * (b * P) * (Z * Z) + ((u + b * P) * (u + b * P)) * Vv) * ((b * b) * P)
      + ((u + b * P) * (u + b * P) * (b * b) * (b * Tt * (Z * Z) - Vv * P)
         + b * d * d * u * u * (u + + 2 * (b * P)) * (Z * Z))
      ≡ b * ((b * b) * Tt + d * d * u) * (((u + b * P) * Z) * ((u + b * P) * Z))
  e = solve-∀

------------------------------------------------------------------------
-- Induction on the number of modes

-- b^{2N}·A ≤ b·T₁·Z
boundA : ∀ {a s b} → 0ℤ ≤ a → + 1 ≤ b → a * a + s ≡ b * b → ∀ N →
  AA a b N * pw (b * b) N ≤ b * T₁ a s N * ZZ a b N
boundA pa pb eq zero    = 0≤* (0≤* (0≤1 pb) ℤ.≤-refl) (+≤+ z≤n)
boundA {a} {s} {b} pa pb eq (suc N) =
  ℤ.≤-trans (core₁ (dd≥0 N) (0≤mode pa N) (0≤pw (0≤* (0≤1 pb) (0≤1 pb)) N) (0≤1 pb)
                   (0≤1 (1≤ZZ pa pb N)) (boundA pa pb eq N))
            (ℤ.≤-reflexive (cong (λ r → b * (r * T₁ a s N + dd N * (a * pw (a * a) N)) * ZZ a b (suc N))
                                 (sym eq)))

-- b^{2N}·Vc ≤ b·T₂·Z²
boundV : ∀ {a s b} → 0ℤ ≤ a → + 1 ≤ b → a * a + s ≡ b * b → ∀ N →
  VV a b N * pw (b * b) N ≤ b * T₂ a s N * (ZZ a b N * ZZ a b N)
boundV pa pb eq zero    = 0≤* (0≤* (0≤1 pb) ℤ.≤-refl) (+≤+ z≤n)
boundV {a} {s} {b} pa pb eq (suc N) =
  ℤ.≤-trans (core₂ (dd≥0 N) (0≤mode pa N) (0≤pw (0≤* (0≤1 pb) (0≤1 pb)) N) (0≤1 pb)
                   (0≤1 (1≤ZZ pa pb N)) (boundV pa pb eq N))
            (ℤ.≤-reflexive (cong (λ r → b * (r * T₂ a s N + dd N * dd N * (a * pw (a * a) N))
                                      * (ZZ a b (suc N) * ZZ a b (suc N)))
                                 (sym eq)))

------------------------------------------------------------------------
-- Closed forms

-- s²·A ≤ b·a·(b²+a²)·Z
upperA : ∀ {a s b} → 0ℤ ≤ a → 0ℤ ≤ s → + 1 ≤ b → a * a + s ≡ b * b → ∀ N →
  s * s * AA a b N ≤ b * (a * (b * b + a * a)) * ZZ a b N
upperA {a} {s} {b} pa ps pb eq N =
  cancelʳ _ _ (1≤pw (1≤* pb pb) N) (
    begin
      s * s * AA a b N * P
        ≡⟨ ℤ.*-assoc (s * s) (AA a b N) P ⟩
      s * s * (AA a b N * P)
        ≤⟨ mulˡ (0≤* ps ps) (boundA pa pb eq N) ⟩
      s * s * (b * T₁ a s N * ZZ a b N)
        ≡⟨ rearr (s * s) b (T₁ a s N) (ZZ a b N) ⟩
      b * ZZ a b N * (s * s * T₁ a s N)
        ≤⟨ mulˡ (0≤* (0≤1 pb) (0≤1 (1≤ZZ pa pb N))) bd ⟩
      b * ZZ a b N * (a * (b * b + a * a) * P)
        ≡⟨ rearr′ b (ZZ a b N) (a * (b * b + a * a)) P ⟩
      b * (a * (b * b + a * a)) * ZZ a b N * P ∎)
  where
  open ℤ.≤-Reasoning
  P = pw (b * b) N
  rearr : ∀ x b t z → x * (b * t * z) ≡ b * z * (x * t)
  rearr = solve-∀
  rearr′ : ∀ b z c P → b * z * (c * P) ≡ b * c * z * P
  rearr′ = solve-∀
  bd : s * s * T₁ a s N ≤ a * (b * b + a * a) * P
  bd = subst (λ r → s * s * T₁ a s N ≤ a * (r + a * a) * pw r N) eq (bound₁ pa ps N)

-- s³·V ≤ b·a·R₂·Z²,  R₂ = b⁴ + 6a²b² + a⁴  (V = Vc, see ProductChebyshev.V≡Vc)
upperV : ∀ {a s b} → 0ℤ ≤ a → 0ℤ ≤ s → + 1 ≤ b → a * a + s ≡ b * b → ∀ N →
  s * s * s * VV a b N
  ≤ b * (a * ((b * b) * (b * b) + + 6 * (a * a) * (b * b) + a * a * (a * a))) * (ZZ a b N * ZZ a b N)
upperV {a} {s} {b} pa ps pb eq N =
  cancelʳ _ _ (1≤pw (1≤* pb pb) N) (
    begin
      s * s * s * VV a b N * P
        ≡⟨ ℤ.*-assoc (s * s * s) (VV a b N) P ⟩
      s * s * s * (VV a b N * P)
        ≤⟨ mulˡ (0≤* (0≤* ps ps) ps) (boundV pa pb eq N) ⟩
      s * s * s * (b * T₂ a s N * (ZZ a b N * ZZ a b N))
        ≡⟨ rearr (s * s * s) b (T₂ a s N) (ZZ a b N * ZZ a b N) ⟩
      b * (ZZ a b N * ZZ a b N) * (s * s * s * T₂ a s N)
        ≤⟨ mulˡ (0≤* (0≤1 pb) (0≤* zz zz)) bd ⟩
      b * (ZZ a b N * ZZ a b N) * (a * R * P)
        ≡⟨ rearr′ b (ZZ a b N * ZZ a b N) (a * R) P ⟩
      b * (a * R) * (ZZ a b N * ZZ a b N) * P ∎)
  where
  open ℤ.≤-Reasoning
  P = pw (b * b) N
  R = (b * b) * (b * b) + + 6 * (a * a) * (b * b) + a * a * (a * a)
  zz = 0≤1 (1≤ZZ pa pb N)
  rearr : ∀ x b t z → x * (b * t * z) ≡ b * z * (x * t)
  rearr = solve-∀
  rearr′ : ∀ b z c P → b * z * (c * P) ≡ b * c * z * P
  rearr′ = solve-∀
  bd : s * s * s * T₂ a s N ≤ a * R * P
  bd = subst (λ r → s * s * s * T₂ a s N ≤ a * (r * r + + 6 * (a * a) * r + a * a * (a * a)) * pw r N)
             eq (bound₂ pa ps N)

------------------------------------------------------------------------
-- Lower endpoint: (b−a)² = 16 b  ⟹  8·A ≤ b·Z
-- (with b = k⁴, b − a = 4k²: μ(x_low) ≤ h/8)

ratio : ∀ {S A W Z K L} → 0ℤ ≤ A → 0ℤ ≤ Z → S * A ≤ W * Z → K ≤ S → W ≤ L → K * A ≤ L * Z
ratio pA pZ SA KS WL = ℤ.≤-trans (mulʳ pA KS) (ℤ.≤-trans SA (mulʳ pZ WL))

lowEnd : ∀ {a b} → 0ℤ ≤ a → a ≤ b → + 1 ≤ b → (b - a) * (b - a) ≡ + 16 * b → ∀ N →
  + 8 * AA a b N ≤ b * ZZ a b N
lowEnd {a} {b} pa ab pb hc N =
  cancelʳ _ _ (pos2 pb) (
    begin
      + 8 * AA a b N * X2
        ≡⟨ lhs-id b (AA a b N) ⟩
      + 16 * (b * b * b) * AA a b N
        ≤⟨ ratio (0≤AA pa pb N) (0≤1 (1≤ZZ pa pb N)) U Ks WL ⟩
      b * (b * (b * b + b * b)) * ZZ a b N
        ≡⟨ rhs-id b (ZZ a b N) ⟩
      b * ZZ a b N * X2 ∎)
  where
  open ℤ.≤-Reasoning
  pb0 = 0≤1 pb
  n16 : 0ℤ ≤ + 16
  n16 = +≤+ z≤n
  X2 = + 2 * (b * b * b)
  s = b * b - a * a
  aa≤bb : a * a ≤ b * b
  aa≤bb = *-mono-nn pa pa ab ab
  ps : 0ℤ ≤ s
  ps = ℤ.i≤j⇒0≤j-i aa≤bb
  eq0 : a * a + s ≡ b * b
  eq0 = e0 a b where
    e0 : ∀ a b → a * a + (b * b - a * a) ≡ b * b
    e0 = solve-∀
  U = upperA pa ps pb eq0 N
  ss-id : ∀ a b → (b * b - a * a) * (b * b - a * a) ≡ ((b - a) * (b - a)) * ((b + a) * (b + a))
  ss-id = solve-∀
  ba : b ≤ b + a
  ba = ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityʳ b))) (ℤ.+-monoʳ-≤ b pa)
  Ks : + 16 * (b * b * b) ≤ s * s
  Ks = ℤ.≤-trans (ℤ.≤-reflexive (k-id b))
         (ℤ.≤-trans (mulˡ (0≤* n16 pb0) (*-mono-nn pb0 pb0 ba ba))
           (ℤ.≤-reflexive (sym (trans (ss-id a b) (cong (λ t → t * ((b + a) * (b + a))) hc)))))
    where
    k-id : ∀ b → + 16 * (b * b * b) ≡ + 16 * b * (b * b)
    k-id = solve-∀
  WL : b * (a * (b * b + a * a)) ≤ b * (b * (b * b + b * b))
  WL = mulˡ pb0 (*-mono-nn pa (0≤+ (0≤* pb0 pb0) (0≤* pa pa)) ab (ℤ.+-monoʳ-≤ (b * b) aa≤bb))
  lhs-id : ∀ b A → + 8 * A * (+ 2 * (b * b * b)) ≡ + 16 * (b * b * b) * A
  lhs-id = solve-∀
  rhs-id : ∀ b Z → b * (b * (b * b + b * b)) * Z ≡ b * Z * (+ 2 * (b * b * b))
  rhs-id = solve-∀
  pos2 : + 1 ≤ b → + 1 ≤ + 2 * (b * b * b)
  pos2 p = ℤ.≤-trans (1≤+ (0≤1 p3) p3) (ℤ.≤-reflexive (two-id _))
    where
    p3 : + 1 ≤ b * b * b
    p3 = 1≤* (1≤* p p) p
    two-id : ∀ x → x + x ≡ + 2 * x
    two-id = solve-∀

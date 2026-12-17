{-# OPTIONS --safe --without-K #-}
-- The height tower: in Rⁿ (n ≥ 1, R any commutative ring) the n + 1 hyperplanes
--   B = {Σ v = 0}, H₀ = {v₀ = 0}, …, H_{n−1} = {v_{n−1} = 0}
-- have arrangement homology R¹ (`tower`): there is a class map λ onto R¹ = Fin 1 → R such that a cycle is a
-- boundary exactly when λ of it is 0. (Numerically the class lives in degree −(n−1); the grading is not tracked here.)
-- Proof by induction on n.
--   n = 1: B = H₀ = 0, so `HomologyIs.zero-base`.
--   n ≥ 2: split off B (`HomologyIs.step`). The deletion part is the coordinate arrangement, acyclic in all degrees
--   (`CoordinateHyperplanes.coordinate-acyclic`). The restriction (B; B ∩ Hᵢ) is the tower in R^{n−1} under
--   φ y = (−Σ y, y₀, …, y_{n−2}) with inverse ψ x = (x₁, …, x_{n−1}) (`HomologyTransport.transport`):
--   φ sends {Σ y = 0} into B ∩ H₀ and {yᵢ = 0} into B ∩ H_{i+1}.
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
module Algebra.HeightTower {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Level using (_⊔_)
open import Relation.Binary.Bundles using (Setoid)
import Algebra.Construct.Pointwise as PW
import Algebra.DeletionComplex as DC
import Algebra.DistributiveAcyclic as DA
import Algebra.HomologyIs as HI
import Algebra.HomologyTransport as HT
import Algebra.ArrangementTransport as AT
import Algebra.CoordinateHyperplanes as CH
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; :-_)

private module K = CommutativeRing R

Kn : ℕ → AbelianGroup (c ⊔ Level.zero) (ℓ ⊔ Level.zero)
Kn n = PW.abelianGroup (Fin n) K.+-abelianGroup

sum : ∀ {n} → (Fin n → K.Carrier) → K.Carrier
sum {zero} v = K.0#
sum {suc n} v = v fz K.+ sum (λ i → v (fs i))

module _ (n : ℕ) where
  private module G = AbelianGroup (Kn n)

  whole : DC.Subgroup (Kn n) ℓ
  whole = record { member = λ _ → ⊤ {ℓ} ; ε-closed = tt ; ∙-closed = λ _ _ → tt ; ⁻¹-closed = λ _ → tt ; resp = λ _ _ → tt }

  -- {v : f v = 0} for an additive functional f.
  kernel : (f : G.Carrier → K.Carrier) → (∀ {v w} → v G.≈ w → f v K.≈ f w) → f G.ε K.≈ K.0# →
           (∀ v w → f (v G.∙ w) K.≈ f v K.+ f w) → (∀ v → f (v G.⁻¹) K.≈ K.- f v) → DC.Subgroup (Kn n) ℓ
  kernel f cong f0 f+ f- = record
    { member = λ v → f v K.≈ K.0#
    ; ε-closed = f0
    ; ∙-closed = λ a b → K.trans (f+ _ _) (K.trans (K.+-cong a b) (K.+-identityʳ K.0#))
    ; ⁻¹-closed = λ a → K.trans (f- _) (K.trans (K.-‿cong a) (K.trans (K.sym (K.+-identityˡ (K.- K.0#))) (K.-‿inverseʳ K.0#)))
    ; resp = λ e a → K.trans (K.sym (cong e)) a }

  sum-cong : ∀ {m} {v w : Fin m → K.Carrier} → (∀ i → v i K.≈ w i) → sum v K.≈ sum w
  sum-cong {zero} e = K.refl
  sum-cong {suc m} e = K.+-cong (e fz) (sum-cong (λ i → e (fs i)))

  sum-0 : ∀ {m} → sum {m} (λ _ → K.0#) K.≈ K.0#
  sum-0 {zero} = K.refl
  sum-0 {suc m} = K.trans (K.+-cong K.refl (sum-0 {m})) (K.+-identityʳ K.0#)

  sum-+ : ∀ {m} (v w : Fin m → K.Carrier) → sum (λ i → v i K.+ w i) K.≈ sum v K.+ sum w
  sum-+ {zero} v w = K.sym (K.+-identityʳ K.0#)
  sum-+ {suc m} v w = K.trans (K.+-cong K.refl (sum-+ (λ i → v (fs i)) (λ i → w (fs i))))
    (S.solve 4 (λ a b x y → (a :+ b) :+ (x :+ y) := (a :+ x) :+ (b :+ y)) K.refl (v fz) (w fz) (sum (λ i → v (fs i))) (sum (λ i → w (fs i))))

  sum-neg : ∀ {m} (v : Fin m → K.Carrier) → sum (λ i → K.- v i) K.≈ K.- sum v
  sum-neg {zero} v = K.sym (K.trans (K.sym (K.+-identityˡ (K.- K.0#))) (K.-‿inverseʳ K.0#))
  sum-neg {suc m} v = K.trans (K.+-cong K.refl (sum-neg (λ i → v (fs i))))
    (S.solve 2 (λ a b → (:- a) :+ (:- b) := :- (a :+ b)) K.refl (v fz) (sum (λ i → v (fs i))))

  B : DC.Subgroup (Kn n) ℓ
  B = kernel (sum {n}) (λ e → sum-cong e) (sum-0 {n}) sum-+ sum-neg

  -- Same record as `Algebra.CoordinateHyperplanes.H`, so the coordinate acyclicity applies verbatim.
  Hc : Fin n → DC.Subgroup (Kn n) ℓ
  Hc i = record
    { member = λ v → v i K.≈ K.0#
    ; ε-closed = K.refl
    ; ∙-closed = λ a b → K.trans (K.+-cong a b) (K.+-identityʳ K.0#)
    ; ⁻¹-closed = λ a → K.trans (K.-‿cong a) (K.trans (K.sym (K.+-identityˡ (K.- K.0#))) (K.-‿inverseʳ K.0#))
    ; resp = λ e a → K.trans (K.sym (e i)) a }

  As : Fin (suc n) → DC.Subgroup (Kn n) ℓ
  As fz = B
  As (fs i) = Hc i

private
  neg0 : K.- K.0# K.≈ K.0#
  neg0 = K.trans (K.sym (K.+-identityˡ (K.- K.0#))) (K.-‿inverseʳ K.0#)

  -- a + b = 0 ⇒ −b = a
  solve-neg : ∀ {a b} → a K.+ b K.≈ K.0# → K.- b K.≈ a
  solve-neg {a} {b} e = K.trans (K.sym (K.+-identityˡ (K.- b)))
    (K.trans (K.+-cong (K.sym e) K.refl)
    (K.trans (S.solve 2 (λ a b → (a :+ b) :+ (:- b) := a) K.refl a b) K.refl))

  Z : Setoid _ _
  Z = AbelianGroup.setoid (Kn 1)

  0Z : Setoid.Carrier Z
  0Z = AbelianGroup.ε (Kn 1)

  module Step (k : ℕ) where
    N = suc (suc k)
    module G = AbelianGroup (Kn N)
    module G′ = AbelianGroup (Kn (suc k))
    module DA′ = DA (Kn N)

    φ : AT.Hom (Kn N) (Kn (suc k))
    φ = record
      { φ = λ y → λ { fz → K.- sum y ; (fs i) → y i }
      ; φ-cong = λ e → λ { fz → K.-‿cong (sum-cong (suc k) e) ; (fs i) → e i }
      ; φ-ε = λ { fz → K.trans (K.-‿cong (sum-0 (suc k) {suc k})) neg0 ; (fs i) → K.refl }
      ; φ-∙ = λ y w → λ { fz → K.trans (K.-‿cong (sum-+ (suc k) y w))
                                   (S.solve 2 (λ a b → :- (a :+ b) := (:- a) :+ (:- b)) K.refl (sum y) (sum w))
                         ; (fs i) → K.refl }
      ; φ-⁻¹ = λ y → λ { fz → K.-‿cong (sum-neg (suc k) y) ; (fs i) → K.refl } }

    ψ : AT.Hom (Kn (suc k)) (Kn N)
    ψ = record
      { φ = λ x i → x (fs i)
      ; φ-cong = λ e i → e (fs i)
      ; φ-ε = λ i → K.refl
      ; φ-∙ = λ x w i → K.refl
      ; φ-⁻¹ = λ x i → K.refl }

    φ-sum : ∀ y → sum (AT.Hom.φ φ y) K.≈ K.0#
    φ-sum y = K.-‿inverseˡ (sum y)

    X′ = whole N DA′.∩ B N
    Res : Fin N → DC.Subgroup (Kn N) ℓ
    Res i = B N DA′.∩ Hc N i

    restriction : HI.HomologyIs (Kn (suc k)) (whole (suc k)) (As (suc k)) Z 0Z → HI.HomologyIs (Kn N) X′ Res Z 0Z
    restriction = HT.transport (Kn N) (Kn (suc k)) X′ Res (whole (suc k)) (As (suc k)) φ ψ
      (λ y → tt , φ-sum y)
      (λ { fz {y} s → φ-sum y , K.trans (K.-‿cong s) neg0 ; (fs i) {y} z → φ-sum y , z })
      (λ _ → tt)
      (λ { fz {x} (s , z) → K.trans (K.sym (K.+-identityˡ _)) (K.trans (K.+-cong (K.sym z) K.refl) s) ; (fs i) (_ , z) → z })
      (λ y i → K.refl)
      (λ { {x} (_ , s) → λ { fz → solve-neg s ; (fs i) → K.refl } })
      Z 0Z

tower : ∀ m → HI.HomologyIs (Kn (suc m)) (whole (suc m)) (As (suc m)) Z 0Z
tower zero = HI.zero-base (Kn 1) (whole 1) (As 1) (λ _ → tt) zero-A
  where
  zero-A : ∀ i {x} → DC.member {G = Kn 1} (As 1 i) x → AbelianGroup._≈_ (Kn 1) x (AbelianGroup.ε (Kn 1))
  zero-A fz s fz = K.trans (K.sym (K.+-identityʳ _)) s
  zero-A (fs fz) z fz = z
tower (suc k) = HI.step (Kn (suc (suc k))) (whole (suc (suc k))) (As (suc (suc k))) Z 0Z
  (CH.coordinate-acyclic R k) (Step.restriction k (tower k))

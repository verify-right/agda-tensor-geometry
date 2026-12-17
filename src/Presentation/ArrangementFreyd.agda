{-# OPTIONS --safe --without-K #-}
-- Finite presentation of arrangement homology (Q5).
--
-- Data: a commutative ring with a weak-kernel operation (`Freyd.Kernel.WeakKernel`; fields via
-- `Freyd.FieldKernel`, ℤ via `Integer.WeakKernel`), subspaces Aᵢ = ker Rᵢ ⊆ Rⁿ (i < m, Rᵢ : r × n).
-- Free modules R^N (N = 2^m·n, flattened chains) and R^M (constraints) are presentations without relations.
--   `C`: the module of arrangement chains, the Freyd kernel of the constraint map Q (`ArrangementConstraints`);
--   `d`: the boundary δ (`ArrangementComplex`) restricted to C (`Freyd.Kernel.Lift`, possible by `δ-preserves`);
--   `d²`: d ∘ d ≈ 0, from δ·δ = 0 and injectivity of the kernel inclusion on data;
--   `H`: the homology presentation coker(boundaries → cycles) of `Freyd.Homology.CyclesAndBoundaries`.
-- Computation: every object is a matrix produced by the weak-kernel operation (Gaussian elimination over a field).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_*_ to _*ℕ_; _+_ to _+ℕ_)
open import Data.Fin.Base using (Fin)
module Presentation.ArrangementFreyd {c ℓ} (R : CommutativeRing c ℓ) (m n r : ℕ)
  (Rs : Fin m → Fin r → Fin n → CommutativeRing.Carrier R) where

open CommutativeRing R
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ·-assoc; ·-cong; ≋-refl; ≋-sym; ≋-trans; sum-zero)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; equal; _⊞_)
open Obj using (gen; rel; ρ)
open Map using (datum)
open import Freyd.Cokernel semiring using (zeroMap; stack)
open import Freyd.RingBridge R using (negM)
open import Freyd.Kernel R using (WeakKernel; kernel; inclusion; hcat; hcat-product; colL; colL-hcat; module Lift)
import Freyd.Kernel R as FK
import Freyd.Homology R as FH
import Freyd.HomologyPresentation
open import Data.Product.Base using (proj₁; proj₂)
open import Presentation.ArrangementComplex R m n using (N; δ; δ-square)
open import Presentation.ArrangementConstraints R m n r Rs using (M; Q; δ-preserves)

free : ℕ → Obj
free k = obj k 0 (λ ())

qmap : Map (free N) (free M)
qmap = map Q (λ ()) (λ ())

δmap : Map (free N) (free N)
δmap = map δ (λ ()) (λ ())

module _ (WK : WeakKernel) where
  open WeakKernel WK

  C : Obj
  C = kernel WK qmap

  ι : Map C (free N)
  ι = inclusion WK qmap

  private
    X = FK.X WK qmap
    XQ : ∀ i j → sum {N} (λ l → X i l * Q l j) ≈ 0#
    XQ i j = FK.XF≋YB WK qmap i j

    gf : ((X · δ) · Q) ≋ ((λ _ ()) · ρ (free M))
    gf i j = δ-preserves (X i) (XQ i) j

  module L = Lift WK qmap (δmap ∘ ι) (λ _ ()) gf

  d : Map C C
  d = L.lift

  private
    Tm = L.Tm
    P = FK.P WK qmap
    K₂ = FK.K₂ WK qmap
    k₁ = FK.k₁ WK qmap
    k₂ = FK.k₂ WK qmap

    X0 : ∀ {a b} (A : Matrix a N) → _≋_ {a} {b} (_·_ {a} {N} {b} A (λ _ _ → 0#)) (λ _ _ → 0#)
    X0 {a} {b} A i j = trans (sum-cong-≋ {N} (λ l → zeroʳ (A i l))) (sum-zero N)

    -- (Tm·Tm)·X = (X·δ)·δ = X·(δ·δ) = 0.
    HX : ((Tm · Tm) · X) ≋ (λ _ _ → 0#)
    HX = ≋-trans (·-assoc Tm Tm X)
      (≋-trans (·-cong {A = Tm} {A′ = Tm} ≋-refl L.TX)
      (≋-trans (≋-sym (·-assoc Tm X δ))
      (≋-trans (·-cong {B = δ} {B′ = δ} L.TX ≋-refl)
      (≋-trans (·-assoc X δ δ)
      (≋-trans (·-cong {A = X} {A′ = X} ≋-refl δ-square) (X0 {b = N} X))))))

    E0 : Matrix k₁ 0
    E0 _ ()

    V : Matrix k₁ (k₁ +ℕ 0)
    V = hcat (Tm · Tm) E0

    VM : (V · stack X (negM (ρ (free N)))) ≋ (λ _ _ → 0#)
    VM i j = trans (hcat-product (Tm · Tm) E0 X (negM (ρ (free N))) i j) (trans (+-cong (HX i j) refl) (+-identityʳ 0#))

    fac = ker-fact (stack X (negM (ρ (free N)))) V VM
    Lm = proj₁ fac

    LP : ∀ i j → (Lm · P) i j ≈ (Tm · Tm) i j
    LP i j = trans (proj₂ fac i (j Data.Fin.Base.↑ˡ 0)) (colL-hcat (Tm · Tm) E0 i j)
      where import Data.Fin.Base

  d² : (d ∘ d) ≈P zeroMap C C
  d² = equal (λ _ _ → 0#) Lm (λ i j →
    trans (+-cong refl (trans (sum-cong-≋ {k₂} (λ l → zeroˡ _)) (sum-zero k₂)))
    (trans (+-identityʳ _) (trans (sym (LP i j)) (sym (+-identityˡ _)))))

  module Homology = FH.CyclesAndBoundaries WK d d d²

  cycles : Obj
  cycles = Homology.cycles

  H : Obj
  H = Homology.homology

  -- Alternative relations: impose the incoming boundaries after passing to cycle coordinates
  -- (`Freyd.HomologyPresentation.Present`, agda-linear-algebra 266f33b); `homology-relations` shows both
  -- presentations have the same relations on the cycle generators.
  module Alternative = Freyd.HomologyPresentation.Present R WK d d d²

{-# OPTIONS --safe --without-K #-}
-- The ring identities behind the basic perturbation lemma, in any ring.
--
-- Elements d, δ, h, S with (d + δ)² = d² (`pert` : dδ + δd + δδ = 0) and S a two-sided inverse of 1 + δh.
-- Put e = 1 − dh − hd, X = Sδ, T = 1 − hSδ.
--   `T-inverse`: (1 + hδ) T = 1;
--   `maurer-cartan`: dX + Xd + XeX = 0;
--   with d′ = d + δ and k = h − hXh: `homotopy-identity` ((1 − hX)e(1 − Xh) + d′k + kd′ = 1), `kk`,
--   `incl-identity`, `proj-identity` (the operator identities making ι − hXι and π − πXh chain maps)
-- (TauCeti, Algebra/Homology/Contraction/Perturbation.lean, `perturbationSeries_maurerCartan`, revision 46e44f31436:
-- conjugate by 1 + δh and 1 + hδ to reach (d + δ)² = d²). Each step is a free ring identity checked by
-- `Algebra.NoncommutativeSolver` plus substitution of the hypotheses.
open import Algebra.Bundles using (Ring)
module Algebra.PerturbationAlgebra {c ℓ} (R : Ring c ℓ) where

open Ring R
open import Algebra.Properties.Ring R using (-0#≈0#)
open import Algebra.NoncommutativeSolver R using (Expr; var; 𝟎; 𝟏; _⊕_; _⊗_; ⊝_; ⟦_⟧; solve)
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Relation.Binary.Reasoning.Setoid setoid

module Laws (d δ h S : Carrier)
         (pert : (d * δ + δ * d) + δ * δ ≈ 0#)
         (Sl : S * (1# + δ * h) ≈ 1#) (Sr : (1# + δ * h) * S ≈ 1#) where

  private
    ρ : Fin 4 → Carrier
    ρ f0 = d
    ρ (fs f0) = δ
    ρ (fs (fs f0)) = h
    ρ (fs (fs (fs f0))) = S

    D Δ H Sv : Expr 4
    D = var f0
    Δ = var (fs f0)
    H = var (fs (fs f0))
    Sv = var (fs (fs (fs f0)))

    _−_ : Expr 4 → Expr 4 → Expr 4
    a − b = a ⊕ (⊝ b)

    one+δh one+hδ Xv Ev Tv Q Q′ : Expr 4
    one+δh = 𝟏 ⊕ (Δ ⊗ H)
    one+hδ = 𝟏 ⊕ (H ⊗ Δ)
    Xv = Sv ⊗ Δ
    Ev = (𝟏 − (D ⊗ H)) − (H ⊗ D)
    Tv = 𝟏 − ((H ⊗ Sv) ⊗ Δ)
    Q = (one+δh ⊗ Sv) − 𝟏        -- ≈ 0 by Sr
    Q′ = (Sv ⊗ one+δh) − 𝟏       -- ≈ 0 by Sl

    Q≈0 : ⟦ ρ ⟧ Q ≈ 0#
    Q≈0 = trans (+-congʳ Sr) (-‿inverseʳ 1#)
    Q′≈0 : ⟦ ρ ⟧ Q′ ≈ 0#
    Q′≈0 = trans (+-congʳ Sl) (-‿inverseʳ 1#)

  X e T : Carrier
  X = S * δ
  e = (1# - d * h) - h * d
  T = 1# - (h * S) * δ

  -- (1 + hδ)(1 − hSδ) = 1 − h Q δ.
  T-inverse : (1# + h * δ) * T ≈ 1#
  T-inverse = begin
    (1# + h * δ) * T                                     ≈⟨ solve ρ (one+hδ ⊗ Tv) (𝟏 − ((H ⊗ Q) ⊗ Δ)) _ ⟩
    1# - (h * ⟦ ρ ⟧ Q) * δ                               ≈⟨ +-congˡ (-‿cong (trans (*-congʳ (trans (*-congˡ Q≈0) (zeroʳ h))) (zeroˡ δ))) ⟩
    1# - 0#                                              ≈⟨ trans (+-congˡ -0#≈0#) (+-identityʳ 1#) ⟩
    1#                                                   ∎

  private
    Pv Yv t1 t2 t3 t4 t5 : Expr 4
    Pv = ((D ⊗ Δ) ⊕ (Δ ⊗ D)) ⊕ (Δ ⊗ Δ)
    Yv = ((D ⊗ Xv) ⊕ (Xv ⊗ D)) ⊕ ((Xv ⊗ Ev) ⊗ Xv)
    t1 = ((one+δh ⊗ D) ⊗ Q′) ⊗ Δ
    t2 = ((Q ⊗ Δ) ⊗ D) ⊗ one+hδ
    t3 = ((Q ⊗ Δ) ⊗ Ev) ⊗ Δ
    t4 = ((Δ ⊗ Ev) ⊗ Q′) ⊗ Δ
    t5 = (((Q ⊗ Δ) ⊗ Ev) ⊗ Q′) ⊗ Δ

    L0 : ∀ {x} y → x ≈ 0# → x * y ≈ 0#
    L0 y e = trans (*-congʳ e) (zeroˡ y)
    R0 : ∀ {x} y → x ≈ 0# → y * x ≈ 0#
    R0 y e = trans (*-congˡ e) (zeroʳ y)

    rest0 : ⟦ ρ ⟧ (t1 ⊕ (t2 ⊕ (t3 ⊕ (t4 ⊕ t5)))) ≈ 0#
    rest0 = trans (+-cong (L0 _ (R0 _ Q′≈0)) (trans (+-cong (L0 _ (L0 _ (L0 _ Q≈0)))
              (trans (+-cong (L0 _ (L0 _ (L0 _ Q≈0))) (trans (+-cong (L0 _ (R0 _ Q′≈0)) (L0 _ (R0 _ Q′≈0))) (+-identityʳ 0#)))
                (+-identityʳ 0#))) (+-identityʳ 0#)))
              (+-identityʳ 0#)

    conj : ⟦ ρ ⟧ ((one+δh ⊗ Yv) ⊗ one+hδ) ≈ 0#
    conj = trans (solve ρ ((one+δh ⊗ Yv) ⊗ one+hδ) (Pv ⊕ (t1 ⊕ (t2 ⊕ (t3 ⊕ (t4 ⊕ t5))))) _)
                 (trans (+-cong pert rest0) (+-identityʳ 0#))

  maurer-cartan : (d * X + X * d) + (X * e) * X ≈ 0#
  maurer-cartan = begin
    (d * X + X * d) + (X * e) * X                                ≈⟨ solve ρ Yv (((Sv ⊗ one+δh) ⊗ Yv) ⊗ (one+hδ ⊗ Tv) ⊕ ((⊝ ((Q′ ⊗ Yv) ⊗ (one+hδ ⊗ Tv))) ⊕ (⊝ (Yv ⊗ ((one+hδ ⊗ Tv) − 𝟏))))) _ ⟩
    ((S * (1# + δ * h)) * ⟦ ρ ⟧ Yv) * ((1# + h * δ) * T) + ((- ((⟦ ρ ⟧ Q′ * ⟦ ρ ⟧ Yv) * ((1# + h * δ) * T))) + (- (⟦ ρ ⟧ Yv * ((1# + h * δ) * T - 1#))))
      ≈⟨ +-cong (solve ρ (((Sv ⊗ one+δh) ⊗ Yv) ⊗ (one+hδ ⊗ Tv)) ((Sv ⊗ ((one+δh ⊗ Yv) ⊗ one+hδ)) ⊗ Tv) _)
                (+-cong (-‿cong (L0 _ (L0 _ Q′≈0))) (-‿cong (R0 _ (trans (+-congʳ T-inverse) (-‿inverseʳ 1#))))) ⟩
    (S * ⟦ ρ ⟧ ((one+δh ⊗ Yv) ⊗ one+hδ)) * T + (- 0# + - 0#)    ≈⟨ +-cong (L0 T (R0 S conj)) (trans (+-cong -0#≈0# -0#≈0#) (+-identityʳ 0#)) ⟩
    0# + 0#                                                     ≈⟨ +-identityʳ 0# ⟩
    0#                                                          ∎

  -- Perturbed data: d′ = d + δ, k = h − hXh.
  d′ k : Carrier
  d′ = d + δ
  k = h - (h * X) * h

  private
    D′ K : Expr 4
    D′ = D ⊕ Δ
    K = H − ((H ⊗ Xv) ⊗ H)

    Y≈0 : ⟦ ρ ⟧ Yv ≈ 0#
    Y≈0 = maurer-cartan

    sum0 : ∀ {a b} → a ≈ 0# → b ≈ 0# → a + b ≈ 0#
    sum0 a b = trans (+-cong a b) (+-identityʳ 0#)

  -- (A) (1 − hX) e (1 − Xh) + (d′k + kd′) = 1.
  homotopy-identity : ((1# - h * X) * e) * (1# - X * h) + (d′ * k + k * d′) ≈ 1#
  homotopy-identity = trans
    (solve ρ (((𝟏 − (H ⊗ Xv)) ⊗ Ev) ⊗ (𝟏 − (Xv ⊗ H)) ⊕ ((D′ ⊗ K) ⊕ (K ⊗ D′)))
             (𝟏 ⊕ (((H ⊗ Yv) ⊗ H) ⊕ ((⊝ ((Q ⊗ Δ) ⊗ H)) ⊕ (⊝ ((H ⊗ Q′) ⊗ Δ))))) _)
    (trans (+-congˡ (sum0 (L0 _ (R0 _ Y≈0)) (sum0 (trans (-‿cong (L0 _ (L0 _ Q≈0))) -0#≈0#) (trans (-‿cong (L0 _ (R0 _ Q′≈0))) -0#≈0#))))
           (+-identityʳ 1#))

  -- (B) k k = (1 − hX) h h (1 − Xh).
  kk : k * k ≈ ((1# - h * X) * (h * h)) * (1# - X * h)
  kk = solve ρ (K ⊗ K) (((𝟏 − (H ⊗ Xv)) ⊗ (H ⊗ H)) ⊗ (𝟏 − (Xv ⊗ H))) _

  -- (C) operator identity for the inclusion: (d + δ − dhX − δhX) − (d + eX − hXd − hXeX) = −Qδ + hY.
  incl-identity : ((d′ - (d * h) * X) - (δ * h) * X) - (((d + e * X) - (h * X) * d) - ((h * X) * e) * X) ≈ 0#
  incl-identity = trans
    (solve ρ (((D′ − ((D ⊗ H) ⊗ Xv)) − ((Δ ⊗ H) ⊗ Xv)) − (((D ⊕ (Ev ⊗ Xv)) − ((H ⊗ Xv) ⊗ D)) − (((H ⊗ Xv) ⊗ Ev) ⊗ Xv)))
             ((⊝ (Q ⊗ Δ)) ⊕ (H ⊗ Yv)) _)
    (sum0 (trans (-‿cong (L0 _ Q≈0)) -0#≈0#) (R0 _ Y≈0))

  -- (D) operator identity for the projection: δ − Xhδ − Xhd + dXh − Xe + XeXh = −Q′δ + Yh.
  proj-identity : ((((δ - (X * h) * δ) - (X * h) * d) + (d * X) * h) - X * e) + ((X * e) * X) * h ≈ 0#
  proj-identity = trans
    (solve ρ (((((Δ − ((Xv ⊗ H) ⊗ Δ)) − ((Xv ⊗ H) ⊗ D)) ⊕ ((D ⊗ Xv) ⊗ H)) − (Xv ⊗ Ev)) ⊕ (((Xv ⊗ Ev) ⊗ Xv) ⊗ H))
             ((⊝ (Q′ ⊗ Δ)) ⊕ (Yv ⊗ H)) _)
    (sum0 (trans (-‿cong (L0 _ Q′≈0)) -0#≈0#) (L0 _ Y≈0))

  open import Algebra.Properties.Group +-group using (x∙y⁻¹≈ε⇒x≈y)

  incl-commute : d′ * (1# - h * X) ≈ (1# - h * X) * (d + e * X)
  incl-commute = x∙y⁻¹≈ε⇒x≈y _ _ (trans
    (solve ρ ((D′ ⊗ (𝟏 − (H ⊗ Xv))) − ((𝟏 − (H ⊗ Xv)) ⊗ (D ⊕ (Ev ⊗ Xv))))
             (((D′ − ((D ⊗ H) ⊗ Xv)) − ((Δ ⊗ H) ⊗ Xv)) − (((D ⊕ (Ev ⊗ Xv)) − ((H ⊗ Xv) ⊗ D)) − (((H ⊗ Xv) ⊗ Ev) ⊗ Xv))) _)
    incl-identity)

  proj-commute : (1# - X * h) * d′ ≈ (d + X * e) * (1# - X * h)
  proj-commute = x∙y⁻¹≈ε⇒x≈y _ _ (trans
    (solve ρ (((𝟏 − (Xv ⊗ H)) ⊗ D′) − ((D ⊕ (Xv ⊗ Ev)) ⊗ (𝟏 − (Xv ⊗ H))))
             (((((Δ − ((Xv ⊗ H) ⊗ Δ)) − ((Xv ⊗ H) ⊗ D)) ⊕ ((D ⊗ Xv) ⊗ H)) − (Xv ⊗ Ev)) ⊕ (((Xv ⊗ Ev) ⊗ Xv) ⊗ H)) _)
    proj-identity)

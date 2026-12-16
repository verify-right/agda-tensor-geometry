{-# OPTIONS --safe --without-K #-}
-- Coefficient extraction at interpolation nodes and the quadratic equality selector.
-- Setting: d nodes u_j with unit differences (`Arithmetic.VandermondeInverse`): N·V = I, i.e.  Σ_j N k j · u_jʳ = δ_{k,r}  for k, r < d
-- (N k j = coefficient k of the j-th Lagrange basis polynomial L_j).
-- `filter-powers`:  for a polynomial Q = Σ_{w<W} q_w Yʷ with τ + W ≤ d and k < d,
--      Σ_j N k j · u_jᵗ · Q(u_j Z) , read at exponent i of the formal variable,
--      = Σ_{w<W} q_w · [k = τ + w] · [i = e(w)],
--   where e(w) = a + b + m·w is the exponent contributed by the w-th term (a, b, m arbitrary).
-- `selected`: if k = τ + w₀ the sum is its w₀-th term (zero when w₀ ≥ W); `none`: it is 0 when k < τ.
-- `quadratic-match`, `quadratic-mismatch`: with the exponents of Lemma P.M36926 (h, τ ≤ M, k = h + D, a = (M−h)², b = τ(M+2D+(M−τ)), m = 2(M−τ)),
--   at every exponent i ≤ C = 2MD + M² the extracted coefficient is q_D · [i = C] if τ = h (`quadratic-match`), and 0 otherwise.
--   The key identity (`degree-gap`): the exponent of the surviving term is C + (h − τ)².
-- Source: Alpöge, Notes/EqualitySelector/QuadraticFilter.lean (`degree_gap`, `filter_powers`, `selected_monomial`,
-- `quadratic_filter`); this is a constructive ring-level counterpart (nodes in a commutative ring with unit differences),
-- stated for coefficient arrays rather than for ℚ[X] polynomials.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.EqualitySelector {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; zeroˡ; zeroʳ; *-identityˡ; *-assoc; *-comm; +-identityʳ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; ∑-comm; I; *-distribˡ-sum; *-distribʳ-sum)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-zero; sumN-scale; sumN-single; sumN-swap)
open import Polynomial.MonomialExpansion R using (kron; kron-refl; kron-neq)
open import Finite.BoundedSumFin R using (sumN-fin)
open import Arithmetic.VandermondeInverse R using (pw; V; N; NV)
import Polynomial.IntegerSolver R as RS
open RS using (_:*_; _:=_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; length; lookup)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as ≡

pw-+ : ∀ x a b → pw x (a ℕ.+ b) ≈ pw x a * pw x b
pw-+ x zero b = sym (*-identityˡ _)
pw-+ x (suc a) b = trans (*-cong refl (pw-+ x a b)) (sym (*-assoc _ _ _))

------------------------------------------------------------------------
-- The degree gap (Lemma `degree_gap`): with h, τ ≤ M and h + D = τ + w,
--   (M−h)² + τ(M + 2D + (M−τ)) + 2(M−τ)w = 2MD + M² + (h−τ)².
-- Natural subtraction is avoided by writing M = τ + δ + p (τ ≤ h) or M = h + δ + p (h ≤ τ).

exponent : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
exponent M h D τ w = (M ∸ h) ℕ.* (M ∸ h) ℕ.+ τ ℕ.* (M ℕ.+ 2 ℕ.* D ℕ.+ (M ∸ τ)) ℕ.+ 2 ℕ.* (M ∸ τ) ℕ.* w

cutoff : ℕ → ℕ → ℕ
cutoff M D = 2 ℕ.* M ℕ.* D ℕ.+ M ℕ.* M

open import Data.Nat.Tactic.RingSolver using (solve-∀)

-- Case τ ≤ h:  h = τ + δ,  M = τ + δ + p,  w = δ + D.
gap-above : ∀ τ δ p D → exponent (τ ℕ.+ δ ℕ.+ p) (τ ℕ.+ δ) D τ (δ ℕ.+ D) ≡.≡ cutoff (τ ℕ.+ δ ℕ.+ p) D ℕ.+ δ ℕ.* δ
gap-above τ δ p D rewrite NP.m+n∸m≡n (τ ℕ.+ δ) p | ≡.cong (_∸ τ) (NP.+-assoc τ δ p) | NP.m+n∸m≡n τ (δ ℕ.+ p) = lemma τ δ p D
  where lemma : ∀ τ δ p D → p ℕ.* p ℕ.+ τ ℕ.* (τ ℕ.+ δ ℕ.+ p ℕ.+ 2 ℕ.* D ℕ.+ (δ ℕ.+ p)) ℕ.+ 2 ℕ.* (δ ℕ.+ p) ℕ.* (δ ℕ.+ D)
          ≡.≡ 2 ℕ.* (τ ℕ.+ δ ℕ.+ p) ℕ.* D ℕ.+ (τ ℕ.+ δ ℕ.+ p) ℕ.* (τ ℕ.+ δ ℕ.+ p) ℕ.+ δ ℕ.* δ
        lemma = solve-∀

-- Case h ≤ τ ≤ h + D:  τ = h + δ,  D = δ + e,  M = h + δ + p,  w = e.
gap-below : ∀ h δ e p → exponent (h ℕ.+ δ ℕ.+ p) h (δ ℕ.+ e) (h ℕ.+ δ) e ≡.≡ cutoff (h ℕ.+ δ ℕ.+ p) (δ ℕ.+ e) ℕ.+ δ ℕ.* δ
gap-below h δ e p rewrite NP.m+n∸m≡n (h ℕ.+ δ) p | ≡.cong (_∸ h) (NP.+-assoc h δ p) | NP.m+n∸m≡n h (δ ℕ.+ p) = lemma h δ e p
  where lemma : ∀ h δ e p → (δ ℕ.+ p) ℕ.* (δ ℕ.+ p) ℕ.+ (h ℕ.+ δ) ℕ.* (h ℕ.+ δ ℕ.+ p ℕ.+ 2 ℕ.* (δ ℕ.+ e) ℕ.+ p) ℕ.+ 2 ℕ.* p ℕ.* e
          ≡.≡ 2 ℕ.* (h ℕ.+ δ ℕ.+ p) ℕ.* (δ ℕ.+ e) ℕ.+ (h ℕ.+ δ ℕ.+ p) ℕ.* (h ℕ.+ δ ℕ.+ p) ℕ.+ δ ℕ.* δ
        lemma = solve-∀

open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.HankelAntiTriangular R using (I-kron)

module _ (as : List Carrier) (sep : Sep as) where

  d = length as

  node : Fin d → Carrier
  node = lookup as

  Nm = N as sep
  Vm = V as sep

  -- Σ_j N κ j · u_jʳ = [κ = r]  for r < d  (Lagrange coefficient extraction).
  extraction : ∀ (κ : Fin d) r → r < d → sum {d} (λ j → Nm κ j * pw (node j) r) ≈ kron (toℕ κ) r
  extraction κ r r<d = trans (sum-cong-≋ {d} (λ j → *-cong refl (CommutativeRing.reflexive R (≡.cong (pw (node j)) (≡.sym (FP.toℕ-fromℕ< r<d))))))
    (trans (NV as sep κ (fromℕ< r<d)) (trans (I-kron κ (fromℕ< r<d)) (CommutativeRing.reflexive R (≡.cong (kron (toℕ κ)) (FP.toℕ-fromℕ< r<d)))))

  -- Coefficient selection:  the w-th term (weight cw w) survives exactly at κ = τ + w.
  filter-powers : ∀ (κ : Fin d) τ W (cw : ℕ → Carrier) → τ ℕ.+ W ≤ d →
    sum {d} (λ j → Nm κ j * (pw (node j) τ * sumN W (λ w → cw w * pw (node j) w))) ≈ sumN W (λ w → cw w * kron (toℕ κ) (τ ℕ.+ w))
  filter-powers κ τ W cw τW≤d = trans (sum-cong-≋ {d} (λ j → trans (*-cong refl (sumN-scale W (pw (node j) τ) _))
        (trans (sumN-scale W (Nm κ j) _) (sumN-cong W (λ w _ → term j w)))))
    (trans (sum-cong-≋ {d} (λ j → sumN-fin W (λ w → cw w * (Nm κ j * pw (node j) (τ ℕ.+ w)))))
      (trans (∑-comm {d} {W} (λ j w → cw (toℕ w) * (Nm κ j * pw (node j) (τ ℕ.+ toℕ w))))
        (trans (sum-cong-≋ {W} (λ w → trans (sym (*-distribˡ-sum {d} (cw (toℕ w)) (λ j → Nm κ j * pw (node j) (τ ℕ.+ toℕ w))))
            (*-cong refl (extraction κ (τ ℕ.+ toℕ w) (NP.<-≤-trans (NP.+-monoʳ-< τ (FP.toℕ<n w)) τW≤d)))))
          (sym (sumN-fin W (λ w → cw w * kron (toℕ κ) (τ ℕ.+ w)))))))
    where
    term : ∀ j w → Nm κ j * (pw (node j) τ * (cw w * pw (node j) w)) ≈ cw w * (Nm κ j * pw (node j) (τ ℕ.+ w))
    term j w = trans (RS.solve 4 (λ n p x y → n :* (p :* (x :* y)) := x :* (n :* (p :* y))) refl (Nm κ j) (pw (node j) τ) (cw w) (pw (node j) w))
      (*-cong refl (*-cong refl (sym (pw-+ (node j) τ w))))

  -- The surviving index.
  selected : ∀ (κ : Fin d) τ w₀ W (cw : ℕ → Carrier) → toℕ κ ≡.≡ τ ℕ.+ w₀ → (∀ w → W ≤ w → cw w ≈ 0#) →
    sumN W (λ w → cw w * kron (toℕ κ) (τ ℕ.+ w)) ≈ cw w₀
  selected κ τ w₀ W cw eq vz with w₀ NP.<? W
  ... | yes lt = trans (sumN-single W _ w₀ lt (λ w _ ne → trans (*-cong refl (kron-neq _ _ (λ e → ne (NP.+-cancelˡ-≡ τ w w₀ (≡.trans (≡.sym e) eq))))) (zeroʳ _)))
    (trans (*-cong refl (trans (CommutativeRing.reflexive R (≡.cong (λ z → kron z (τ ℕ.+ w₀)) eq)) (kron-refl (τ ℕ.+ w₀)))) (CommutativeRing.*-identityʳ R _))
  ... | no ¬lt = trans (sumN-zero W _ (λ w w<W → trans (*-cong refl (kron-neq _ _ (λ e → ¬lt (≡.subst (_< W) (NP.+-cancelˡ-≡ τ w w₀ (≡.trans (≡.sym e) eq)) w<W)))) (zeroʳ _)))
    (sym (vz w₀ (NP.≮⇒≥ ¬lt)))

  -- No surviving index when τ exceeds κ.
  none : ∀ (κ : Fin d) τ W (cw : ℕ → Carrier) → toℕ κ < τ → sumN W (λ w → cw w * kron (toℕ κ) (τ ℕ.+ w)) ≈ 0#
  none κ τ W cw lt = sumN-zero W _ (λ w _ → trans (*-cong refl (kron-neq _ _ (λ e → NP.<⇒≢ (NP.<-≤-trans lt (NP.m≤m+n τ w)) e))) (zeroʳ _))

  -- Exponent of the surviving term is above the cutoff when the labels differ.
  strictly-above : ∀ i C δ → 0 < δ → i ≤ C → i ≡.≢ C ℕ.+ δ ℕ.* δ
  strictly-above i C δ δ>0 i≤C eq = NP.<⇒≢ (NP.≤-<-trans i≤C (NP.m<m+n C (NP.*-mono-≤ δ>0 δ>0))) eq

  private
    core1 : ∀ (κ : Fin d) τ δ p0 D M h (q : ℕ → Carrier) W i → h ≡.≡ τ ℕ.+ δ → M ≡.≡ h ℕ.+ p0 → 0 < δ → toℕ κ ≡.≡ h ℕ.+ D →
      (∀ w → W ≤ w → q w ≈ 0#) → i ≤ cutoff M D →
      sumN W (λ w → (q w * kron i (exponent M h D τ w)) * kron (toℕ κ) (τ ℕ.+ w)) ≈ 0#
    core1 κ τ δ p0 D .(τ ℕ.+ δ ℕ.+ p0) .(τ ℕ.+ δ) q W i ≡.refl ≡.refl δ>0 kd vz i≤C =
      trans (selected κ τ (δ ℕ.+ D) W (λ w → q w * kron i (exponent (τ ℕ.+ δ ℕ.+ p0) (τ ℕ.+ δ) D τ w)) (≡.trans kd (NP.+-assoc τ δ D))
          (λ w W≤w → trans (*-cong (vz w W≤w) refl) (zeroˡ _)))
        (trans (*-cong refl (trans (CommutativeRing.reflexive R (≡.cong (kron i) (gap-above τ δ p0 D))) (kron-neq i _ (strictly-above i _ δ δ>0 i≤C)))) (zeroʳ _))

    core2 : ∀ (κ : Fin d) h δ e p D M τ (q : ℕ → Carrier) W i → τ ≡.≡ h ℕ.+ δ → D ≡.≡ δ ℕ.+ e → M ≡.≡ τ ℕ.+ p → 0 < δ → toℕ κ ≡.≡ h ℕ.+ D →
      (∀ w → W ≤ w → q w ≈ 0#) → i ≤ cutoff M D →
      sumN W (λ w → (q w * kron i (exponent M h D τ w)) * kron (toℕ κ) (τ ℕ.+ w)) ≈ 0#
    core2 κ h δ e p .(δ ℕ.+ e) .(h ℕ.+ δ ℕ.+ p) .(h ℕ.+ δ) q W i ≡.refl ≡.refl ≡.refl δ>0 kd vz i≤C =
      trans (selected κ (h ℕ.+ δ) e W (λ w → q w * kron i (exponent (h ℕ.+ δ ℕ.+ p) h (δ ℕ.+ e) (h ℕ.+ δ) w)) (≡.trans kd (≡.sym (NP.+-assoc h δ e)))
          (λ w W≤w → trans (*-cong (vz w W≤w) refl) (zeroˡ _)))
        (trans (*-cong refl (trans (CommutativeRing.reflexive R (≡.cong (kron i) (gap-below h δ e p))) (kron-neq i _ (strictly-above i _ δ δ>0 i≤C)))) (zeroʳ _))

  -- Mismatched labels contribute nothing at or below the cutoff.
  quadratic-mismatch : ∀ (κ : Fin d) M h D τ (q : ℕ → Carrier) W i → τ ≤ M → h ≤ M → toℕ κ ≡.≡ h ℕ.+ D →
    (∀ w → W ≤ w → q w ≈ 0#) → i ≤ cutoff M D → τ ≡.≢ h →
    sumN W (λ w → (q w * kron i (exponent M h D τ w)) * kron (toℕ κ) (τ ℕ.+ w)) ≈ 0#
  quadratic-mismatch κ M h D τ q W i τ≤M h≤M kd vz i≤C ne with NP.<-cmp τ h
  ... | tri< τ<h _ _ =
        core1 κ τ (h ∸ τ) (M ∸ h) D M h q W i (≡.sym (NP.m+[n∸m]≡n (NP.<⇒≤ τ<h))) (≡.sym (NP.m+[n∸m]≡n h≤M)) (NP.m<n⇒0<n∸m τ<h) kd vz i≤C
  ... | tri≈ _ eq _ = ⊥-elim (ne eq)
  ... | tri> _ _ h<τ with τ NP.≤? h ℕ.+ D
  ...   | no τ>hD = none κ τ W (λ w → q w * kron i (exponent M h D τ w)) (≡.subst (_< τ) (≡.sym kd) (NP.≰⇒> τ>hD))
  ...   | yes τ≤hD = core2 κ h (τ ∸ h) (D ∸ (τ ∸ h)) (M ∸ τ) D M τ q W i (≡.sym (NP.m+[n∸m]≡n (NP.<⇒≤ h<τ)))
          (≡.sym (NP.m+[n∸m]≡n (NP.m≤n+o⇒m∸n≤o τ h τ≤hD))) (≡.sym (NP.m+[n∸m]≡n τ≤M)) (NP.m<n⇒0<n∸m h<τ) kd vz i≤C

  -- Matching labels: the coefficient q_D appears at the cutoff.
  quadratic-match : ∀ (κ : Fin d) M τ D (q : ℕ → Carrier) W i → τ ≤ M → toℕ κ ≡.≡ τ ℕ.+ D →
    (∀ w → W ≤ w → q w ≈ 0#) →
    sumN W (λ w → (q w * kron i (exponent M τ D τ w)) * kron (toℕ κ) (τ ℕ.+ w)) ≈ q D * kron i (cutoff M D)
  quadratic-match κ M τ D q W i τ≤M kd vz =
    trans (selected κ τ D W (λ w → q w * kron i (exponent M τ D τ w)) kd (λ w W≤w → trans (*-cong (vz w W≤w) refl) (zeroˡ _)))
      (*-cong refl (CommutativeRing.reflexive R (≡.cong (kron i) (match M τ D τ≤M))))
    where
    match : ∀ M τ D → τ ≤ M → exponent M τ D τ D ≡.≡ cutoff M D
    match M τ D le = ≡.subst (λ Mx → exponent Mx τ D τ D ≡.≡ cutoff Mx D) (NP.m+[n∸m]≡n le) (lemma τ (M ∸ τ) D)
      where
      lemma : ∀ τ p D → exponent (τ ℕ.+ p) τ D τ D ≡.≡ cutoff (τ ℕ.+ p) D
      lemma τ p D rewrite NP.m+n∸m≡n τ p = poly τ p D
        where poly : ∀ τ p D → p ℕ.* p ℕ.+ τ ℕ.* (τ ℕ.+ p ℕ.+ 2 ℕ.* D ℕ.+ p) ℕ.+ 2 ℕ.* p ℕ.* D ≡.≡ 2 ℕ.* (τ ℕ.+ p) ℕ.* D ℕ.+ (τ ℕ.+ p) ℕ.* (τ ℕ.+ p)
              poly = solve-∀

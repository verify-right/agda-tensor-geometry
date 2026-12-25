{-# OPTIONS --safe --without-K #-}
-- The Crofton wire law on the sector list: for every nonzero pair difference e
-- of the sites, with ℓ the length of e in K,
--
--   wire-sum      sumW e (sectors sites) ≈ fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)
--   wire-quarter  quarter (sumW e (sectors sites)) ≈ fr ℓ
--
-- This is the finite form of ∫_{S¹} |⟨u,e⟩| du = 4‖e‖; `quarter` is the
-- calibration 1/4 of Arithmetic.CroftonWire.
--
-- Proof. The sectors are two arcs between ±J e (Arithmetic.CroftonArcs).
--   * `signedW-arc⁺`, `signedW-arc⁻`. On the arc with ⟨·,e⟩ ≥ 0 the signed weight
--     of every sector is wt e, on the other it is wt (−e). A tie ⟨A+B,e⟩ = 0
--     is excluded by 0 < cross A B and e ≠ 0.
--   * `arc-sum`. A chain from φ-value ℓ to φ-value −ℓ has total weight 2ℓ
--     (`sumAdj-telescope`).
--   * `φV-scale`. The end values at c·J(±e) are those at J(±e), given by
--     Arithmetic.CroftonPrice.Wire for the gaps e and −e.
--   * `sumW-↭`. The sum does not depend on the order of the sectors.
module Arithmetic.CroftonTwoSite where

open import Arithmetic.ClipArcsArith using (neg-neg-v)
open import Arithmetic.ConvexSplit using (Point; scale)
open import Arithmetic.CroftonArcs using (Arcs; sectors-arcs; sectors-strict)
import Arithmetic.CroftonCircleList as CL
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
open import Arithmetic.CroftonSectors using (J; 0v; adj; pairDiffs; sectors; dot-⊞; tie⇒equal) renaming (_⊞_ to _⊞v_)
open import Arithmetic.CroftonStrict using (SP; strict-from-sorted)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonWire as CW
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; cross; dot; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)

------------------------------------------------------------------------
-- The sign of ⟨·,e⟩ at the interior ray A + B

interior-pos : ∀ {A B e} → e ≢ 0v → SP (A , B) → 0ℚ ≤ dot A e → 0ℚ ≤ dot B e → 0ℚ < dot (A ⊞v B) e
interior-pos {A} {B} {e} nz s ha hb = strict-from-sorted
  (subst (0ℚ ≤_) (sym (dot-⊞ A B e)) (Q.+-mono-≤ ha hb))
  (λ z → nz (tie⇒equal {A} {B} {e} (inj₁ (ha , hb)) (λ c → Q.<-irrefl (sym c) s) z))

interior-nonpos : ∀ {A B e} → dot A e ≤ 0ℚ → dot B e ≤ 0ℚ → ¬ (0ℚ < dot (A ⊞v B) e)
interior-nonpos {A} {B} {e} ha hb = Q.≤⇒≯ (subst (_≤ 0ℚ) (sym (dot-⊞ A B e)) (Q.+-mono-≤ ha hb))

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; _+_; _*_; -_; no-zero-divisors)
  open Embedding E
  open Lengths K E using (IsLenK; lengths; homogeneous)
  open CP.Ray
  private
    Frac = CP.Frac K E
    Ray = CP.Ray K E
    fr = CP.fr K E
    φ = CP.φ K E
    infix 4 _≈_
    infixl 6 _⊞_ _⊟_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ _⊟_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    _⊟_ = CP._⊟_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}
    quarter = CW.quarter K E

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CR.WithTotal K E tl using (φV; φV-ray)
    open CS.WithTotal K E tl using (wt; sumAdj; sumAdj-telescope; signedW; signedW-pos; signedW-neg; sumW; sumW-const; sumW-++)

    ----------------------------------------------------------------
    -- φV at a positive multiple of a ray

    scaleRay : (R : Ray) (c : ℚ) → 0ℚ < c → Ray
    scaleRay R c 0<c = CP.ray (scale c (vec R)) (ι c * len R)
      (Homogeneous.scale-len homogeneous (Q.<⇒≤ 0<c) (isLen R)) nz
      where
      nz : ι c * len R ≢ 0#
      nz h = go (no-zero-divisors h)
        where
        go : _ → _
        go (inj₁ z) = Q.<-irrefl (sym (ι-inj0 z)) 0<c
        go (inj₂ z) = len≢0 R z

    φV-scale : ∀ d (R : Ray) c → 0ℚ < c → φV d (scale c (vec R)) ≈ φ d R
    φV-scale d R c 0<c = ≈-trans {φV d (scale c (vec R))} {φ d (scaleRay R c 0<c)} {φ d R}
      (φV-ray d (scaleRay R c 0<c)) (CR.φ-scale K E d R (scaleRay R c 0<c) c (Q.<⇒≤ 0<c) refl)

    ----------------------------------------------------------------
    -- Weight of an arc

    lastV-same : ∀ x xs → CS.WithTotal.lastV K E tl x xs ≡ CL.lastV x xs
    lastV-same x []       = refl
    lastV-same x (y ∷ ys) = lastV-same y ys

    arc-sum : ∀ d ℓ x y xs → CL.lastV x xs ≡ y → φV d x ≈ fr ℓ → φV d y ≈ fr (- ℓ) →
      sumAdj d (adj (x ∷ xs)) ≈ fr (ℓ + ℓ)
    arc-sum d ℓ x y xs eq hx hy =
      ≈-trans {sumAdj d (adj (x ∷ xs))} {φV d x ⊟ φV d y} {fr (ℓ + ℓ)}
        (subst (λ v → sumAdj d (adj (x ∷ xs)) ≈ φV d x ⊟ φV d v) (trans (lastV-same x xs) eq) (sumAdj-telescope d x xs))
        (≈-trans {φV d x ⊟ φV d y} {fr ℓ ⊟ fr (- ℓ)} {fr (ℓ + ℓ)}
          (CP.⊟-cong K E {φV d x} {fr ℓ} {φV d y} {fr (- ℓ)} hx hy) (CS.⊟-fr K E ℓ))

    ----------------------------------------------------------------
    -- Signed weights on the two arcs

    signedW-arc⁺ : ∀ {e} → e ≢ 0v → ∀ {ps} → All SP ps → All (λ p → 0ℚ ≤ dot (proj₁ p) e × 0ℚ ≤ dot (proj₂ p) e) ps →
      All (λ p → signedW e p ≡ wt e (proj₁ p) (proj₂ p)) ps
    signedW-arc⁺ nz []       []              = []
    signedW-arc⁺ {e} nz {(A , B) ∷ ps} (s ∷ ss) ((a , b) ∷ hs) =
      signedW-pos e A B (interior-pos {A} {B} {e} nz s a b) ∷ signedW-arc⁺ {e} nz {ps} ss hs

    signedW-arc⁻ : ∀ {e ps} → All (λ p → dot (proj₁ p) e ≤ 0ℚ × dot (proj₂ p) e ≤ 0ℚ) ps →
      All (λ p → signedW e p ≡ wt (neg e) (proj₁ p) (proj₂ p)) ps
    signedW-arc⁻ {e} {[]}           []             = []
    signedW-arc⁻ {e} {(A , B) ∷ ps} ((a , b) ∷ hs) =
      signedW-neg e A B (interior-nonpos {A} {B} {e} a b) ∷ signedW-arc⁻ {e} {ps} hs

    ----------------------------------------------------------------
    -- The sum does not depend on the order of the sectors

    swap-⊞ : ∀ a b s → a ⊞ (b ⊞ s) ≈ b ⊞ (a ⊞ s)
    swap-⊞ a b s = ≈-trans {a ⊞ (b ⊞ s)} {(a ⊞ b) ⊞ s} {b ⊞ (a ⊞ s)}
      (≈-sym {(a ⊞ b) ⊞ s} {a ⊞ (b ⊞ s)} (CS.⊞F-assoc K E a b s))
      (≈-trans {(a ⊞ b) ⊞ s} {(b ⊞ a) ⊞ s} {b ⊞ (a ⊞ s)}
        (CS.⊞F-congˡ K E {a ⊞ b} {b ⊞ a} {s} (CS.⊞F-comm K E a b)) (CS.⊞F-assoc K E b a s))

    sumW-↭ : ∀ e {ps qs} → ps ↭ qs → sumW e ps ≈ sumW e qs
    sumW-↭ e {ps} Perm.refl = ≈-refl {sumW e ps}
    sumW-↭ e {p ∷ ps} {.p ∷ qs} (Perm.prep .p h) =
      ⊞-cong {signedW e p} {signedW e p} {sumW e ps} {sumW e qs} (≈-refl {signedW e p}) (sumW-↭ e h)
    sumW-↭ e {p ∷ q ∷ ps} {.q ∷ .p ∷ qs} (Perm.swap .p .q h) =
      ≈-trans {signedW e p ⊞ (signedW e q ⊞ sumW e ps)} {signedW e q ⊞ (signedW e p ⊞ sumW e ps)} {signedW e q ⊞ (signedW e p ⊞ sumW e qs)}
        (swap-⊞ (signedW e p) (signedW e q) (sumW e ps))
        (⊞-cong {signedW e q} {signedW e q} {signedW e p ⊞ sumW e ps} {signedW e p ⊞ sumW e qs} (≈-refl {signedW e q})
          (⊞-cong {signedW e p} {signedW e p} {sumW e ps} {sumW e qs} (≈-refl {signedW e p}) (sumW-↭ e h)))
    sumW-↭ e {ps} {qs} (Perm.trans {ys = ms} h k) =
      ≈-trans {sumW e ps} {sumW e ms} {sumW e qs} (sumW-↭ e h) (sumW-↭ e k)

    ----------------------------------------------------------------
    -- End values at x = c·J e and y = c·J(−e), for the gaps e and −e

    module Ends (e : Vec) (ℓ : Carrier) (lE : IsLenK e ℓ) (nz : e ≢ 0v)
                {c : ℚ} (0<c : 0ℚ < c) {x y : Vec} (xd : scale c (J e) ≡ x) (yd : scale c (J (neg e)) ≡ y) where
      ℓ≢0 : ℓ ≢ 0#
      ℓ≢0 = CR.len≢0 K E lE nz
      module W⁺ = CP.Wire K E (proj₁ e) (proj₂ e) ℓ lE ℓ≢0
      module W⁻ = CP.Wire K E (proj₁ (neg e)) (proj₂ (neg e)) ℓ (LengthLaws.len-neg lengths lE) ℓ≢0

      at : ∀ d (R : Ray) {v a} → scale c (vec R) ≡ v → φ d R ≈ fr a → φV d v ≈ fr a
      at d R {v} {a} eq h = subst (λ w → φV d w ≈ fr a) eq
        (≈-trans {φV d (scale c (vec R))} {φ d R} {fr a} (φV-scale d R c 0<c) h)

      -- vec rJ′ and J (neg e) differ by − − e₂ = e₂
      y′ : scale c (vec W⁺.rJ′) ≡ y
      y′ = trans (cong (λ t → scale c (t , proj₁ (neg e))) (sym (cong proj₂ (neg-neg-v e)))) yd
      x′ : scale c (vec W⁻.rJ′) ≡ x
      x′ = trans (cong (λ t → scale c (proj₂ (neg e) , t)) (cong proj₁ (neg-neg-v e))) xd

      e-at-x : φV e x ≈ fr (- ℓ)
      e-at-x = at e W⁺.rJ xd W⁺.φ-J
      e-at-y : φV e y ≈ fr ℓ
      e-at-y = at e W⁺.rJ′ y′ W⁺.φ-J′
      −e-at-x : φV (neg e) x ≈ fr ℓ
      −e-at-x = at (neg e) W⁻.rJ′ x′ W⁻.φ-J′
      −e-at-y : φV (neg e) y ≈ fr (- ℓ)
      −e-at-y = at (neg e) W⁻.rJ yd W⁻.φ-J

    ----------------------------------------------------------------
    -- The wire law

    arcs-sum : ∀ {e ℓ ps} → IsLenK e ℓ → e ≢ 0v → All SP ps → Arcs e ps → sumW e ps ≈ fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)
    arcs-sum {e} {ℓ} {ps} lE nz sp A =
      ≈-trans {sumW e ps} {sumW e (p⁺ ++ p⁻)} {fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)} (sumW-↭ e pairs)
        (≈-trans {sumW e (p⁺ ++ p⁻)} {sumW e p⁺ ⊞ sumW e p⁻} {fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)} (sumW-++ e p⁺ p⁻)
          (⊞-cong {sumW e p⁺} {fr (ℓ + ℓ)} {sumW e p⁻} {fr (ℓ + ℓ)} s⁺ s⁻))
      where
      open Arcs A
      open Ends e ℓ lE nz 0<c x-dir y-dir
      p⁺ = adj (y ∷ P)
      p⁻ = adj (x ∷ N)
      sp⁺ : All SP p⁺
      sp⁺ = AllP.++⁻ˡ p⁺ (All-resp-↭ pairs sp)
      s⁺ : sumW e p⁺ ≈ fr (ℓ + ℓ)
      s⁺ = ≈-trans {sumW e p⁺} {sumAdj e p⁺} {fr (ℓ + ℓ)}
        (sumW-const e e p⁺ (signedW-arc⁺ {e} nz {p⁺} sp⁺ (CL.adj-all {λ v → 0ℚ ≤ dot v e} {y ∷ P} P-sign)))
        (arc-sum e ℓ y x P P-end e-at-y e-at-x)
      s⁻ : sumW e p⁻ ≈ fr (ℓ + ℓ)
      s⁻ = ≈-trans {sumW e p⁻} {sumAdj (neg e) p⁻} {fr (ℓ + ℓ)}
        (sumW-const e (neg e) p⁻ (signedW-arc⁻ {e} {p⁻} (CL.adj-all {λ v → dot v e ≤ 0ℚ} {x ∷ N} N-sign)))
        (arc-sum (neg e) ℓ x y N N-end −e-at-x −e-at-y)

    wire-sum : ∀ sites {e ℓ} → e ∈ pairDiffs sites → e ≢ 0v → IsLenK e ℓ →
      sumW e (sectors sites) ≈ fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)
    wire-sum sites {e} {ℓ} mem nz lE = arcs-sum {e} {ℓ} {sectors sites} lE nz (sectors-strict sites) (sectors-arcs sites mem nz)

    wire-quarter : ∀ sites {e ℓ} → e ∈ pairDiffs sites → e ≢ 0v → IsLenK e ℓ →
      quarter (sumW e (sectors sites)) ≈ fr ℓ
    wire-quarter sites {e} {ℓ} mem nz lE =
      ≈-trans {quarter (sumW e (sectors sites))} {quarter (fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ))} {fr ℓ}
        (CW.quarter-cong K E {sumW e (sectors sites)} {fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)} (wire-sum sites mem nz lE))
        (CW.quarter-4 K E ℓ)

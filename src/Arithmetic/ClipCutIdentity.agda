{-# OPTIONS --safe --without-K #-}
-- The width identity A.6(c) for a clipped polygon.
--
-- Let X cut the closed walk D ++ U (Arithmetic.ClipDecomp). The chord
-- joins the two crossings. The cut-off piece is the walk `run X` closed by
-- the chord; the kept piece is `clipped X`, the original walk with `run X`
-- replaced by the chord. With A = run X and B the rest of the refined
-- walk, started at the second crossing, the boundary of the refined walk is
-- A ++ B, the pieces are A closed by the chord and B closed by the chord, and
-- Arithmetic.WidthLaws.cut-identity applies.
--
-- Theorem `clip-width-identity`. Over length laws with total, homogeneous
-- lengths and a distributive scaling,
--
--     W(clipped) + W(cut-off) = W(original) + ‖chord‖,
--
-- where each W is half the perimeter of the named closed walk.
module Arithmetic.ClipCutIdentity where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped; Closed; per-total; per-total-rel; perlens-total; perlens-total-rel)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous; split-additive)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonPerimeter
open import Arithmetic.WidthLaws using (cut-identity)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
import Data.Rational.Base as R
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- The rest of the refined walk, from the second crossing back to the first.
rest : ∀ {u c p₀ D U} → Cut u c p₀ D U → List Point
rest X = scale (R.1ℚ R.- Cut.s X) (Cut.ed′ X) ∷ Cut.U₃ X ++ Cut.D₁ X ++ scale (Cut.t X) (Cut.ed X) ∷ []

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
         (DS : DistribOverSum G S) (H : Homogeneous G L S) where
  open OrderedAbelianGroup G
  open LengthLaws L
  open Width G L S DS using (W)
  open import Algebra.Solver.CommutativeMonoid commutativeMonoid

  private
    Z : ∀ {u c p₀ D U} → Cut u c p₀ D U → List Point
    Z X = Cut.D₁ X ++ Cut.ed X ∷ (Cut.D₃ X ++ Cut.U₁ X) ++ Cut.ed′ X ∷ Cut.U₃ X

  go : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
    ∀ {p₁ p₂ pm z z′ x y x′ y′ p c₀} →
    Per G L (Cut.D₁ X) p₁ → Per G L (Cut.U₃ X) p₂ → Per G L (Cut.D₃ X ++ Cut.U₁ X) pm →
    IsLen (Cut.ed X) z → IsLen (scale (Cut.t X) (Cut.ed X)) x → IsLen (scale (R.1ℚ R.- Cut.t X) (Cut.ed X)) y →
    IsLen (Cut.ed′ X) z′ → IsLen (scale (Cut.s X) (Cut.ed′ X)) x′ → IsLen (scale (R.1ℚ R.- Cut.s X) (Cut.ed′ X)) y′ →
    PerLens G L (run X) p c₀ →
    ∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
      Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
      Per G L (Z X) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)
  go X {p₁} {p₂} {pm} {z} {z′} {x} {y} {x′} {y′} {c₀ = c₀} A B M le la lb le′ la′ lb′ R =
    _ , _ , _ , c₀
      , per-++ G L A (cons la (cons C (cons lb′ B)))
      , proj₁ ident
      , per-++ G L A (cons le (per-++ G L M (cons le′ B)))
      , C
      , proof
    where
    PA : Per G L (run X) (y + (pm + (x′ + 0#)))
    PA = cons lb (per-++ G L M (cons la′ nil))
    PB : Per G L (rest X) (y′ + (p₂ + (p₁ + (x + 0#))))
    PB = cons lb′ (per-++ G L B (per-++ G L A (cons la nil)))
    C : IsLen (sumV (run X)) c₀
    C = perlens-len G L R
    ident = cut-identity G L S DS {A = run X} {B = rest X} PA PB C
    zeq : z ≡ x + y
    zeq = split-additive G L S H (Cut.t≥0 X) (Cut.t≤1 X) le la lb
    zeq′ : z′ ≡ x′ + y′
    zeq′ = split-additive G L S H (Cut.s≥0 X) (Cut.s≤1 X) le′ la′ lb′
    e1 : p₁ + (x + (c₀ + (y′ + p₂))) ≡ (y′ + (p₂ + (p₁ + (x + 0#)))) + (c₀ + 0#)
    e1 = solve 5 (λ p₁ x c y′ p₂ → p₁ ⊕ (x ⊕ (c ⊕ (y′ ⊕ p₂)))
                                  ⊜ (y′ ⊕ (p₂ ⊕ (p₁ ⊕ (x ⊕ id)))) ⊕ (c ⊕ id)) refl p₁ x c₀ y′ p₂
    e2 : (y + (pm + (x′ + 0#))) + (y′ + (p₂ + (p₁ + (x + 0#)))) ≡ p₁ + (z + (pm + (z′ + p₂)))
    e2 = trans (solve 7 (λ p₁ x y pm x′ y′ p₂ →
                  (y ⊕ (pm ⊕ (x′ ⊕ id))) ⊕ (y′ ⊕ (p₂ ⊕ (p₁ ⊕ (x ⊕ id))))
                  ⊜ p₁ ⊕ ((x ⊕ y) ⊕ (pm ⊕ ((x′ ⊕ y′) ⊕ p₂)))) refl p₁ x y pm x′ y′ p₂)
           (cong₂ (λ s s′ → p₁ + (s + (pm + (s′ + p₂)))) (sym zeq) (sym zeq′))
    proof : (W (p₁ + (x + (c₀ + (y′ + p₂)))) + W ((y + (pm + (x′ + 0#))) + (c₀ + 0#)))
            ≡ (W (p₁ + (z + (pm + (z′ + p₂)))) + c₀)
    proof = trans (+-comm _ _)
      (trans (cong (W ((y + (pm + (x′ + 0#))) + (c₀ + 0#)) +_) (cong W e1))
        (trans (proj₂ (proj₂ (proj₂ ident))) (cong (λ w → W w + c₀) e2)))

  clip-width-identity-rel : ∀ {u c p₀ D U} (X : Cut u c p₀ D U) → Closed G L X →
    ∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
      Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
      Per G L (D ++ U) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)
  clip-width-identity-rel {D = D} {U = U} X K = fin (go X
    (proj₂ (per-total-rel G L pre)) (proj₂ (per-total-rel G L post))
    (proj₂ (per-total-rel G L mid))
    (proj₂ ed-has) (proj₂ ted-has) (proj₂ ued-has)
    (proj₂ ed′-has) (proj₂ ted′-has) (proj₂ ued′-has)
    (proj₂ (proj₂ (perlens-total-rel G L run-has run-sufs))))
    where
    open Closed K
    fin : (∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
        Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
        Per G L (Z X) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)) →
      ∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
        Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
        Per G L (D ++ U) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)
    fin (p⁺ , p⁻ , pz , l , P⁺ , P⁻ , PZ , C , eq) =
      p⁺ , p⁻ , pz , l , P⁺ , P⁻ , subst (λ l → Per G L l pz) (sym (Cut.edges-eq X)) PZ , C , eq

  clip-width-identity : (∀ v → ∃ λ a → IsLen v a) → ∀ {u c p₀ D U} (X : Cut u c p₀ D U) →
    ∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
      Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
      Per G L (D ++ U) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)
  clip-width-identity total {D = D} {U = U} X = fin (go X
    (proj₂ (per-total G L total (Cut.D₁ X))) (proj₂ (per-total G L total (Cut.U₃ X)))
    (proj₂ (per-total G L total (Cut.D₃ X ++ Cut.U₁ X)))
    (proj₂ (total (Cut.ed X))) (proj₂ (total _)) (proj₂ (total _))
    (proj₂ (total (Cut.ed′ X))) (proj₂ (total _)) (proj₂ (total _))
    (proj₂ (proj₂ (perlens-total G L total (run X)))))
    where
    fin : (∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
        Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
        Per G L (Z X) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)) →
      ∃ λ p⁺ → ∃ λ p⁻ → ∃ λ pz → ∃ λ l →
        Per G L (clipped X) p⁺ × Per G L (run X ++ neg (sumV (run X)) ∷ []) p⁻ ×
        Per G L (D ++ U) pz × IsLen (sumV (run X)) l × (W p⁺ + W p⁻) ≡ (W pz + l)
    fin (p⁺ , p⁻ , pz , l , P⁺ , P⁻ , PZ , C , eq) =
      p⁺ , p⁻ , pz , l , P⁺ , P⁻ , subst (λ l → Per G L l pz) (sym (Cut.edges-eq X)) PZ , C , eq


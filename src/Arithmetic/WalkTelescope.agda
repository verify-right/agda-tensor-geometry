{-# OPTIONS --safe --without-K #-}
-- Cyclic telescoping of a closed polygon walk.
--
-- Let p, p+e₀, p+e₀+e₁, … be the vertex walk of Arithmetic.ProjectionChain
-- with closed edge sum 0.  Any two vertices q, q′ differ by the sum of the
-- edges between them, or, going the other way round, by minus that sum, which
-- equals the sum of the remaining edges.  Hence
--
--   Theorem `telescope`.  q = q′ + s for some subset sum s of the edges.
--
-- The proof is one induction on the walk.  Without closing the walk, either
-- q = q′ + s or q′ = q + s; the subset sums of a list are closed under
-- complement  s ↦ (Σ edges) − s,  and a closed walk has Σ edges = 0.
--
-- QPlane is ℚ × ℚ as a rational module, so that the convex calculus applies.
module Arithmetic.WalkTelescope where

open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.ConvexMinkowski
open import Arithmetic.ProjectionChain using (Vec; vertices; vecSum)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

QPlane : QModule
QPlane = record
  { P = Vec ; 𝟎 = 0ℚ , 0ℚ
  ; _⊕_ = λ { (a , b) (c , d) → a + c , b + d }
  ; _⊙_ = λ s → λ { (a , b) → s * a , s * b }
  ; ⊕-assoc = λ { (a , b) (c , d) (e , f) → cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f) }
  ; ⊕-comm = λ { (a , b) (c , d) → cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d) }
  ; ⊕-identityˡ = λ { (a , b) → cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b) }
  ; ⊙-zero = λ { (a , b) → cong₂ _,_ (Q.*-zeroˡ a) (Q.*-zeroˡ b) }
  ; ⊙-one = λ { (a , b) → cong₂ _,_ (Q.*-identityˡ a) (Q.*-identityˡ b) }
  ; ⊙-assoc = λ s t → λ { (a , b) → cong₂ _,_ (Q.*-assoc s t a) (Q.*-assoc s t b) }
  ; ⊙-distribʳ = λ s t → λ { (a , b) → cong₂ _,_ (Q.*-distribʳ-+ a s t) (Q.*-distribʳ-+ b s t) }
  ; ⊙-distribˡ = λ s → λ { (a , b) (c , d) → cong₂ _,_ (Q.*-distribˡ-+ s a c) (Q.*-distribˡ-+ s b d) }
  }

open QModule QPlane
open Mink QPlane
open import Arithmetic.ConvexCalculus using (module Calc)
open Calc QPlane using (swap; ⊕-identityʳ)

private
  zero-mem : ∀ es → 𝟎 ∈ subsetSums es
  zero-mem [] = here refl
  zero-mem (e ∷ es) = ∈-++⁺ˡ (zero-mem es)

  -- subset sums are closed under complement
  complement : ∀ es {s} → s ∈ subsetSums es → ∃ λ s′ → s′ ∈ subsetSums es × s ⊕ s′ ≡ vecSum es
  complement [] (here refl) = 𝟎 , here refl , refl
  complement (e ∷ es) {s} m with ∈-++⁻ (subsetSums es) m
  ... | inj₁ s∈ with complement es s∈
  ...   | s′ , s′∈ , eq = e ⊕ s′ , ∈-++⁺ʳ _ (∈-map⁺ (e ⊕_) s′∈)
          , trans (swap s e s′) (cong (e ⊕_) eq)
  complement (e ∷ es) {s} m | inj₂ s∈ with ∈-map⁻ (e ⊕_) s∈
  ... | s₀ , s₀∈ , refl with complement es s₀∈
  ...   | s′ , s′∈ , eq = s′ , ∈-++⁺ˡ s′∈ , trans (⊕-assoc e s₀ s′) (cong (e ⊕_) eq)

  -- every vertex is the start plus a subset sum
  reach : ∀ p es {q} → q ∈ vertices p es → ∃ λ s → s ∈ subsetSums es × q ≡ p ⊕ s
  reach p [] (here refl) = 𝟎 , here refl , sym (⊕-identityʳ p)
  reach p (e ∷ es) (here refl) = 𝟎 , ∈-++⁺ˡ (zero-mem es) , sym (⊕-identityʳ p)
  reach p (e ∷ es) (there m) with reach (p ⊕ e) es m
  ... | s , s∈ , eq = e ⊕ s , ∈-++⁺ʳ _ (∈-map⁺ (e ⊕_) s∈) , trans eq (⊕-assoc p e s)

  -- Without closing: q = q′ + s or q′ = q + s.
  walk-telescope : ∀ p es {q q′} → q ∈ vertices p es → q′ ∈ vertices p es →
    ∃ λ s → s ∈ subsetSums es × (q ≡ q′ ⊕ s ⊎ q′ ≡ q ⊕ s)
  walk-telescope p [] (here refl) (here refl) = 𝟎 , here refl , inj₁ (sym (⊕-identityʳ _))
  walk-telescope p (e ∷ es) (here refl) (here refl) = 𝟎 , ∈-++⁺ˡ (zero-mem es) , inj₁ (sym (⊕-identityʳ _))
  walk-telescope p (e ∷ es) (here refl) (there m′) with reach (p ⊕ e) es m′
  ... | s , s∈ , eq = e ⊕ s , ∈-++⁺ʳ _ (∈-map⁺ (e ⊕_) s∈) , inj₂ (trans eq (⊕-assoc p e s))
  walk-telescope p (e ∷ es) (there m) (here refl) with reach (p ⊕ e) es m
  ... | s , s∈ , eq = e ⊕ s , ∈-++⁺ʳ _ (∈-map⁺ (e ⊕_) s∈) , inj₁ (trans eq (⊕-assoc p e s))
  walk-telescope p (e ∷ es) (there m) (there m′) with walk-telescope (p ⊕ e) es m m′
  ... | s , s∈ , r = s , ∈-++⁺ˡ s∈ , r

-- Theorem. On a closed walk, every vertex is any other vertex plus a subset
-- sum of the edges.
telescope : ∀ p es → vecSum es ≡ 𝟎 → ∀ {q q′} → q ∈ vertices p es → q′ ∈ vertices p es →
  ∃ λ s → s ∈ subsetSums es × q ≡ q′ ⊕ s
telescope p es closed {q} {q′} m m′ with walk-telescope p es m m′
... | s , s∈ , inj₁ eq = s , s∈ , eq
... | s , s∈ , inj₂ eq with complement es s∈
...   | s′ , s′∈ , c = s′ , s′∈ , sym
        (trans (cong (_⊕ s′) eq)
          (trans (⊕-assoc q s s′) (trans (cong (q ⊕_) (trans c closed)) (⊕-identityʳ q))))

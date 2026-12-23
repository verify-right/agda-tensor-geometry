{-# OPTIONS --safe --without-K #-}
-- Minors of layer systems are layer systems (LAY-2(a), second half).
--
-- Facets of a link correspond to facets of the complex:
--   U is a facet of lk K T  ⇒  U ∪ T is a facet of K.
-- Hence two terms of a minor sharing a facet U give two terms of the
-- original layer system sharing the facet U ∪ T, which forces them to
-- coincide.  Convexity of minors is proved directly from the relation
-- `IsMinor`.
module Arithmetic.LayerMinorLayer where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _+_)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeWeighted using (Pred; _⊆ᶜ_; ⊆ᶜ-refl; ∧-true; true-∧)
open import Arithmetic.CubePartition using (_∪ᶜ_; disj; lkP; ⊆-∪ʳ)
open import Arithmetic.LayerSystem using (Seq; Convex; Maximal; LayerSystem)
open import Arithmetic.LayerMinor using (⊆-∪ᶜ)
open import Arithmetic.LayerHalving using (IsMinor; start; face; fits; has; eq)

------------------------------------------------------------------------
-- Subset algebra on the cube

⊆ᶜ-trans : ∀ {n} (U V W : Cube n) → U ⊆ᶜ V → V ⊆ᶜ W → U ⊆ᶜ W
⊆ᶜ-trans []           []           []           _ _ = tt
⊆ᶜ-trans (false ∷ U) (false ∷ V) (false ∷ W) a b = ⊆ᶜ-trans U V W a b
⊆ᶜ-trans (false ∷ U) (false ∷ V) (true ∷ W)  a b = ⊆ᶜ-trans U V W a b
⊆ᶜ-trans (false ∷ U) (true ∷ V)  (true ∷ W)  a b = ⊆ᶜ-trans U V W a b
⊆ᶜ-trans (true ∷ U)  (true ∷ V)  (true ∷ W)  a b = ⊆ᶜ-trans U V W a b
⊆ᶜ-trans (false ∷ U) (true ∷ V)  (false ∷ W) a ()
⊆ᶜ-trans (true ∷ U)  (false ∷ V) (_ ∷ W)     () b
⊆ᶜ-trans (true ∷ U)  (true ∷ V)  (false ∷ W) a ()

⊆-∪ˡ : ∀ {n} (U T : Cube n) → U ⊆ᶜ (U ∪ᶜ T)
⊆-∪ˡ []           []           = tt
⊆-∪ˡ (false ∷ U) (_ ∷ T)      = ⊆-∪ˡ U T
⊆-∪ˡ (true ∷ U)  (_ ∷ T)      = ⊆-∪ˡ U T

-- W ∖ T
minus : ∀ {n} → Cube n → Cube n → Cube n
minus = zipWith (λ w t → w ∧ not t)

disj-minus : ∀ {n} (W T : Cube n) → disj (minus W T) T ≡ true
disj-minus []           []           = refl
disj-minus (false ∷ W) (false ∷ T) = disj-minus W T
disj-minus (false ∷ W) (true ∷ T)  = disj-minus W T
disj-minus (true ∷ W)  (false ∷ T) = disj-minus W T
disj-minus (true ∷ W)  (true ∷ T)  = disj-minus W T

-- T ⊆ W gives (W ∖ T) ∪ T = W.
minus-∪ : ∀ {n} (W T : Cube n) → T ⊆ᶜ W → minus W T ∪ᶜ T ≡ W
minus-∪ []           []           _ = refl
minus-∪ (false ∷ W) (false ∷ T) h = cong (false ∷_) (minus-∪ W T h)
minus-∪ (true ∷ W)  (false ∷ T) h = cong (true ∷_) (minus-∪ W T h)
minus-∪ (true ∷ W)  (true ∷ T)  h = cong (true ∷_) (minus-∪ W T h)

-- U ⊆ W and U ∩ T = ∅ give U ⊆ W ∖ T.
sub-minus : ∀ {n} (U W T : Cube n) → U ⊆ᶜ W → disj U T ≡ true → U ⊆ᶜ minus W T
sub-minus []           []           []           _ _ = tt
sub-minus (false ∷ U) (false ∷ W) (false ∷ T) h d = sub-minus U W T h d
sub-minus (false ∷ U) (false ∷ W) (true ∷ T)  h d = sub-minus U W T h d
sub-minus (false ∷ U) (true ∷ W)  (false ∷ T) h d = sub-minus U W T h d
sub-minus (false ∷ U) (true ∷ W)  (true ∷ T)  h d = sub-minus U W T h d
sub-minus (true ∷ U)  (true ∷ W)  (false ∷ T) h d = sub-minus U W T h (proj₂ (∧-true d))
sub-minus (true ∷ U)  (true ∷ W)  (true ∷ T)  h ()

------------------------------------------------------------------------
-- Facets of links

lk-maximal : ∀ {n} (K : Pred n) (T U : Cube n) → Maximal (lkP K T) U → Maximal K (U ∪ᶜ T)
lk-maximal K T U (mU , max) = proj₂ (∧-true mU) , go
  where
  go : ∀ W → (U ∪ᶜ T) ⊆ᶜ W → K W ≡ true → W ⊆ᶜ (U ∪ᶜ T)
  go W UT⊆W kW = subst-⊆ˡ (minus-∪ W T T⊆W) (⊆-∪ᶜ T V⊆U)
    where
    T⊆W : T ⊆ᶜ W
    T⊆W = ⊆ᶜ-trans T (U ∪ᶜ T) W (⊆-∪ʳ T U) UT⊆W
    d : disj U T ≡ true
    d = proj₁ (∧-true mU)
    V : Cube _
    V = minus W T
    U⊆V : U ⊆ᶜ V
    U⊆V = sub-minus U W T (⊆ᶜ-trans U (U ∪ᶜ T) W (⊆-∪ˡ U T) UT⊆W) d
    kV : lkP K T V ≡ true
    kV = true-∧ (disj-minus W T) (subst-K (sym (minus-∪ W T T⊆W)) kW)
      where subst-K : ∀ {X Y : Cube _} → X ≡ Y → K X ≡ true → K Y ≡ true
            subst-K refl h = h
    V⊆U : V ⊆ᶜ U
    V⊆U = max V U⊆V kV
    -- (V ∪ T) ⊆ (U ∪ T), and V ∪ T = W
    subst-⊆ˡ : ∀ {A B C : Cube _} → A ≡ B → A ⊆ᶜ C → B ⊆ᶜ C
    subst-⊆ˡ refl h = h

------------------------------------------------------------------------
-- Minors

max-cong : ∀ {n} {K K′ : Pred n} {U} → (∀ V → K V ≡ K′ V) → Maximal K U → Maximal K′ U
max-cong e (m , f) = trans (sym (e _)) m , λ V UV k → f V UV (trans (e V) k)

minor-convex : ∀ {n ℓ len} {M N : Seq n} → IsMinor ℓ M len N → Convex ℓ M → Convex len N
minor-convex {ℓ = ℓ} {len} {M} {N} A cv i i<l j j<l k k<l i<j j<k U hi hk =
  trans (eq A j j<l U) (true-∧ (proj₁ (∧-true (trans (sym (eq A i i<l U)) hi)))
    (cv (start A + i) (bd i<l) (start A + j) (bd j<l) (start A + k) (bd k<l)
        (ℕP.+-monoʳ-< (start A) i<j) (ℕP.+-monoʳ-< (start A) j<k) (U ∪ᶜ face A)
        (proj₂ (∧-true (trans (sym (eq A i i<l U)) hi))) (proj₂ (∧-true (trans (sym (eq A k k<l U)) hk)))))
  where bd : ∀ {x} → x < len → start A + x < ℓ
        bd x<l = ℕP.<-≤-trans (ℕP.+-monoʳ-< (start A) x<l) (fits A)

minor-layer : ∀ {n ℓ len} {M N : Seq n} → IsMinor ℓ M len N → LayerSystem ℓ M → LayerSystem len N
minor-layer {ℓ = ℓ} {len} {M} {N} A (cv , fac) = minor-convex A cv , λ i i<l j j<l U mi mj →
  ℕP.+-cancelˡ-≡ (start A) i j
    (fac (start A + i) (bd i<l) (start A + j) (bd j<l) (U ∪ᶜ face A)
         (lk-maximal (M (start A + i)) (face A) U (max-cong (eq A i i<l) mi))
         (lk-maximal (M (start A + j)) (face A) U (max-cong (eq A j j<l) mj)))
  where bd : ∀ {x} → x < len → start A + x < ℓ
        bd x<l = ℕP.<-≤-trans (ℕP.+-monoʳ-< (start A) x<l) (fits A)

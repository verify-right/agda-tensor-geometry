{-# OPTIONS --safe --without-K #-}
-- One step of the block structure of (X ⊕ X′)ⁿ: the tensor product distributes over the direct sum,
--     (X ⊕ X′) ⊗ P  ≅  (X ⊗ P) ⊕ (X′ ⊗ P),
-- by selector restrictions in both directions (hence of height 0).
--
-- On one leg of sizes d, e, p the index map is cast-free:
--     τ : Fin ((d+e)·p) → Fin (d·p + e·p),   combine (i ↑ˡ e) b ↦ combine i b ↑ˡ (e·p),  combine (d ↑ʳ j) b ↦ (d·p) ↑ʳ combine j b.
-- `Dist ds es ps` carries the leg sizes d, e, p and computes all shapes and Zips involved.
module Arithmetic.DyadicRestrictionPowerDirect where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionCopiesKron using (gL; gR; gLleg; gRleg; gLleg-↑ˡ; gLleg-↑ʳ; gRleg-↑ˡ; gRleg-↑ʳ; left-sel; right-sel; rc; rc-fst; rc-snd)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (fin-cases)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; module Ops)
open Ops CS using (direct; kron)

------------------------------------------------------------------------
-- Leg sizes and the shapes computed from them

data Dist : Shape → Shape → Shape → Set where
  end : Dist [] [] []
  leg : ∀ {d e p ds es ps} → Dist ds es ps → Dist (d ∷ ds) (e ∷ es) (p ∷ ps)

shF shG shH shK shK′ : ∀ {ds es ps} → Dist ds es ps → Shape
shF  end = []
shF  (leg {d} {e} D) = (d +ₙ e) ∷ shF D
shG  end = []
shG  (leg {d} {p = p} D) = (d ×ₙ p) ∷ shG D
shH  end = []
shH  (leg {e = e} {p} D) = (e ×ₙ p) ∷ shH D
shK  end = []
shK  (leg {d} {e} {p} D) = ((d +ₙ e) ×ₙ p) ∷ shK D
shK′ end = []
shK′ (leg {d} {e} {p} D) = ((d ×ₙ p) +ₙ (e ×ₙ p)) ∷ shK′ D

zF : ∀ {ds es ps} (D : Dist ds es ps) → Zip _+ₙ_ ds es (shF D)
zF end = end
zF (leg D) = leg (zF D)

zG : ∀ {ds es ps} (D : Dist ds es ps) → Zip _×ₙ_ ds ps (shG D)
zG end = end
zG (leg D) = leg (zG D)

zH : ∀ {ds es ps} (D : Dist ds es ps) → Zip _×ₙ_ es ps (shH D)
zH end = end
zH (leg D) = leg (zH D)

zK : ∀ {ds es ps} (D : Dist ds es ps) → Zip _×ₙ_ (shF D) ps (shK D)
zK end = end
zK (leg D) = leg (zK D)

zS : ∀ {ds es ps} (D : Dist ds es ps) → Zip _+ₙ_ (shG D) (shH D) (shK′ D)
zS end = end
zS (leg D) = leg (zS D)

------------------------------------------------------------------------
-- One leg

τ′ : ∀ d e p → Fin (d +ₙ e) → Fin p → Fin ((d ×ₙ p) +ₙ (e ×ₙ p))
τ′ d e p a b = [ (λ i → combine i b ↑ˡ (e ×ₙ p)) , (λ j → (d ×ₙ p) ↑ʳ combine j b) ]′ (splitAt d a)

τleg : ∀ d e p → Fin ((d +ₙ e) ×ₙ p) → Fin ((d ×ₙ p) +ₙ (e ×ₙ p))
τleg d e p x = τ′ d e p (proj₁ (remQuot {d +ₙ e} p x)) (proj₂ (remQuot {d +ₙ e} p x))

υleg : ∀ d e p → Fin ((d ×ₙ p) +ₙ (e ×ₙ p)) → Fin ((d +ₙ e) ×ₙ p)
υleg d e p y = [ (λ u → combine (proj₁ (remQuot {d} p u) ↑ˡ e) (proj₂ (remQuot {d} p u)))
               , (λ v → combine (d ↑ʳ proj₁ (remQuot {e} p v)) (proj₂ (remQuot {e} p v))) ]′ (splitAt (d ×ₙ p) y)

τ′-↑ˡ : ∀ d e p (i : Fin d) (b : Fin p) → τ′ d e p (i ↑ˡ e) b ≡ combine i b ↑ˡ (e ×ₙ p)
τ′-↑ˡ d e p i b rewrite FP.splitAt-↑ˡ d i e = refl

τ′-↑ʳ : ∀ d e p (j : Fin e) (b : Fin p) → τ′ d e p (d ↑ʳ j) b ≡ (d ×ₙ p) ↑ʳ combine j b
τ′-↑ʳ d e p j b rewrite FP.splitAt-↑ʳ d e j = refl

τleg-combine : ∀ d e p (a : Fin (d +ₙ e)) (b : Fin p) → τleg d e p (combine a b) ≡ τ′ d e p a b
τleg-combine d e p a b = cong (λ r → τ′ d e p (proj₁ r) (proj₂ r)) (FP.remQuot-combine {k = p} a b)

gL-τ′ : ∀ d e p (a : Fin (d +ₙ e)) (b : Fin p) →
  gLleg (d ×ₙ p) (e ×ₙ p) (τ′ d e p a b) ≡ M.map (λ i → combine i b) (gLleg d e a)
gL-τ′ d e p a b = fin-cases d e (λ a → gLleg (d ×ₙ p) (e ×ₙ p) (τ′ d e p a b) ≡ M.map (λ i → combine i b) (gLleg d e a))
  (λ i → trans (cong (gLleg (d ×ₙ p) (e ×ₙ p)) (τ′-↑ˡ d e p i b))
         (trans (gLleg-↑ˡ (d ×ₙ p) (e ×ₙ p) (combine i b)) (cong (M.map (λ i → combine i b)) (sym (gLleg-↑ˡ d e i)))))
  (λ j → trans (cong (gLleg (d ×ₙ p) (e ×ₙ p)) (τ′-↑ʳ d e p j b))
         (trans (gLleg-↑ʳ (d ×ₙ p) (e ×ₙ p) (combine j b)) (cong (M.map (λ i → combine i b)) (sym (gLleg-↑ʳ d e j))))) a

gR-τ′ : ∀ d e p (a : Fin (d +ₙ e)) (b : Fin p) →
  gRleg (d ×ₙ p) (e ×ₙ p) (τ′ d e p a b) ≡ M.map (λ j → combine j b) (gRleg d e a)
gR-τ′ d e p a b = fin-cases d e (λ a → gRleg (d ×ₙ p) (e ×ₙ p) (τ′ d e p a b) ≡ M.map (λ j → combine j b) (gRleg d e a))
  (λ i → trans (cong (gRleg (d ×ₙ p) (e ×ₙ p)) (τ′-↑ˡ d e p i b))
         (trans (gRleg-↑ˡ (d ×ₙ p) (e ×ₙ p) (combine i b)) (cong (M.map (λ j → combine j b)) (sym (gRleg-↑ˡ d e i)))))
  (λ j → trans (cong (gRleg (d ×ₙ p) (e ×ₙ p)) (τ′-↑ʳ d e p j b))
         (trans (gRleg-↑ʳ (d ×ₙ p) (e ×ₙ p) (combine j b)) (cong (M.map (λ j → combine j b)) (sym (gRleg-↑ʳ d e j))))) a

------------------------------------------------------------------------
-- All legs

τ : ∀ {ds es ps} (D : Dist ds es ps) → Index (shK D) → Index (shK′ D)
τ end       tt       = tt
τ (leg {d} {e} {p} D) (x , xs) = τleg d e p x , τ D xs

consM-map : ∀ {d d′ ds ds′} (f : Fin d → Fin d′) (g : Index ds → Index ds′) (m : Maybe (Fin d)) (n : Maybe (Index ds)) →
  consM (M.map f m) (M.map g n) ≡ M.map (λ q → f (proj₁ q) , g (proj₂ q)) (consM m n)
consM-map f g (just i) (just is) = refl
consM-map f g (just i) nothing   = refl
consM-map f g nothing  (just is) = refl
consM-map f g nothing  nothing   = refl

gapp-gL-τ : ∀ {ds es ps} (D : Dist ds es ps) (a : Index (shF D)) (b : Index ps) →
  gapp (gL (zS D)) (τ D (rc (zK D) a b)) ≡ M.map (λ s → rc (zG D) s b) (gapp (gL (zF D)) a)
gapp-gL-τ end tt tt = refl
gapp-gL-τ (leg {d} {e} {p} D) (a₀ , as) (b₀ , bs) =
  trans (cong₂ consM (trans (cong (gLleg (d ×ₙ p) (e ×ₙ p)) (τleg-combine d e p a₀ b₀)) (gL-τ′ d e p a₀ b₀))
                     (gapp-gL-τ D as bs))
        (consM-map (λ i → combine i b₀) (λ s → rc (zG D) s bs) (gLleg d e a₀) (gapp (gL (zF D)) as))

gapp-gR-τ : ∀ {ds es ps} (D : Dist ds es ps) (a : Index (shF D)) (b : Index ps) →
  gapp (gR (zS D)) (τ D (rc (zK D) a b)) ≡ M.map (λ s → rc (zH D) s b) (gapp (gR (zF D)) a)
gapp-gR-τ end tt tt = refl
gapp-gR-τ (leg {d} {e} {p} D) (a₀ , as) (b₀ , bs) =
  trans (cong₂ consM (trans (cong (gRleg (d ×ₙ p) (e ×ₙ p)) (τleg-combine d e p a₀ b₀)) (gR-τ′ d e p a₀ b₀))
                     (gapp-gR-τ D as bs))
        (consM-map (λ j → combine j b₀) (λ s → rc (zH D) s bs) (gRleg d e a₀) (gapp (gR (zF D)) as))

------------------------------------------------------------------------
-- Entries

direct-entry : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (x : Index fs) →
  direct z X X′ x ≡ maybe′ X 0ℚ (gapp (gL z) x) ℚ.+ maybe′ X′ 0ℚ (gapp (gR z) x)
direct-entry z X X′ x =
  cong₂ ℚ._+_ (trans (act-cong (left-sel z) (λ _ → refl) x) (act-sel (gL z) X x))
              (trans (act-cong (right-sel z) (λ _ → refl) x) (act-sel (gR z) X′ x))

maybe-map-mul : ∀ {A B : Set} (F : B → ℚ) (g : A → B) (h : A → ℚ) (w : ℚ) → (∀ s → F (g s) ≡ h s ℚ.* w) →
  (m : Maybe A) → maybe′ F 0ℚ (M.map g m) ≡ maybe′ h 0ℚ m ℚ.* w
maybe-map-mul F g h w e (just s) = e s
maybe-map-mul F g h w e nothing  = sym (QP.*-zeroˡ w)

-- The kron entry of a combined index.
kron-rc : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (X : Tensor ds) (P : Tensor es) (s : Index ds) (b : Index es) →
  kron z X P (rc z s b) ≡ X s ℚ.* P b
kron-rc z X P s b = cong₂ (λ u v → X u ℚ.* P v) (rc-fst z s b) (rc-snd z s b)

-- The combined index recovers its factors.
rc-unpair : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (x : Index fs) →
  rc z (proj₁ (unpair z x)) (proj₂ (unpair z x)) ≡ x
rc-unpair end tt = refl
rc-unpair (leg {d} {e} z) (i , is) =
  cong₂ _,_ (FP.combine-remQuot {d} e i) (rc-unpair z is)

-- (X ⊕ X′) ⊗ P at x equals ((X ⊗ P) ⊕ (X′ ⊗ P)) at τ x.
distrib-law : ∀ {ds es ps} (D : Dist ds es ps) (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) (a : Index (shF D)) (b : Index ps) →
  direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τ D (rc (zK D) a b))
  ≡ direct (zF D) X X′ a ℚ.* P b
distrib-law D X X′ P a b =
  trans (direct-entry (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τ D (rc (zK D) a b)))
  (trans (cong₂ ℚ._+_
           (trans (cong (maybe′ (kron (zG D) X P) 0ℚ) (gapp-gL-τ D a b))
                  (maybe-map-mul (kron (zG D) X P) (λ s → rc (zG D) s b) X (P b) (λ s → kron-rc (zG D) X P s b) (gapp (gL (zF D)) a)))
           (trans (cong (maybe′ (kron (zH D) X′ P) 0ℚ) (gapp-gR-τ D a b))
                  (maybe-map-mul (kron (zH D) X′ P) (λ s → rc (zH D) s b) X′ (P b) (λ s → kron-rc (zH D) X′ P s b) (gapp (gR (zF D)) a))))
         (sym (trans (cong (ℚ._* P b) (direct-entry (zF D) X X′ a)) (QP.*-distribʳ-+ (P b) (maybe′ X 0ℚ (gapp (gL (zF D)) a)) (maybe′ X′ 0ℚ (gapp (gR (zF D)) a))))))

------------------------------------------------------------------------
-- The inverse index map

υ : ∀ {ds es ps} (D : Dist ds es ps) → Index (shK′ D) → Index (shK D)
υ end       tt       = tt
υ (leg {d} {e} {p} D) (y , ys) = υleg d e p y , υ D ys

υleg-↑ˡ : ∀ d e p (u : Fin (d ×ₙ p)) →
  υleg d e p (u ↑ˡ (e ×ₙ p)) ≡ combine (proj₁ (remQuot {d} p u) ↑ˡ e) (proj₂ (remQuot {d} p u))
υleg-↑ˡ d e p u rewrite FP.splitAt-↑ˡ (d ×ₙ p) u (e ×ₙ p) = refl

υleg-↑ʳ : ∀ d e p (v : Fin (e ×ₙ p)) →
  υleg d e p ((d ×ₙ p) ↑ʳ v) ≡ combine (d ↑ʳ proj₁ (remQuot {e} p v)) (proj₂ (remQuot {e} p v))
υleg-↑ʳ d e p v rewrite FP.splitAt-↑ʳ (d ×ₙ p) (e ×ₙ p) v = refl

τυ-leg : ∀ d e p (y : Fin ((d ×ₙ p) +ₙ (e ×ₙ p))) → τleg d e p (υleg d e p y) ≡ y
τυ-leg d e p y = fin-cases (d ×ₙ p) (e ×ₙ p) (λ y → τleg d e p (υleg d e p y) ≡ y)
  (λ u → trans (cong (τleg d e p) (υleg-↑ˡ d e p u))
         (trans (τleg-combine d e p (proj₁ (remQuot {d} p u) ↑ˡ e) (proj₂ (remQuot {d} p u)))
         (trans (τ′-↑ˡ d e p (proj₁ (remQuot {d} p u)) (proj₂ (remQuot {d} p u)))
                (cong (_↑ˡ (e ×ₙ p)) (FP.combine-remQuot {d} p u)))))
  (λ v → trans (cong (τleg d e p) (υleg-↑ʳ d e p v))
         (trans (τleg-combine d e p (d ↑ʳ proj₁ (remQuot {e} p v)) (proj₂ (remQuot {e} p v)))
         (trans (τ′-↑ʳ d e p (proj₁ (remQuot {e} p v)) (proj₂ (remQuot {e} p v)))
                (cong ((d ×ₙ p) ↑ʳ_) (FP.combine-remQuot {e} p v))))) y

τυ : ∀ {ds es ps} (D : Dist ds es ps) (y : Index (shK′ D)) → τ D (υ D y) ≡ y
τυ end       tt       = refl
τυ (leg {d} {e} {p} D) (y , ys) = cong₂ _,_ (τυ-leg d e p y) (τυ D ys)

------------------------------------------------------------------------
-- Selector restrictions in both directions

pfτ : ∀ {ds es ps} (D : Dist ds es ps) → Pf (shK D) (shK′ D)
pfτ end = []
pfτ (leg {d} {e} {p} D) = (λ x → just (τleg d e p x)) ∷ pfτ D

gapp-pfτ : ∀ {ds es ps} (D : Dist ds es ps) (x : Index (shK D)) → gapp (pfτ D) x ≡ just (τ D x)
gapp-pfτ end       tt       = refl
gapp-pfτ (leg D) (x , xs) = cong (consM (just _)) (gapp-pfτ D xs)

pfυ : ∀ {ds es ps} (D : Dist ds es ps) → Pf (shK′ D) (shK D)
pfυ end = []
pfυ (leg {d} {e} {p} D) = (λ y → just (υleg d e p y)) ∷ pfυ D

gapp-pfυ : ∀ {ds es ps} (D : Dist ds es ps) (y : Index (shK′ D)) → gapp (pfυ D) y ≡ just (υ D y)
gapp-pfυ end       tt       = refl
gapp-pfυ (leg D) (y , ys) = cong (consM (just _)) (gapp-pfυ D ys)

private
  -- the law at an arbitrary index of the kron side
  law-at : ∀ {ds es ps} (D : Dist ds es ps) (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) (x : Index (shK D)) →
    direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τ D x) ≡ kron (zK D) (direct (zF D) X X′) P x
  law-at D X X′ P x =
    trans (cong (λ q → direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τ D q)) (sym (rc-unpair (zK D) x)))
          (distrib-law D X X′ P (proj₁ (unpair (zK D) x)) (proj₂ (unpair (zK D) x)))

-- (X ⊗ P) ⊕ (X′ ⊗ P)  ⪰  (X ⊕ X′) ⊗ P
direct-kron-sel : ∀ {ds es ps} (D : Dist ds es ps) (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) →
  SelRestricts (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)) (kron (zK D) (direct (zF D) X X′) P)
direct-kron-sel D X X′ P =
  restricts (selMaps (pfτ D)) wit , SelMaps-selMaps (pfτ D)
  where
  wit : act (selMaps (pfτ D)) (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)) ≈ᵗ kron (zK D) (direct (zF D) X X′) P
  wit x = trans (act-sel (pfτ D) _ x) (trans (cong (maybe′ _ 0ℚ) (gapp-pfτ D x)) (law-at D X X′ P x))

-- (X ⊕ X′) ⊗ P  ⪰  (X ⊗ P) ⊕ (X′ ⊗ P)
kron-direct-sel : ∀ {ds es ps} (D : Dist ds es ps) (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) →
  SelRestricts (kron (zK D) (direct (zF D) X X′) P) (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P))
kron-direct-sel D X X′ P =
  restricts (selMaps (pfυ D)) wit , SelMaps-selMaps (pfυ D)
  where
  wit : act (selMaps (pfυ D)) (kron (zK D) (direct (zF D) X X′) P) ≈ᵗ direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)
  wit y = trans (act-sel (pfυ D) _ y) (trans (cong (maybe′ _ 0ℚ) (gapp-pfυ D y))
          (trans (sym (law-at D X X′ P (υ D y))) (cong (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)) (τυ D y))))

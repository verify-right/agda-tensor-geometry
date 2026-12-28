{-# OPTIONS --safe --without-K #-}
-- Compatibility of selector restrictions with the Kronecker product:
--     SelRestricts P Q  →  SelRestricts (kron z X P) (kron z′ X Q)        (`SelRestricts-kron-right`)
-- A selector restriction is a family of partial index maps (`selPf`); on the product it acts by
--     (a , b)  ↦  map (combine a) (g b)     (`pfKron`)
-- and the entry of `kron z X P` at the image is `X a · P b′`.
module Arithmetic.DyadicRestrictionPowerDirect2 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base as M using (Maybe; nothing; just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (Fin; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionPowerDirect using
  (Dist; end; leg; shG; shH; shK; shK′; zG; zH; zS; τυ-leg; υleg; τleg; τleg-combine; gL-τ′; gR-τ′; consM-map; maybe-map-mul; direct-entry; pfτ; pfυ; gapp-pfτ; gapp-pfυ)
open import Arithmetic.DyadicRestrictionCopiesKron using (gL; gR; gLleg; gRleg)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; power-step; unpair; pairIx; pairIx-unpair; module Ops)
open Ops CS using (kron; direct; power; kron-pairIx)
import Matrix.Base (CommutativeSemiring.semiring CS) as MB

------------------------------------------------------------------------
-- A selector family is a family of partial index maps

selPf : ∀ {es ds} {As : Maps es ds} → SelMaps As → Pf es ds
selPf []       = []
selPf (s ∷ ss) = (λ j → proj₁ (s j)) ∷ selPf ss

selPf≋ : ∀ {es ds} {As : Maps es ds} (s : SelMaps As) → As ≋ᵐ selMaps (selPf s)
selPf≋ []       = []
selPf≋ (s ∷ ss) = (λ j l → proj₂ (s j) l) ∷ selPf≋ ss

-- Entries of the restricted tensor.
sel-entry : ∀ {ds es} {P : Tensor ds} {Q : Tensor es} (r : SelRestricts P Q) (y : Index es) →
  Q y ≡ maybe′ P 0ℚ (gapp (selPf (proj₂ r)) y)
sel-entry (restricts As p , s) y =
  trans (sym (p y)) (trans (act-cong (selPf≋ s) (λ _ → refl) y) (act-sel (selPf s) _ y))

------------------------------------------------------------------------
-- The Kronecker product with a fixed factor

-- One leg: (a , b) ↦ map (combine a) (g b).
gk : ∀ d e e′ → (Fin e′ → Maybe (Fin e)) → Fin (d ×ₙ e′) → Maybe (Fin (d ×ₙ e))
gk d e e′ g x = M.map (combine (proj₁ (remQuot {d} e′ x))) (g (proj₂ (remQuot {d} e′ x)))

pfKron : ∀ {ds es es′ fs fs′} → Zip _×ₙ_ ds es fs → Zip _×ₙ_ ds es′ fs′ → Pf es′ es → Pf fs′ fs
pfKron end end [] = []
pfKron (leg {d} {e} z) (leg {e = e′} z′) (g ∷ gs) = gk d e e′ g ∷ pfKron z z′ gs

gapp-pfKron : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds es′ fs′) (gs : Pf es′ es)
  (s : Index ds) (t : Index es′) → gapp (pfKron z z′ gs) (pairIx z′ s t) ≡ M.map (pairIx z s) (gapp gs t)
gapp-pfKron end end [] tt tt = refl
gapp-pfKron (leg {d} {e} z) (leg {e = e′} z′) (g ∷ gs) (a , ss) (b , ts) =
  trans (cong₂ consM
          (cong (λ r → M.map (combine (proj₁ r)) (g (proj₂ r))) (FP.remQuot-combine {d} {e′} a b))
          (gapp-pfKron z z′ gs ss ts))
        (consM-map (combine a) (pairIx z ss) (g b) (gapp gs ts))

maybe-map-mul-left : ∀ {A B : Set} (F : B → ℚ) (g : A → B) (h : A → ℚ) (w : ℚ) → (∀ u → F (g u) ≡ w ℚ.* h u) →
  (m : Maybe A) → maybe′ F 0ℚ (M.map g m) ≡ w ℚ.* maybe′ h 0ℚ m
maybe-map-mul-left F g h w e (just u) = e u
maybe-map-mul-left F g h w e nothing  = sym (QP.*-zeroʳ w)

SelRestricts-kron-right : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ ds es′ fs′)
  (X : Tensor ds) {P : Tensor es} {Q : Tensor es′} → SelRestricts P Q → SelRestricts (kron z X P) (kron z′ X Q)
SelRestricts-kron-right z z′ X {P} {Q} r =
  restricts (selMaps (pfKron z z′ gs)) wit , SelMaps-selMaps (pfKron z z′ gs)
  where
  gs = selPf (proj₂ r)
  at : ∀ (s : Index _) (t : Index _) →
    kron z′ X Q (pairIx z′ s t) ≡ maybe′ (kron z X P) 0ℚ (gapp (pfKron z z′ gs) (pairIx z′ s t))
  at s t = trans (kron-pairIx z′ X Q s t)
           (trans (cong (X s ℚ.*_) (sel-entry r t))
           (trans (sym (maybe-map-mul-left (kron z X P) (pairIx z s) P (X s) (λ u → kron-pairIx z X P s u) (gapp gs t)))
                  (cong (maybe′ (kron z X P) 0ℚ) (sym (gapp-pfKron z z′ gs s t)))))
  wit : act (selMaps (pfKron z z′ gs)) (kron z X P) ≈ᵗ kron z′ X Q
  wit y = trans (act-sel (pfKron z z′ gs) _ y)
          (trans (cong (λ q → maybe′ (kron z X P) 0ℚ (gapp (pfKron z z′ gs) q)) (sym (pairIx-unpair z′ y)))
          (trans (sym (at (proj₁ (unpair z′ y)) (proj₂ (unpair z′ y))))
                 (cong (kron z′ X Q) (pairIx-unpair z′ y))))

-- The same with the fixed factor on the right.
gkl : ∀ d e e′ → (Fin e′ → Maybe (Fin e)) → Fin (e′ ×ₙ d) → Maybe (Fin (e ×ₙ d))
gkl d e e′ g x = M.map (λ a → combine a (proj₂ (remQuot {e′} d x))) (g (proj₁ (remQuot {e′} d x)))

pfKronˡ : ∀ {ds es es′ fs fs′} → Zip _×ₙ_ es ds fs → Zip _×ₙ_ es′ ds fs′ → Pf es′ es → Pf fs′ fs
pfKronˡ end end [] = []
pfKronˡ (leg {e} {d} z) (leg {e′} z′) (g ∷ gs) = gkl d e e′ g ∷ pfKronˡ z z′ gs

gapp-pfKronˡ : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ es ds fs) (z′ : Zip _×ₙ_ es′ ds fs′) (gs : Pf es′ es)
  (t : Index es′) (s : Index ds) → gapp (pfKronˡ z z′ gs) (pairIx z′ t s) ≡ M.map (λ u → pairIx z u s) (gapp gs t)
gapp-pfKronˡ end end [] tt tt = refl
gapp-pfKronˡ (leg {e} {d} z) (leg {e′} {d} z′) (g ∷ gs) (a , ts) (b , ss) =
  trans (cong₂ consM
          (cong (λ r → M.map (λ a′ → combine a′ (proj₂ r)) (g (proj₁ r))) (FP.remQuot-combine {e′} {d} a b))
          (gapp-pfKronˡ z z′ gs ts ss))
        (consM-map (λ a′ → combine a′ b) (λ u → pairIx z u ss) (g a) (gapp gs ts))

SelRestricts-kron-left : ∀ {ds es es′ fs fs′} (z : Zip _×ₙ_ es ds fs) (z′ : Zip _×ₙ_ es′ ds fs′)
  (X : Tensor ds) {P : Tensor es} {Q : Tensor es′} → SelRestricts P Q → SelRestricts (kron z P X) (kron z′ Q X)
SelRestricts-kron-left z z′ X {P} {Q} r =
  restricts (selMaps (pfKronˡ z z′ gs)) wit , SelMaps-selMaps (pfKronˡ z z′ gs)
  where
  gs = selPf (proj₂ r)
  at : ∀ (t : Index _) (s : Index _) →
    kron z′ Q X (pairIx z′ t s) ≡ maybe′ (kron z P X) 0ℚ (gapp (pfKronˡ z z′ gs) (pairIx z′ t s))
  at t s = trans (kron-pairIx z′ Q X t s)
           (trans (cong (ℚ._* X s) (sel-entry r t))
           (trans (sym (maybe-map-mul (kron z P X) (λ u → pairIx z u s) P (X s) (λ u → kron-pairIx z P X u s) (gapp gs t)))
                  (cong (maybe′ (kron z P X) 0ℚ) (sym (gapp-pfKronˡ z z′ gs t s)))))
  wit : act (selMaps (pfKronˡ z z′ gs)) (kron z P X) ≈ᵗ kron z′ Q X
  wit y = trans (act-sel (pfKronˡ z z′ gs) _ y)
          (trans (cong (λ q → maybe′ (kron z P X) 0ℚ (gapp (pfKronˡ z z′ gs) q)) (sym (pairIx-unpair z′ y)))
          (trans (sym (at (proj₁ (unpair z′ y)) (proj₂ (unpair z′ y))))
                 (cong (kron z′ Q X) (pairIx-unpair z′ y))))

------------------------------------------------------------------------
-- (X ⊕ X′) ⊗ P ≅ (X ⊗ P) ⊕ (X′ ⊗ P) for arbitrary zips `z` (sum) and `zk` (product).
-- The zips of `Arithmetic.DyadicRestrictionPowerDirect` are computed from the leg sizes. Here `z` and `zk`
-- are arguments (and the product shape `ks` is a free index, so that matching on `zk` needs no K),
-- which lets `power-step` serve as `zk`.

-- The product zip with the shape `shK D`.
zkOf : ∀ {ds es fs ps} → Zip _+ₙ_ ds es fs → (D : Dist ds es ps) → Zip _×ₙ_ fs ps (shK D)
zkOf end     end     = end
zkOf (leg z) (leg D) = leg (zkOf z D)

τz : ∀ {ds es ps fs ks} (D : Dist ds es ps) → Zip _+ₙ_ ds es fs → Zip _×ₙ_ fs ps ks → Index ks → Index (shK′ D)
τz end     end     end      tt       = tt
τz (leg {d} {e} {p} D) (leg z) (leg zk) (x , xs) = τleg d e p x , τz D z zk xs

υz : ∀ {ds es ps fs ks} (D : Dist ds es ps) → Zip _+ₙ_ ds es fs → Zip _×ₙ_ fs ps ks → Index (shK′ D) → Index ks
υz end     end     end      tt       = tt
υz (leg {d} {e} {p} D) (leg z) (leg zk) (y , ys) = υleg d e p y , υz D z zk ys

gapp-gL-τz : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks)
  (a : Index fs) (b : Index ps) →
  gapp (gL (zS D)) (τz D z zk (pairIx zk a b)) ≡ M.map (λ s → pairIx (zG D) s b) (gapp (gL z) a)
gapp-gL-τz end end end tt tt = refl
gapp-gL-τz (leg {d} {e} {p} D) (leg z) (leg zk) (a₀ , as) (b₀ , bs) =
  trans (cong₂ consM (trans (cong (gLleg (d ×ₙ p) (e ×ₙ p)) (τleg-combine d e p a₀ b₀)) (gL-τ′ d e p a₀ b₀))
                     (gapp-gL-τz D z zk as bs))
        (consM-map (λ i → combine i b₀) (λ s → pairIx (zG D) s bs) (gLleg d e a₀) (gapp (gL z) as))

gapp-gR-τz : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks)
  (a : Index fs) (b : Index ps) →
  gapp (gR (zS D)) (τz D z zk (pairIx zk a b)) ≡ M.map (λ s → pairIx (zH D) s b) (gapp (gR z) a)
gapp-gR-τz end end end tt tt = refl
gapp-gR-τz (leg {d} {e} {p} D) (leg z) (leg zk) (a₀ , as) (b₀ , bs) =
  trans (cong₂ consM (trans (cong (gRleg (d ×ₙ p) (e ×ₙ p)) (τleg-combine d e p a₀ b₀)) (gR-τ′ d e p a₀ b₀))
                     (gapp-gR-τz D z zk as bs))
        (consM-map (λ j → combine j b₀) (λ s → pairIx (zH D) s bs) (gRleg d e a₀) (gapp (gR z) as))

distrib-law-z : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks)
  (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) (a : Index fs) (b : Index ps) →
  direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τz D z zk (pairIx zk a b)) ≡ direct z X X′ a ℚ.* P b
distrib-law-z D z zk X X′ P a b =
  trans (direct-entry (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τz D z zk (pairIx zk a b)))
  (trans (cong₂ ℚ._+_
           (trans (cong (maybe′ (kron (zG D) X P) 0ℚ) (gapp-gL-τz D z zk a b))
                  (maybe-map-mul (kron (zG D) X P) (λ s → pairIx (zG D) s b) X (P b) (λ s → kron-pairIx (zG D) X P s b) (gapp (gL z) a)))
           (trans (cong (maybe′ (kron (zH D) X′ P) 0ℚ) (gapp-gR-τz D z zk a b))
                  (maybe-map-mul (kron (zH D) X′ P) (λ s → pairIx (zH D) s b) X′ (P b) (λ s → kron-pairIx (zH D) X′ P s b) (gapp (gR z) a))))
         (sym (trans (cong (ℚ._* P b) (direct-entry z X X′ a)) (QP.*-distribʳ-+ (P b) (maybe′ X 0ℚ (gapp (gL z) a)) (maybe′ X′ 0ℚ (gapp (gR z) a))))))

law-at-z : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks)
  (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) (x : Index ks) →
  direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τz D z zk x) ≡ kron zk (direct z X X′) P x
law-at-z D z zk X X′ P x =
  trans (cong (λ q → direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P) (τz D z zk q)) (sym (pairIx-unpair zk x)))
        (distrib-law-z D z zk X X′ P (proj₁ (unpair zk x)) (proj₂ (unpair zk x)))

τυz : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks) (y : Index (shK′ D)) →
  τz D z zk (υz D z zk y) ≡ y
τυz end end end tt = refl
τυz (leg {d} {e} {p} D) (leg z) (leg zk) (y , ys) = cong₂ _,_ (τυ-leg d e p y) (τυz D z zk ys)

pfτz : ∀ {ds es ps fs ks} (D : Dist ds es ps) → Zip _+ₙ_ ds es fs → Zip _×ₙ_ fs ps ks → Pf ks (shK′ D)
pfτz end     end     end      = []
pfτz (leg {d} {e} {p} D) (leg z) (leg zk) = (λ x → just (τleg d e p x)) ∷ pfτz D z zk

gapp-pfτz : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks) (x : Index ks) →
  gapp (pfτz D z zk) x ≡ just (τz D z zk x)
gapp-pfτz end end end tt = refl
gapp-pfτz (leg D) (leg z) (leg zk) (x , xs) = cong (consM (just _)) (gapp-pfτz D z zk xs)

pfυz : ∀ {ds es ps fs ks} (D : Dist ds es ps) → Zip _+ₙ_ ds es fs → Zip _×ₙ_ fs ps ks → Pf (shK′ D) ks
pfυz end     end     end      = []
pfυz (leg {d} {e} {p} D) (leg z) (leg zk) = (λ y → just (υleg d e p y)) ∷ pfυz D z zk

gapp-pfυz : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks) (y : Index (shK′ D)) →
  gapp (pfυz D z zk) y ≡ just (υz D z zk y)
gapp-pfυz end end end tt = refl
gapp-pfυz (leg D) (leg z) (leg zk) (y , ys) = cong (consM (just _)) (gapp-pfυz D z zk ys)

-- (X ⊗ P) ⊕ (X′ ⊗ P)  ⪰  (X ⊕ X′) ⊗ P
direct-kron-sel′ : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks)
  (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) →
  SelRestricts (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)) (kron zk (direct z X X′) P)
direct-kron-sel′ D z zk X X′ P =
  restricts (selMaps (pfτz D z zk)) wit , SelMaps-selMaps (pfτz D z zk)
  where
  wit : act (selMaps (pfτz D z zk)) (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)) ≈ᵗ kron zk (direct z X X′) P
  wit x = trans (act-sel (pfτz D z zk) _ x) (trans (cong (maybe′ _ 0ℚ) (gapp-pfτz D z zk x)) (law-at-z D z zk X X′ P x))

-- (X ⊕ X′) ⊗ P  ⪰  (X ⊗ P) ⊕ (X′ ⊗ P)
kron-direct-sel′ : ∀ {ds es ps fs ks} (D : Dist ds es ps) (z : Zip _+ₙ_ ds es fs) (zk : Zip _×ₙ_ fs ps ks)
  (X : Tensor ds) (X′ : Tensor es) (P : Tensor ps) →
  SelRestricts (kron zk (direct z X X′) P) (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P))
kron-direct-sel′ D z zk X X′ P =
  restricts (selMaps (pfυz D z zk)) wit , SelMaps-selMaps (pfυz D z zk)
  where
  wit : act (selMaps (pfυz D z zk)) (kron zk (direct z X X′) P) ≈ᵗ direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)
  wit y = trans (act-sel (pfυz D z zk) _ y) (trans (cong (maybe′ _ 0ℚ) (gapp-pfυz D z zk y))
          (trans (sym (law-at-z D z zk X X′ P (υz D z zk y))) (cong (direct (zS D) (kron (zG D) X P) (kron (zH D) X′ P)) (τυz D z zk y))))

------------------------------------------------------------------------
-- The word tree.  Stage n holds the leg sizes qs, their `Dist`, and the tensor Tₙ over qs:
--     T₀ = power (X ⊕ X′) 0,     Tₙ₊₁ = (X ⊗ Tₙ) ⊕ (X′ ⊗ Tₙ).
-- Its shape is computed from the stage, so no shape equation is needed.

-- Leg sizes of the next stage: d·p + e·p.
nextDist : ∀ {ds es ps} (D : Dist ds es ps) → Dist ds es (shK′ D)
nextDist end     = end
nextDist (leg D) = leg (nextDist D)

-- Base stage: every leg has size (d+e)⁰ = 1.
baseDist : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Dist ds es (map (_^ 0) fs)
baseDist end     = end
baseDist (leg z) = leg (baseDist z)

record Stage (ds es : Shape) : Set where
  constructor stage
  field
    qs   : Shape
    dist : Dist ds es qs
    tens : Tensor qs

open Stage

stepStage : ∀ {ds es} → Tensor ds → Tensor es → Stage ds es → Stage ds es
stepStage X X′ (stage qs D T) = stage (shK′ D) (nextDist D) (direct (zS D) (kron (zG D) X T) (kron (zH D) X′ T))

tower : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Tensor ds → Tensor es → ℕ → Stage ds es
tower {fs = fs} z X X′ zero    = stage (map (_^ 0) fs) (baseDist z) (power (direct z X X′) 0)
tower z X X′ (suc n) = stepStage X X′ (tower z X X′ n)

-- The word-tree tensor Tₙ.
T : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (n : ℕ) → Tensor (qs (tower z X X′ n))
T z X X′ n = tens (tower z X X′ n)

-- (X ⊕ X′)ⁿ ⪰ Tₙ
power-to-tower : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (n : ℕ) →
  SelRestricts (power (direct z X X′) n) (T z X X′ n)
power-to-tower z X X′ zero    = SelRestricts-refl _
power-to-tower {fs = fs} z X X′ (suc n) =
  SelRestricts-trans
    (SelRestricts-kron-right (power-step fs n) (zkOf z (dist (tower z X X′ n))) (direct z X X′) (power-to-tower z X X′ n))
    (kron-direct-sel′ (dist (tower z X X′ n)) z (zkOf z (dist (tower z X X′ n))) X X′ (T z X X′ n))

-- Tₙ ⪰ (X ⊕ X′)ⁿ
tower-to-power : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (n : ℕ) →
  SelRestricts (T z X X′ n) (power (direct z X X′) n)
tower-to-power z X X′ zero    = SelRestricts-refl _
tower-to-power {fs = fs} z X X′ (suc n) =
  SelRestricts-trans
    (direct-kron-sel′ (dist (tower z X X′ n)) z (zkOf z (dist (tower z X X′ n))) X X′ (T z X X′ n))
    (SelRestricts-kron-right (zkOf z (dist (tower z X X′ n))) (power-step fs n) (direct z X X′) (tower-to-power z X X′ n))

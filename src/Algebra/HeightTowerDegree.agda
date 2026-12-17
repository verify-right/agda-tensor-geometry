{-# OPTIONS --safe --without-K #-}
-- Degree placement for the height tower in R^{m+1}: its homology sits in degree m.
--
-- `local`: the class map of `Algebra.HeightTower.tower m` reads only the values of a chain on sets of size m
-- (by induction: the base reads the value at ∅, each cone step adds the split index, transport is pointwise).
-- `off-degree`: an arrangement cycle vanishing on all sets of size m is a boundary. Together with `tower`
-- (homology R¹) this places the class in degree m = n − 1, as in the report's Theorem 4.3.
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
module Algebra.HeightTowerDegree {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base using () renaming (zero to fz)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Algebra.HeightTower R using (Kn; whole; As; tower)
import Algebra.HomologyIs as HI
import Algebra.DeletionComplex as DC
import Algebra.DistributiveAcyclic as DA
import Algebra.ConeTransfer as CT
import Algebra.TopVanishing as TV

module _ (m : ℕ) where
  private
    G = Kn (suc m)
    module G = AbelianGroup G
    module Z = AbelianGroup (Kn 1)
    module T = HI.HomologyIs (tower m)

  local : ∀ f g → (∀ U → TV.size G U P.≡ m → f U G.≈ g U) → T.λ′ f Z.≈ T.λ′ g
  local = go m
    where
    go : ∀ k (f g : DC.Chain (Kn (suc k)) (suc (suc k))) →
         (∀ U → TV.size (Kn (suc k)) U P.≡ k → AbelianGroup._≈_ (Kn (suc k)) (f U) (g U)) →
         AbelianGroup._≈_ (Kn 1) (HI.HomologyIs.λ′ (tower k) f) (HI.HomologyIs.λ′ (tower k) g)
    go zero f g e = e (false ∷ false ∷ []) P.refl
    go (suc k) f g e = go k _ _ (λ V s → λ i → e (true ∷ V) (P.cong suc s) (Data.Fin.Base.suc i))
      where import Data.Fin.Base

  off-degree : ∀ f → CT.Chain-in G (whole (suc m)) (As (suc m)) f → DA.Cycle G f →
    (∀ U → TV.size G U P.≡ m → f U G.≈ G.ε) →
    Σ[ b ∈ DC.Chain G (suc (suc m)) ] (CT.Chain-in G (whole (suc m)) (As (suc m)) b × DC._≋_ G (DC.∂ G b) f)
  off-degree f f-in f-cyc vanish =
    T.0→bd f f-in f-cyc
      (Z.trans (local f (λ _ → G.ε) vanish)
               (T.bd→0 (λ _ → G.ε) (λ U → _ , λ i _ → DC.ε-closed {G = G} (As (suc m) i))
                  (λ V → DC.∂-zero G V) (λ _ → G.ε)
                  (λ U → _ , λ i _ → DC.ε-closed {G = G} (As (suc m) i)) (λ V → DC.∂-zero G V)))

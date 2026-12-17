{-# OPTIONS --safe --without-K #-}
-- Canonical contracting homotopy for coordinate arrangements (report Thm 3.6, sign-free, any coefficients).
--
-- Ambient K^I = I → K (pointwise, K any abelian group, I any index type, e.g. Fin d). The arrangement is given by S : I → Vec Bool n,
-- S j i = true meaning eⱼ ∈ Aᵢ, i.e. Aᵢ = {v : vⱼ = 0 whenever S j i = false} (`Coord`). If every eⱼ lies in some
-- Aᵢ (`Nonempty (S j)`), then `h f` (coordinate j: `BooleanContraction.hS (S j)`, inserting the least index of S j)
-- satisfies `homotopy`: ∂(h f) ∙ h(∂ f) = f for every arrangement chain f.
open import Algebra.Bundles using (AbelianGroup)
open import Data.Nat.Base using (ℕ; zero; suc)
module Algebra.CoordinateContraction {c ℓ} (K : AbelianGroup c ℓ) (I : Set) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Level using (_⊔_)
import Relation.Binary.PropositionalEquality as P
import Algebra.Construct.Pointwise as PW
import Algebra.DeletionComplex as DC
import Algebra.ConeTransfer as CT
import Algebra.BooleanContraction as BC
import Algebra.ArrangementTransport as AT

Kd : AbelianGroup c ℓ
Kd = PW.abelianGroup I K

private
  module k = AbelianGroup K
  module g = AbelianGroup Kd

module _ {n} (S : I → Vec Bool n) where
  Coord : Fin n → DC.Subgroup Kd ℓ
  Coord i = record
    { member = λ v → ∀ j → lookup (S j) i P.≡ false → v j k.≈ k.ε
    ; ε-closed = λ j _ → k.refl
    ; ∙-closed = λ a b j e → k.trans (k.∙-cong (a j e) (b j e)) (k.identityˡ k.ε)
    ; ⁻¹-closed = λ a j e → k.trans (k.⁻¹-cong (a j e)) ε⁻¹≈ε
    ; resp = λ eq a j e → k.trans (k.sym (eq j)) (a j e) }
    where open import Algebra.Properties.Group k.group using (ε⁻¹≈ε)

  whole : DC.Subgroup Kd ℓ
  whole = record { member = λ _ → Data.Unit.Polymorphic.⊤ {ℓ} ; ε-closed = tt ; ∙-closed = λ _ _ → tt ; ⁻¹-closed = λ _ → tt ; resp = λ _ _ → tt }
    where import Data.Unit.Polymorphic

  -- Coordinate j of a chain.
  coord : DC.Chain Kd n → I → DC.Chain K n
  coord f j U = f U j

  h : DC.Chain Kd n → DC.Chain Kd n
  h f U j = BC.hS K (S j) (coord f j) U

  private
    ev : I → AT.Hom K Kd
    ev j = record { φ = λ v → v j ; φ-cong = λ e → e j ; φ-ε = k.refl ; φ-∙ = λ _ _ → k.refl ; φ-⁻¹ = λ _ → k.refl }

    -- Arrangement chains are supported on S j in coordinate j.
    supp : ∀ {m} (T : Vec Bool m) (g′ : DC.Chain K m) →
      (∀ U i → lookup U i P.≡ true → lookup T i P.≡ false → g′ U k.≈ k.ε) → BC.Supp K T g′
    supp [] g′ z = tt
    supp (true ∷ T) g′ z = supp T _ (λ U i a b → z (false ∷ U) (suc i) a b) , supp T _ (λ U i a b → z (true ∷ U) (suc i) a b)
    supp (false ∷ T) g′ z = (λ V → z (true ∷ V) zero P.refl P.refl) , supp T _ (λ U i a b → z (false ∷ U) (suc i) a b)

  homotopy : (∀ j → BC.Nonempty K (S j)) → ∀ f → CT.Chain-in Kd whole Coord f →
    DC._≋_ Kd (λ V → (DC.∂ Kd (h f) V) g.∙ (h (DC.∂ Kd f) V)) f
  homotopy ne f f-in V j =
    k.trans (k.∙-cong (k.sym (AT.∂-hom K Kd (ev j) (h f) V))
                      (BC.hS-cong K (S j) (λ W → k.sym (AT.∂-hom K Kd (ev j) f W)) V))
            (BC.homotopy K (S j) (ne j) (coord f j)
               (supp (S j) (coord f j) (λ U′ i a b → proj₂ (f-in U′) i a j b)) V)

  -- h preserves arrangement chains.
  h-in : ∀ f → CT.Chain-in Kd whole Coord f → CT.Chain-in Kd whole Coord (h f)
  h-in f f-in U = tt , λ i a j e →
    BC.Supp⇒zero K (S j) (coord (h f) j)
      (BC.hS-supp K (S j) (coord f j) (supp (S j) (coord f j) (λ U′ i′ a′ b′ → proj₂ (f-in U′) i′ a′ j b′))) U i a e

  -- General case: covered coordinates are contracted by hS, uncovered ones (S j empty) are kept at U = ∅.
  --   `homotopy′`: ∂(h′ f) + h′(∂ f) + p f = f, where p f keeps the uncovered coordinates of f(∅) and is zero
  --   elsewhere. So H(arrangement complex) ≅ the uncovered coordinates (the quotient V / ΣAᵢ in adapted coordinates).
  private
    hc : ∀ {j} → Dec (BC.Nonempty K (S j)) → DC.Chain Kd n → Vec Bool n → AbelianGroup.Carrier K
    hc {j} (yes _) f U = BC.hS K (S j) (coord f j) U
    hc (no _) f U = k.ε

    pu : I → DC.Chain Kd n → (U : Vec Bool n) → Dec (BC.Nonempty K U) → AbelianGroup.Carrier K
    pu j f U (yes _) = k.ε
    pu j f U (no _) = f U j

    pc : ∀ {j} → Dec (BC.Nonempty K (S j)) → DC.Chain Kd n → Vec Bool n → AbelianGroup.Carrier K
    pc (yes _) f U = k.ε
    pc {j} (no _) f U = pu j f U (BC.Nonempty? K U)

  h′ : DC.Chain Kd n → DC.Chain Kd n
  h′ f U j = hc (BC.Nonempty? K (S j)) f U

  p : DC.Chain Kd n → DC.Chain Kd n
  p f U j = pc (BC.Nonempty? K (S j)) f U

  homotopy′ : ∀ f → CT.Chain-in Kd whole Coord f →
    ∀ V j → ((DC.∂ Kd (h′ f) V j) k.∙ (h′ (DC.∂ Kd f) V j)) k.∙ (p f V j) k.≈ f V j
  homotopy′ f f-in V j = k.trans (k.∙-congʳ (k.∙-congʳ (k.sym (AT.∂-hom K Kd (ev j) (h′ f) V)))) (go (BC.Nonempty? K (S j)))
    where
    sj = supp (S j) (coord f j) (λ U′ i a b → proj₂ (f-in U′) i a j b)
    go : (dd : Dec (BC.Nonempty K (S j))) →
      ((DC.∂ K (λ U → hc dd f U) V) k.∙ hc dd (DC.∂ Kd f) V) k.∙ pc dd f V k.≈ f V j
    go (yes ne) = k.trans (k.identityʳ _)
      (k.trans (k.∙-congˡ (BC.hS-cong K (S j) (λ W → k.sym (AT.∂-hom K Kd (ev j) f W)) V))
               (BC.homotopy K (S j) ne (coord f j) sj V))
    go (no ne) = k.trans (k.∙-congʳ (k.trans (k.∙-congʳ (DC.∂-zero K V)) (k.identityˡ k.ε))) (k.trans (k.identityˡ _) (pu-ok (BC.Nonempty? K V)))
      where
      pu-ok : (du : Dec (BC.Nonempty K V)) → pu j f V du k.≈ f V j
      pu-ok (yes inh) = k.sym (BC.empty-supp K (S j) (coord f j) ne sj V inh)
      pu-ok (no _) = k.refl

  h′-cong : ∀ {f g} → DC._≋_ Kd f g → DC._≋_ Kd (h′ f) (h′ g)
  h′-cong {f} {g} e U j = go (BC.Nonempty? K (S j))
    where
    go : (dd : Dec (BC.Nonempty K (S j))) → hc dd f U k.≈ hc dd g U
    go (yes _) = BC.hS-cong K (S j) (λ W → e W j) U
    go (no _) = k.refl

  -- h′ preserves arrangement chains.
  h′-in : ∀ f → CT.Chain-in Kd whole Coord f → CT.Chain-in Kd whole Coord (h′ f)
  h′-in f f-in U = tt , λ i a j e → go j (BC.Nonempty? K (S j)) i a e
    where
    go : ∀ j (dd : Dec (BC.Nonempty K (S j))) i → lookup U i P.≡ true → lookup (S j) i P.≡ false → hc dd f U k.≈ k.ε
    go j (yes _) i a e = BC.Supp⇒zero K (S j) (coord (h f) j)
      (BC.hS-supp K (S j) (coord f j) (supp (S j) (coord f j) (λ U′ i′ a′ b′ → proj₂ (f-in U′) i′ a′ j b′))) U i a e
    go j (no _) i a e = k.refl

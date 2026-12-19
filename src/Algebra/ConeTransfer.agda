{-# OPTIONS --safe --without-K #-}
-- Homology of an arrangement whose deletion part is acyclic equals the shifted homology of its restriction.
--
-- Setting as in `Algebra.DistributiveAcyclic`: subgroups X, A₀,…,A_n of an abelian group. Split off A₀:
-- the deletion arrangement (X; A₁,…,A_n) and the restriction (X ∩ A₀; A₀ ∩ A₁,…,A₀ ∩ A_n). Since ∂ is
-- defined by this split (`Algebra.DeletionComplex`), the full complex is the mapping cone of the inclusion
-- restriction → deletion; with an acyclic deletion part (`Acyclic`, every cycle a boundary, including degree 0)
-- the long exact sequence collapses to an isomorphism H(full) ≅ H(restriction) shifted by one. Constructively:
--   `lift`: every restriction cycle g is the A₀-part (c(0 ∪ −)) of a full cycle;
--   `to-full`: a full cycle whose A₀-part is a restriction boundary is a full boundary;
--   `to-res`: the A₀-part of a full boundary is a restriction boundary.
-- Consumers: the height tower (normals e₁,…,e_d,(1,…,1)) and dimension bounds of the arrangement homology.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.ConeTransfer {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (_∩_; In; Cycle)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
import Relation.Binary.PropositionalEquality as P

module _ {p : Level} where
  Chain-in : ∀ {n} → Subgroup p → (Fin n → Subgroup p) → Chain n → Set p
  Chain-in X As f = ∀ U → In X As U (f U)

  Acyclic : ∀ {n} → Subgroup p → (Fin n → Subgroup p) → Set (c ⊔ ℓ ⊔ p)
  Acyclic X As = ∀ f → Chain-in X As f → Cycle f → Σ[ b ∈ Chain _ ] (Chain-in X As b × ∂ b ≋ f)

  module Split {n} (X : Subgroup p) (As : Fin (suc n) → Subgroup p) where
    A₀ = As zero
    Rest : Fin n → Subgroup p
    Rest i = As (suc i)
    X′ = X ∩ A₀
    Res : Fin n → Subgroup p
    Res i = A₀ ∩ Rest i

    private
      res⇒del : ∀ {V x} → In X′ Res V x → In X Rest V x
      res⇒del ((x∈ , _) , w) = x∈ , λ i e → proj₂ (w i e)

      res⇒true : ∀ {V x} → In X′ Res V x → In X As (true ∷ V) x
      res⇒true ((x∈ , a∈) , w) = x∈ , λ { zero _ → a∈ ; (suc i) e → proj₂ (w i e) }

      del⇒false : ∀ {V x} → In X Rest V x → In X As (false ∷ V) x
      del⇒false (x∈ , w) = x∈ , λ { zero () ; (suc i) e → w i e }

      true⇒res : ∀ {V x} → In X As (true ∷ V) x → In X′ Res V x
      true⇒res (x∈ , w) = (x∈ , w zero P.refl) , λ i e → w zero P.refl , w (suc i) e

      false⇒del : ∀ {V x} → In X As (false ∷ V) x → In X Rest V x
      false⇒del (x∈ , w) = x∈ , λ i e → w (suc i) e

      inv-in : ∀ {m} (Y : Subgroup p) (Bs : Fin m → Subgroup p) {V x} → In Y Bs V x → In Y Bs V (x ⁻¹)
      inv-in Y Bs (x∈ , w) = ⁻¹-closed Y x∈ , λ i e → ⁻¹-closed (Bs i) (w i e)

      ∙-in : ∀ {m} (Y : Subgroup p) (Bs : Fin m → Subgroup p) {V x y} → In Y Bs V x → In Y Bs V y → In Y Bs V (x ∙ y)
      ∙-in Y Bs (x∈ , w) (y∈ , v) = ∙-closed Y x∈ y∈ , λ i e → ∙-closed (Bs i) (w i e) (v i e)

      -- x ∙ y ≈ ε ⇔ y ≈ x⁻¹
      right-inv : ∀ {x y} → y ≈ x ⁻¹ → x ∙ y ≈ ε
      right-inv {x} e = trans (∙-congˡ e) (inverseʳ x)

      from-sum : ∀ {x y} → x ∙ y ≈ ε → y ≈ x ⁻¹
      from-sum {x} {y} h = trans (sym (identityˡ y)) (trans (∙-congʳ (sym (inverseˡ x))) (trans (assoc _ _ _) (trans (∙-congˡ h) (identityʳ _))))

    ------------------------------------------------------------------------
    -- Exactness witnesses, with no acyclicity assumption
    --
    -- The full complex is the mapping cone of the inclusion of the restriction into the deletion arrangement, because
    -- ∂ splits as  (∂f)(true ∷ V) = −∂(f_t)(V)  and  (∂f)(false ∷ V) = f_t(V) + ∂(f_f)(V), where f_t = f(true ∷ −) and
    -- f_f = f(false ∷ −). The three lemmas below are the cone's exactness, each a direct reading of those equations:
    --   `true-cycle`   the connecting map is defined on cycles: the true part of a full cycle is a restriction cycle;
    --   `false-bounds` the connecting map lands in boundaries: that true part, viewed in the deletion arrangement, is
    --                  minus the boundary of the false part, so its deletion class vanishes;
    --   `lift-bounded` conversely, a restriction cycle that bounds in the deletion arrangement is the true part of a
    --                  full cycle, which is exactness at the restriction.
    -- Together they say: a restriction cycle comes from a full cycle exactly when it bounds in the deletion
    -- arrangement. The acyclic case below is the instance where every deletion cycle bounds.

    -- The true part of a full cycle is a cycle of the restriction.
    true-cycle : ∀ (f : Chain (suc n)) → Cycle f → Cycle (λ V → f (true ∷ V))
    true-cycle f f-cyc V = trans (sym (⁻¹-involutive (∂ (λ W → f (true ∷ W)) V)))
      (trans (⁻¹-cong (f-cyc (true ∷ V))) ε⁻¹≈ε)

    -- The false part of a full cycle bounds its true part, with a sign.
    false-bounds : ∀ (f : Chain (suc n)) → Cycle f → ∀ V → ∂ (λ W → f (false ∷ W)) V ≈ f (true ∷ V) ⁻¹
    false-bounds f f-cyc V = from-sum (f-cyc (false ∷ V))

    -- A restriction cycle bounding in the deletion arrangement is the true part of a full cycle.
    lift-bounded : ∀ g → Chain-in X′ Res g → Cycle g →
      ∀ h → Chain-in X Rest h → (∀ V → ∂ h V ≈ g V ⁻¹) →
      Σ[ f ∈ Chain (suc n) ] (Chain-in X As f × Cycle f × (∀ V → f (true ∷ V) ≈ g V))
    lift-bounded g g-in g-cyc h h-in h-∂ = f , f-in , f-cyc , λ V → refl
      where
      f : Chain (suc n)
      f (true ∷ V) = g V
      f (false ∷ V) = h V
      f-in : Chain-in X As f
      f-in (true ∷ V) = res⇒true {V} {g V} (g-in V)
      f-in (false ∷ V) = del⇒false {V} {h V} (h-in V)
      f-cyc : Cycle f
      f-cyc (true ∷ V) = trans (⁻¹-cong (g-cyc V)) ε⁻¹≈ε
      f-cyc (false ∷ V) = right-inv (h-∂ V)

    -- The deletion part sits inside the full complex with vanishing true part.
    inj : Chain n → Chain (suc n)
    inj g (true ∷ V) = ε
    inj g (false ∷ V) = g V

    inj-in : ∀ g → Chain-in X Rest g → Chain-in X As (inj g)
    inj-in g g-in (true ∷ V) = res⇒true {V} {ε} ((ε-closed X′ , λ i e → ε-closed (Res i)))
    inj-in g g-in (false ∷ V) = del⇒false {V} {g V} (g-in V)

    -- ∂ commutes with the injection, so deletion cycles give full cycles and deletion boundaries give full
    -- boundaries.
    ∂-inj : ∀ g → ∂ (inj g) ≋ inj (∂ g)
    ∂-inj g (true ∷ V) = trans (⁻¹-cong (zero-∂ V)) ε⁻¹≈ε
      where
      zero-∂ : ∀ {m} (V : Vec Bool m) → ∂ {m} (λ _ → ε) V ≈ ε
      zero-∂ [] = refl
      zero-∂ (true ∷ W) = trans (⁻¹-cong (zero-∂ W)) ε⁻¹≈ε
      zero-∂ (false ∷ W) = trans (∙-congˡ (zero-∂ W)) (identityʳ ε)
    ∂-inj g (false ∷ V) = identityˡ _

    from-del : ∀ g → Chain-in X Rest g → Cycle g → Cycle (inj g)
    from-del g g-in g-cyc U = trans (∂-inj g U) (zero-at U)
      where
      zero-at : ∀ U → inj (∂ g) U ≈ ε
      zero-at (true ∷ V) = refl
      zero-at (false ∷ V) = g-cyc V

    -- Exactness at the full complex: a full cycle whose true part bounds in the restriction is, modulo a boundary,
    -- the injection of a deletion cycle.
    exact-at-full : ∀ (f : Chain (suc n)) → Chain-in X As f → Cycle f →
      ∀ bt → Chain-in X′ Res bt → (∀ V → ∂ bt V ≈ f (true ∷ V)) →
      Σ[ g ∈ Chain n ] (Chain-in X Rest g × Cycle g ×
        Σ[ b ∈ Chain (suc n) ] (Chain-in X As b × (∀ U → f U ≈ ∂ b U ∙ inj g U)))
    exact-at-full f f-in f-cyc bt bt-in bt-∂ = g , g-in , g-cyc , b , b-in , decompose
      where
      g : Chain n
      g V = f (false ∷ V) ∙ bt V
      g-in : Chain-in X Rest g
      g-in V = ∙-in X Rest {V} {f (false ∷ V)} {bt V}
        (false⇒del {V} {f (false ∷ V)} (f-in (false ∷ V))) (res⇒del {V} {bt V} (bt-in V))
      g-cyc : Cycle g
      g-cyc V = trans (∂-add (λ W → f (false ∷ W)) bt V)
        (trans (∙-cong (false-bounds f f-cyc V) (bt-∂ V)) (inverseˡ _))
      b : Chain (suc n)
      b (true ∷ V) = bt V ⁻¹
      b (false ∷ V) = ε
      b-in : Chain-in X As b
      b-in (true ∷ V) = res⇒true {V} {bt V ⁻¹} (inv-in X′ Res {V} {bt V} (bt-in V))
      b-in (false ∷ V) = del⇒false {V} {ε} (ε-closed X , λ i e → ε-closed (Rest i))
      ∂b-true : ∀ V → ∂ b (true ∷ V) ≈ f (true ∷ V)
      ∂b-true V = trans (⁻¹-cong (trans (∂-inverse bt V) (⁻¹-cong (bt-∂ V)))) (⁻¹-involutive _)
      ∂b-false : ∀ V → ∂ b (false ∷ V) ≈ bt V ⁻¹
      ∂b-false V = trans (∙-congˡ (zero-∂ V)) (identityʳ _)
        where
        zero-∂ : ∀ {m} (V : Vec Bool m) → ∂ {m} (λ _ → ε) V ≈ ε
        zero-∂ [] = refl
        zero-∂ (true ∷ W) = trans (⁻¹-cong (zero-∂ W)) ε⁻¹≈ε
        zero-∂ (false ∷ W) = trans (∙-congˡ (zero-∂ W)) (identityʳ ε)
      decompose : ∀ U → f U ≈ ∂ b U ∙ inj g U
      decompose (true ∷ V) = trans (sym (identityʳ _)) (∙-cong (sym (∂b-true V)) refl)
      decompose (false ∷ V) = sym (trans (∙-cong (∂b-false V) refl)
        (trans (∙-congˡ (comm (f (false ∷ V)) (bt V)))
          (trans (sym (assoc _ _ _)) (trans (∙-congʳ (inverseˡ (bt V))) (identityˡ _)))))

    -- Exactness at the deletion arrangement: a deletion cycle whose injection bounds in the full complex differs from a
    -- restriction cycle by a deletion boundary.
    exact-at-del : ∀ (g : Chain n) → Chain-in X Rest g → Cycle g →
      ∀ (b : Chain (suc n)) → Chain-in X As b → (∀ U → inj g U ≈ ∂ b U) →
      Σ[ r ∈ Chain n ] (Chain-in X′ Res r × Cycle r ×
        Σ[ h ∈ Chain n ] (Chain-in X Rest h × (∀ V → g V ≈ r V ∙ ∂ h V)))
    exact-at-del g g-in g-cyc b b-in b-∂ = r , r-in , r-cyc , h , h-in , difference
      where
      r : Chain n
      r V = b (true ∷ V)
      h : Chain n
      h V = b (false ∷ V)
      r-in : Chain-in X′ Res r
      r-in V = true⇒res {V} {b (true ∷ V)} (b-in (true ∷ V))
      h-in : Chain-in X Rest h
      h-in V = false⇒del {V} {b (false ∷ V)} (b-in (false ∷ V))
      r-cyc : Cycle r
      r-cyc V = trans (sym (⁻¹-involutive (∂ r V))) (trans (⁻¹-cong (sym (b-∂ (true ∷ V)))) ε⁻¹≈ε)
      difference : ∀ V → g V ≈ r V ∙ ∂ h V
      difference V = b-∂ (false ∷ V)

    module _ (acyc : Acyclic X Rest) where
      -- Every deletion cycle bounds, so `lift-bounded` applies to every restriction cycle.
      lift : ∀ g → Chain-in X′ Res g → Cycle g →
        Σ[ f ∈ Chain (suc n) ] (Chain-in X As f × Cycle f × (∀ V → f (true ∷ V) ≈ g V))
      lift g g-in g-cyc = lift-bounded g g-in g-cyc h (proj₁ (proj₂ sol)) (λ V → proj₂ (proj₂ sol) V)
        where
        g⁻ : Chain n
        g⁻ V = g V ⁻¹
        g⁻-cyc : Cycle g⁻
        g⁻-cyc V = trans (∂-inverse g V) (trans (⁻¹-cong (g-cyc V)) ε⁻¹≈ε)
        sol = acyc g⁻ (λ U → inv-in X Rest {U} {g U} (res⇒del {U} {g U} (g-in U))) g⁻-cyc
        h : Chain n
        h = proj₁ sol

      -- Exactness plus acyclicity: the deletion cycle left over is itself a boundary, so f bounds.
      to-full : ∀ f → Chain-in X As f → Cycle f →
        ∀ bt → Chain-in X′ Res bt → ∂ bt ≋ (λ V → f (true ∷ V)) →
        Σ[ b ∈ Chain (suc n) ] (Chain-in X As b × ∂ b ≋ f)
      to-full f f-in f-cyc bt bt-in bt-∂ = total , total-in , total-∂
        where
        step = exact-at-full f f-in f-cyc bt bt-in bt-∂
        g = proj₁ step
        b = proj₁ (proj₂ (proj₂ (proj₂ step)))
        sol = acyc g (proj₁ (proj₂ step)) (proj₁ (proj₂ (proj₂ step)))
        h = proj₁ sol
        total : Chain (suc n)
        total U = b U ∙ inj h U
        total-in : Chain-in X As total
        total-in U = ∙-in X As {U} {b U} {inj h U}
          (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ step)))) U) (inj-in h (proj₁ (proj₂ sol)) U)
        total-∂ : ∂ total ≋ f
        total-∂ U = trans (∂-add b (inj h) U)
          (trans (∙-congˡ (trans (∂-inj h U) (inj-cong (proj₂ (proj₂ sol)) U)))
            (sym (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ step)))) U)))
          where
          inj-cong : ∀ {h′ g′} → h′ ≋ g′ → inj h′ ≋ inj g′
          inj-cong e (true ∷ V) = refl
          inj-cong e (false ∷ V) = e V

    to-res : ∀ f b → Chain-in X As b → ∂ b ≋ f →
      Σ[ b′ ∈ Chain n ] (Chain-in X′ Res b′ × ∂ b′ ≋ (λ V → f (true ∷ V)))
    to-res f b b-in b-∂ = (λ V → b (true ∷ V) ⁻¹) , (λ V → inv-in X′ Res {V} {b (true ∷ V)} (true⇒res {V} {b (true ∷ V)} (b-in (true ∷ V)))) ,
      λ V → trans (∂-inverse (λ W → b (true ∷ W)) V) (b-∂ (true ∷ V))

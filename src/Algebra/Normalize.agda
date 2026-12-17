{-# OPTIONS --safe --without-K #-}
-- Normalization by a common subgroup (report Lemma 1.4, one direction, checked independently).
--
-- Let D ⊆ X and D ⊆ Aᵢ for all i (n ≥ 1). `normalize`: if the quotient arrangement (X/D; Aᵢ/D) in G/D
-- (`Algebra.QuotientGroup`) has homology Z, so does (X; A), with the same class map.
-- Key fact `D-acyclic`: the arrangement with X = Aᵢ = D is acyclic in all degrees (identity projections,
-- `Algebra.ProjectiveDist`; spanning x = x + 0 + … + 0). It corrects quotient boundaries and quotient cycles,
-- whose defects are D-valued cycles, into genuine ones.
-- Typical use: D = ⋂ Aᵢ reduces to the case ⋂ (Aᵢ/D) = 0 of `Algebra.TopVanishing`.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.Normalize {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (Cycle; Dist; _∩_)
open import Data.Unit.Polymorphic using (tt)
open import Algebra.ConeTransfer G using (Chain-in; Acyclic)
open import Algebra.FullAcyclic G using (Spanning; full-acyclic)
import Algebra.HomologyIs as HI
import Algebra.QuotientGroup as QG
import Algebra.DeletionComplex as DC
import Algebra.ConeTransfer
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as P
import Data.Bool.Base
open import Data.Vec.Base using ([]; _∷_)

module _ {p : Level} (D : Subgroup p) where
  private
    Σ-ε : ∀ {m} → Σ {m} (λ _ → ε) ≈ ε
    Σ-ε {zero} = refl
    Σ-ε {suc m} = trans (∙-congˡ (Σ-ε {m})) (identityˡ ε)

  -- If X ⊆ every Aᵢ, decompositions can be taken as given.
  inside-dist : ∀ {q n} (X : Subgroup q) (As : Fin n → Subgroup q) → (∀ i {x} → member X x → member (As i) x) → Dist X As
  inside-dist {n = zero} X As sub = tt
  inside-dist {n = suc n} X As sub =
    (λ x b x∈ x∈A₀ b∈ x≈ → b , (λ i → proj₁ (b∈ i) , sub zero (proj₁ (b∈ i)) , proj₂ (b∈ i)) , x≈) ,
    inside-dist (X ∩ As zero) (λ i → As zero ∩ As (suc i)) (λ i (x∈ , a₀) → a₀ , sub (suc i) x∈) ,
    inside-dist X (λ i → As (suc i)) (λ i → sub (suc i))

  D-acyclic : ∀ {m} → Acyclic {n = suc m} D (λ _ → D)
  D-acyclic {m} = full-acyclic D (λ _ → D) (inside-dist D (λ _ → D) (λ _ d → d)) span
    where
    span : Spanning D (λ _ → D)
    span x d = (λ { zero → x ; (suc i) → ε }) , (λ { zero → d , d ; (suc i) → ε-closed D , ε-closed D }) ,
               sym (trans (∙-congˡ (Σ-ε {m})) (identityʳ x))

  module _ {q n} (X : Subgroup q) (As : Fin (suc n) → Subgroup q)
           (D⊆X : ∀ {x} → member D x → member X x) (D⊆A : ∀ i {x} → member D x → member (As i) x)
           {z ℓz} (Z : Setoid z ℓz) (0Z : Setoid.Carrier Z) where
    private
      G/D = QG._/_ G D
      Xq = QG.sub/ G D X D⊆X
      Asq : Fin (suc n) → DC.Subgroup G/D (p ⊔ q)
      Asq i = QG.sub/ G D (As i) (D⊆A i)
      _≈D_ = QG._≈D_ G D

      in→q : ∀ {f} → Chain-in X As f → Algebra.ConeTransfer.Chain-in G/D Xq Asq f
      in→q m V = Level.lift (proj₁ (m V)) , λ i e → Level.lift (proj₂ (m V) i e)

      in←q : ∀ {f} → Algebra.ConeTransfer.Chain-in G/D Xq Asq f → Chain-in X As f
      in←q m V = Level.lower (proj₁ (m V)) , λ i e → Level.lower (proj₂ (m V) i e)

      -- d ≈_D e as a statement about D.
      inD : ∀ {x y} → x ≈D y → member D (y ∙ x ⁻¹)
      inD {x} {y} d = resp D (trans (sym (⁻¹-∙-comm x (y ⁻¹))) (trans (∙-congˡ (⁻¹-involutive y)) (comm (x ⁻¹) y))) (⁻¹-closed D d)

      ∂≡ : ∀ {m} (f : Chain m) V → DC.∂ G/D f V P.≡ ∂ f V
      ∂≡ f [] = P.refl
      ∂≡ f (Data.Bool.Base.false ∷ V) = P.cong (f (Data.Bool.Base.true ∷ V) ∙_) (∂≡ (λ W → f (Data.Bool.Base.false ∷ W)) V)
      ∂≡ f (Data.Bool.Base.true ∷ V) = P.cong _⁻¹ (∂≡ (λ W → f (Data.Bool.Base.true ∷ W)) V)

      to-q : ∀ {f g : Chain (suc n)} → (∀ V → ∂ f V ≈ g V) → ∀ V → DC.∂ G/D f V ≈D g V
      to-q {f} e V = P.subst (λ t → t ≈D _) (P.sym (∂≡ f V)) (QG.lift G D (e V))

      from-q : ∀ {f g : Chain (suc n)} → (∀ V → DC.∂ G/D f V ≈D g V) → ∀ V → ∂ f V ≈D g V
      from-q {f} e V = P.subst (λ t → t ≈D _) (∂≡ f V) (e V)

      D-chain : ∀ {e : Chain (suc n)} → (∀ V → member D (e V)) → Chain-in D (λ _ → D) e
      D-chain m V = m V , λ _ _ → m V

    normalize : HI.HomologyIs G/D Xq Asq Z 0Z → HI.HomologyIs G X As Z 0Z
    normalize h = record
      { λ′ = Q.λ′
      ; λ-cong = λ e → Q.λ-cong (λ V → QG.lift G D (e V))
      ; bd→0 = λ f f-in f-cyc b b-in b-∂ →
          Q.bd→0 f (in→q f-in) (to-q f-cyc) b (in→q b-in) (to-q b-∂)
      ; 0→bd = λ f f-in f-cyc zr →
          let r = Q.0→bd f (in→q f-in) (to-q f-cyc) zr
              b = proj₁ r
              e : Chain (suc n)
              e V = f V ∙ ∂ b V ⁻¹
              e-cyc : Cycle e
              e-cyc V = trans (∂-add f (λ W → ∂ b W ⁻¹) V)
                (trans (∙-cong (f-cyc V) (trans (∂-inverse (∂ b) V) (trans (⁻¹-cong (square-zero b V)) ε⁻¹≈ε))) (identityˡ ε))
              g = D-acyclic e (D-chain (λ V → inD (from-q (proj₂ (proj₂ r)) V))) e-cyc
          in (λ V → b V ∙ proj₁ g V) ,
             (λ V → ∙-closed X (proj₁ (in←q (proj₁ (proj₂ r)) V)) (D⊆X (proj₁ (proj₁ (proj₂ g) V))) ,
                    λ i e′ → ∙-closed (As i) (proj₂ (in←q (proj₁ (proj₂ r)) V) i e′) (D⊆A i (proj₁ (proj₁ (proj₂ g) V)))) ,
             λ V → trans (∂-add b (proj₁ g) V) (trans (∙-congˡ (proj₂ (proj₂ g) V))
                     (trans (∙-congˡ (comm _ _)) (trans (sym (assoc _ _ _)) (trans (∙-congʳ (inverseʳ (∂ b V))) (identityˡ (f V))))))
      ; onto = λ x →
          let o = Q.onto x
              f = proj₁ o
              df-D : ∀ V → member D (∂ f V)
              df-D V = resp D (trans (∙-congˡ ε⁻¹≈ε) (identityʳ _)) (from-q (proj₁ (proj₂ (proj₂ o))) V)
              g = D-acyclic (∂ f) (D-chain df-D) (square-zero f)
              f′ : Chain (suc n)
              f′ V = f V ∙ proj₁ g V ⁻¹
          in f′ ,
             (λ V → ∙-closed X (proj₁ (in←q (proj₁ (proj₂ o)) V)) (⁻¹-closed X (D⊆X (proj₁ (proj₁ (proj₂ g) V)))) ,
                    λ i e′ → ∙-closed (As i) (proj₂ (in←q (proj₁ (proj₂ o)) V) i e′) (⁻¹-closed (As i) (D⊆A i (proj₁ (proj₁ (proj₂ g) V))))) ,
             (λ V → trans (∂-add f (λ W → proj₁ g W ⁻¹) V)
                      (trans (∙-congˡ (trans (∂-inverse (proj₁ g) V) (⁻¹-cong (proj₂ (proj₂ g) V)))) (inverseʳ (∂ f V)))) ,
             Setoid.trans Z (Q.λ-cong (λ V → resp D
               (sym (trans (∙-congʳ (comm (f V) (proj₁ g V ⁻¹))) (trans (assoc _ _ _) (trans (∙-congˡ (inverseʳ (f V))) (identityʳ _)))))
               (⁻¹-closed D (proj₁ (proj₁ (proj₂ g) V))))) (proj₂ (proj₂ (proj₂ o))) }
      where module Q = HI.HomologyIs h

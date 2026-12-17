{-# OPTIONS --safe --without-K #-}
-- Normalization, converse direction (report Lemma 1.4): homology of (X; A) descends to (X/D; A/D).
--
-- On the quotient a class is only well defined on cycles, so the conclusion uses `HomologyOnCycles`
-- (a class map taking the cycle proof). Hypotheses: D ⊆ X, D ⊆ Aᵢ, and (X; A) has homology Z (an abelian group)
-- via an additive class map λ. `descend`: the quotient arrangement has homology Z via
--   λ_q f = λ(f − g),  where ∂g = ∂f with g D-valued (`Normalize.D-acyclic`),
-- i.e. the quotient cycle is first corrected to a genuine cycle. Additivity gives λ(F + ∂k) = λ F for D-chains k,
-- which makes λ_q independent of the representative.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.NormalizeConverse {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Algebra.Properties.AbelianGroup G using (⁻¹-∙-comm)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (Cycle)
open import Algebra.ConeTransfer G using (Chain-in)
open import Algebra.Normalize G using (D-acyclic)
import Algebra.HomologyIs as HI
import Algebra.QuotientGroup as QG
import Algebra.DeletionComplex as DC
import Algebra.DistributiveAcyclic as DA
import Algebra.ConeTransfer as CT
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
import Relation.Binary.PropositionalEquality as P

-- Homology Z with a class map defined on arrangement cycles.
record HomologyOnCycles {c′ ℓ′ p z ℓz} (H : AbelianGroup c′ ℓ′) {n} (X : DC.Subgroup H p) (As : Fin n → DC.Subgroup H p)
    (Z : AbelianGroup z ℓz) : Set (c′ ⊔ ℓ′ ⊔ p ⊔ z ⊔ ℓz) where
  private
    module Hc = DC H
    module Z = AbelianGroup Z
  field
    cls : ∀ f → CT.Chain-in H X As f → DA.Cycle H f → Z.Carrier
    cls-cong : ∀ {f g} m c m′ c′ → f Hc.≋ g → cls f m c Z.≈ cls g m′ c′
    bd→0 : ∀ f m c → ∀ b → CT.Chain-in H X As b → Hc.∂ b Hc.≋ f → cls f m c Z.≈ Z.ε
    0→bd : ∀ f m c → cls f m c Z.≈ Z.ε → Σ[ b ∈ Hc.Chain n ] (CT.Chain-in H X As b × Hc.∂ b Hc.≋ f)
    onto : ∀ x → Σ[ f ∈ Hc.Chain n ] Σ[ m ∈ CT.Chain-in H X As f ] Σ[ c ∈ DA.Cycle H f ] (cls f m c Z.≈ x)

private
  -- (a ∙ b⁻¹) ∙ (c ∙ d⁻¹)⁻¹ ≈ (a ∙ c⁻¹) ∙ (d ∙ b⁻¹)
  regroup : ∀ a b c d → (a ∙ b ⁻¹) ∙ (c ∙ d ⁻¹) ⁻¹ ≈ (a ∙ c ⁻¹) ∙ (d ∙ b ⁻¹)
  regroup a b c d =
    trans (∙-congˡ (trans (sym (⁻¹-∙-comm c (d ⁻¹))) (∙-congˡ (⁻¹-involutive d))))
    (trans (assoc a (b ⁻¹) (c ⁻¹ ∙ d))
    (trans (∙-congˡ (trans (sym (assoc (b ⁻¹) (c ⁻¹) d)) (trans (∙-congʳ (comm (b ⁻¹) (c ⁻¹))) (trans (assoc (c ⁻¹) (b ⁻¹) d) (∙-congˡ (comm (b ⁻¹) d))))))
    (sym (assoc a (c ⁻¹) (d ∙ b ⁻¹)))))

  -- x ≈ y ∙ (x ∙ y⁻¹)
  split : ∀ x y → x ≈ y ∙ (x ∙ y ⁻¹)
  split x y = sym (trans (∙-congˡ (comm x (y ⁻¹))) (trans (sym (assoc y (y ⁻¹) x)) (trans (∙-congʳ (inverseʳ y)) (identityˡ x))))

  -- ∂(f ∙ g⁻¹) ≈ ∂f ∙ (∂g)⁻¹
  ∂-sub : ∀ {n} (f g : Chain n) V → ∂ (λ W → f W ∙ g W ⁻¹) V ≈ ∂ f V ∙ ∂ g V ⁻¹
  ∂-sub f g V = trans (∂-add f (λ W → g W ⁻¹) V) (∙-congˡ (∂-inverse g V))

module _ {p : Level} (D : Subgroup p) {q n} (X : Subgroup q) (As : Fin (suc n) → Subgroup q)
         (D⊆X : ∀ {x} → member D x → member X x) (D⊆A : ∀ i {x} → member D x → member (As i) x)
         {z ℓz} (Z : AbelianGroup z ℓz)
         (h : HI.HomologyIs G X As (AbelianGroup.setoid Z) (AbelianGroup.ε Z))
         (λ-∙ : ∀ f g → AbelianGroup._≈_ Z (HI.HomologyIs.λ′ h (λ V → f V ∙ g V))
                                           (AbelianGroup._∙_ Z (HI.HomologyIs.λ′ h f) (HI.HomologyIs.λ′ h g))) where
  private
    module Zg = AbelianGroup Z
    module H = HI.HomologyIs h
    G/D = QG._/_ G D
    Xq = QG.sub/ G D X D⊆X
    Asq : Fin (suc n) → DC.Subgroup G/D (p ⊔ q)
    Asq i = QG.sub/ G D (As i) (D⊆A i)
    _≈D_ = QG._≈D_ G D

    ∂≡ : ∀ {m} (f : Chain m) V → DC.∂ G/D f V P.≡ ∂ f V
    ∂≡ f [] = P.refl
    ∂≡ f (false ∷ V) = P.cong (f (true ∷ V) ∙_) (∂≡ (λ W → f (false ∷ W)) V)
    ∂≡ f (true ∷ V) = P.cong _⁻¹ (∂≡ (λ W → f (true ∷ W)) V)

    Dch : Chain (suc n) → Set p
    Dch k = ∀ V → member D (k V)

    D-in : ∀ {k} → Dch k → Chain-in X As k
    D-in d V = D⊆X (d V) , λ i _ → D⊆A i (d V)

    D-in-D : ∀ {k} → Dch k → Chain-in D (λ _ → D) k
    D-in-D d V = d V , λ _ _ → d V

    ∂-in : ∀ {k} → Chain-in X As k → Chain-in X As (∂ k)
    ∂-in m V = closed X _ (λ U → proj₁ (m U)) V , supported As _ (λ U → proj₂ (m U)) V

    ∙-in : ∀ {f g} → Chain-in X As f → Chain-in X As g → Chain-in X As (λ V → f V ∙ g V)
    ∙-in a b V = ∙-closed X (proj₁ (a V)) (proj₁ (b V)) , λ i e → ∙-closed (As i) (proj₂ (a V) i e) (proj₂ (b V) i e)

    inv-in : ∀ {f} → Chain-in X As f → Chain-in X As (λ V → f V ⁻¹)
    inv-in a V = ⁻¹-closed X (proj₁ (a V)) , λ i e → ⁻¹-closed (As i) (proj₂ (a V) i e)

    -- Boundaries of D-chains have class 0, so adding them does not change the class.
    bd0 : ∀ {k} → Dch k → H.λ′ (∂ k) Zg.≈ Zg.ε
    bd0 {k} d = H.bd→0 (∂ k) (∂-in (D-in d)) (square-zero k) k (D-in d) (λ V → refl)

    shift : ∀ F {k} → Dch k → H.λ′ (λ V → F V ∙ ∂ k V) Zg.≈ H.λ′ F
    shift F d = Zg.trans (λ-∙ F _) (Zg.trans (Zg.∙-congˡ (bd0 d)) (Zg.identityʳ _))

    -- A D-valued genuine cycle is the boundary of a D-chain.
    D-bd : ∀ {e} → Dch e → Cycle e → Σ[ k ∈ Chain (suc n) ] (Dch k × ∂ k ≋ e)
    D-bd {e} d c = let r = D-acyclic D e (D-in-D d) c in proj₁ r , (λ V → proj₁ (proj₁ (proj₂ r) V)) , proj₂ (proj₂ r)

    in←q : ∀ {f} → CT.Chain-in G/D Xq Asq f → Chain-in X As f
    in←q m V = Level.lower (proj₁ (m V)) , λ i e → Level.lower (proj₂ (m V) i e)

    in→q : ∀ {f} → Chain-in X As f → CT.Chain-in G/D Xq Asq f
    in→q m V = Level.lift (proj₁ (m V)) , λ i e → Level.lift (proj₂ (m V) i e)

    -- x ≈D y as membership of y ∙ x⁻¹ and of x ∙ y⁻¹.
    inD : ∀ {x y} → x ≈D y → member D (x ∙ y ⁻¹)
    inD d = d

    ∂q→D : ∀ {f : Chain (suc n)} → DA.Cycle G/D f → ∀ V → member D (∂ f V)
    ∂q→D {f} c V = resp D (trans (∙-congˡ ε⁻¹≈ε) (identityʳ _)) (P.subst (λ t → t ≈D ε) (∂≡ f V) (c V))

    -- Correction of a quotient cycle to a genuine cycle.
    corr : ∀ f → DA.Cycle G/D f → Σ[ g ∈ Chain (suc n) ] (Dch g × ∂ g ≋ ∂ f)
    corr f c = D-bd (∂q→D c) (square-zero f)

    fix : ∀ f c → Chain (suc n)
    fix f c V = f V ∙ proj₁ (corr f c) V ⁻¹

    fix-in : ∀ f m c → Chain-in X As (fix f c)
    fix-in f m c = ∙-in (in←q m) (inv-in (D-in (proj₁ (proj₂ (corr f c)))))

    fix-cyc : ∀ f c → Cycle (fix f c)
    fix-cyc f c V = trans (∂-sub f (proj₁ (corr f c)) V) (trans (∙-congˡ (⁻¹-cong (proj₂ (proj₂ (corr f c)) V))) (inverseʳ _))

    -- fix f differs from f by a D-value.
    fix≈D : ∀ f c V → member D (fix f c V ∙ f V ⁻¹)
    fix≈D f c V = resp D (trans (sym (identityˡ _)) (trans (∙-congʳ (sym (inverseʳ (f V)))) (trans (assoc _ _ _)
                    (trans (∙-congˡ (comm _ _)) (sym (assoc _ _ _))))))
                  (⁻¹-closed D (proj₁ (proj₂ (corr f c)) V))

    module Q = AbelianGroup G/D

    to-q : ∀ {f g : Chain (suc n)} → (∀ V → ∂ f V ≈D g V) → ∀ V → DC.∂ G/D f V ≈D g V
    to-q {f} e V = P.subst (λ t → t ≈D _) (P.sym (∂≡ f V)) (e V)

    from-q : ∀ {f g : Chain (suc n)} → (∀ V → DC.∂ G/D f V ≈D g V) → ∀ V → ∂ f V ≈D g V
    from-q {f} e V = P.subst (λ t → t ≈D _) (∂≡ f V) (e V)

    dcyc : ∀ {F F′ : Chain (suc n)} → Cycle F → Cycle F′ → Cycle (λ V → F V ∙ F′ V ⁻¹)
    dcyc {F} {F′} c c′ V = trans (∂-sub F F′ V) (trans (∙-cong (c V) (⁻¹-cong (c′ V))) (trans (∙-congˡ ε⁻¹≈ε) (identityʳ ε)))

  descend : HomologyOnCycles G/D Xq Asq Z
  descend = record
    { cls = λ f m c → H.λ′ (fix f c)
    ; cls-cong = λ {f} {f′} m c m′ c′ e →
        let F = fix f c ; F′ = fix f′ c′
            d : Dch (λ V → F V ∙ F′ V ⁻¹)
            d V = resp D (sym (regroup (f V) (proj₁ (corr f c) V) (f′ V) (proj₁ (corr f′ c′) V)))
                    (∙-closed D (e V) (∙-closed D (proj₁ (proj₂ (corr f′ c′)) V) (⁻¹-closed D (proj₁ (proj₂ (corr f c)) V))))
            kk = D-bd d (dcyc (fix-cyc f c) (fix-cyc f′ c′))
        in Zg.trans (H.λ-cong (λ V → trans (split (F V) (F′ V)) (∙-congˡ (sym (proj₂ (proj₂ kk) V)))))
                    (shift F′ (proj₁ (proj₂ kk)))
    ; bd→0 = λ f m c b bm e →
        let F = fix f c
            e′ = from-q e
            d : Dch (λ V → F V ∙ ∂ b V ⁻¹)
            d V = resp D (trans (sym (assoc _ _ _)) (∙-congʳ (trans (assoc _ _ _) (trans (∙-congˡ (inverseˡ (f V))) (identityʳ _)))))
                    (∙-closed D (fix≈D f c V) (Q.sym (e′ V)))
            kk = D-bd d (dcyc (fix-cyc f c) (square-zero b))
        in H.bd→0 F (fix-in f m c) (fix-cyc f c) (λ V → b V ∙ proj₁ kk V) (∙-in (in←q bm) (D-in (proj₁ (proj₂ kk))))
             (λ V → trans (∂-add b (proj₁ kk) V) (trans (∙-congˡ (proj₂ (proj₂ kk) V)) (sym (split (F V) (∂ b V)))))
    ; 0→bd = λ f m c z →
        let r = H.0→bd (fix f c) (fix-in f m c) (fix-cyc f c) z in
        proj₁ r , in→q (proj₁ (proj₂ r)) ,
        to-q (λ V → Q.trans (QG.lift G D (proj₂ (proj₂ r) V)) (fix≈D f c V))
    ; onto = λ x →
        let o = H.onto x
            F = proj₁ o
            m = proj₁ (proj₂ o)
            c = proj₁ (proj₂ (proj₂ o))
            cq : DA.Cycle G/D F
            cq = to-q (λ V → QG.lift G D (c V))
            g = corr F cq
            gc : Cycle (proj₁ g)
            gc V = trans (proj₂ (proj₂ g) V) (c V)
            kk = D-bd (proj₁ (proj₂ g)) gc
            k⁻ : Dch (λ V → proj₁ kk V ⁻¹)
            k⁻ V = ⁻¹-closed D (proj₁ (proj₂ kk) V)
        in F , in→q m , cq ,
           Zg.trans (H.λ-cong (λ V → ∙-congˡ (sym (trans (∂-inverse (proj₁ kk) V) (⁻¹-cong (proj₂ (proj₂ kk) V))))))
                    (Zg.trans (shift F k⁻) (proj₂ (proj₂ (proj₂ o)))) }

{-# OPTIONS --safe --without-K #-}

-- Tabloid expansion of the polytabloid (James, LNM 682, Lemma 8.3 and the independence
-- half of Theorem 8.4).
--
-- For a column-standard tableau t the polytabloid is e_t = Σ_{c ∈ C_t} sgn c · {c t}.
-- The identity contributes {t} with coefficient 1.  A column-group element c ≠ id acts on
-- the entries by a column-preserving injective σ ≠ id, and {c t} has entry-to-row map
-- row ∘ σ, which `Arithmetic.TabloidDominanceGeneral.key-lemma-general` shows lies strictly
-- below row in the dominance order.  Hence e_t = b_t + (strictly dominated tabloids), the
-- hypothesis of `Arithmetic.TabloidTriangular.triangular-from-expansion`, and polytabloids
-- of column-standard tableaux, taken along a strictly decreasing list of indices, are
-- independent as soon as the tabloid vectors b are.
--
-- Data (all abstract, so the module applies to any model of the column group and of
-- tabloid vectors):
--   S         indices (tableaux), with `rows s : Tabloid ℓ n` and `cols s : Fin n → ℕ`;
--   G, idG    the column-group elements, with sign `sgn`;
--   cg s      the non-identity elements of C_s;
--   τ c s     the tableau c s;   σ c s  the entry permutation with rows (τ c s) = rows s ∘ σ.
-- The polytabloid is *defined* by e s = Σ over idG ∷ cg s, so the coefficient of {s} is
-- exactly 1 and no cancellation argument is needed.

module Arithmetic.TabloidExpansion where

open import Arithmetic.StraighteningTermination using (ZModule; Comb; ⟦_⟧)
open import Arithmetic.TabloidDominance
open import Arithmetic.TabloidDominanceGeneral using (key-lemma-general)
open import Arithmetic.TabloidTriangular
open import Arithmetic.TriangularIndependence
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ) renaming (+_ to pos)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong; sym)

module _ (M : ZModule) {S : Set} {ℓ n : ℕ}
         (rows : S → Tabloid ℓ n) (cols : S → Fin n → ℕ)
         (_≟_ : DecidableEquality S) (b : S → ZModule.V M)
         {G : Set} (idG : G) (sgn : G → ℤ) (τ : G → S → S) (cg : S → List G)
         (σ : G → S → Fin n → Fin n) where
  open ZModule M

  -- the polytabloid: the identity term, then the non-identity column-group terms
  polytabloid : S → V
  polytabloid s = ⟦ M ⟧ b ((sgn idG , τ idG s) ∷ map (λ c → sgn c , τ c s) (cg s))

  module _ (sgn-id : sgn idG ≡ pos 1) (τ-id : ∀ s → τ idG s ≡ s) where

    -- the expansion required by `triangular-from-expansion`, with leading coefficient 1
    polytabloid-expansion : ∀ s →
      polytabloid s ≡ ⟦ M ⟧ b ((pos 1 , s) ∷ map (λ c → sgn c , τ c s) (cg s))
    polytabloid-expansion s = cong (λ p → ⟦ M ⟧ b (p ∷ map (λ c → sgn c , τ c s) (cg s)))
      (cong₂′ sgn-id (τ-id s))
      where cong₂′ : ∀ {a a' : ℤ} {x x' : S} → a ≡ a' → x ≡ x' → (a , x) ≡ (a' , x')
            cong₂′ refl refl = refl

  -- Lemma 8.3 for the terms of the polytabloid: c ≠ id gives a strictly dominated tabloid.
  module _ (colstd : ∀ s → ColumnStandard (rows s) (cols s) )
           (σ-rows : ∀ c s x → rows (τ c s) x ≡ rows s (σ c s x))
           (σ-inj : ∀ c s → Injective (σ c s))
           (σ-cols : ∀ c s → ColumnPreserving (rows s) (cols s) (σ c s))
           (σ-moves : ∀ s → All (λ c → ∃ λ x → σ c s x ≢ x) (cg s))
           where

    below-from-key-lemma : ∀ s → All (λ c → rows (τ c s) ◁ rows s) (cg s)
    below-from-key-lemma s = All.map step (σ-moves s)
      where
        step : ∀ {c} → (∃ λ x → σ c s x ≢ x) → rows (τ c s) ◁ rows s
        step {c} mv = ◁-cong (λ x → sym (σ-rows c s x)) (λ x → refl)
          (key-lemma-general (rows s) (cols s) (colstd s) (σ c s) (σ-inj c s) (σ-cols c s) mv)

    -- Triangularity of the polytabloids of column-standard tableaux.
    polytabloid-triangular :
      (sgn-id : sgn idG ≡ pos 1) (τ-id : ∀ s → τ idG s ≡ s) →
      Triangular M (λ s' s → rows s' ◁ rows s) ◁-trans ◁-irrefl _≟_ b polytabloid
    polytabloid-triangular sgn-id τ-id =
      triangular-from-expansion M rows _≟_ b polytabloid sgn τ cg
        (polytabloid-expansion sgn-id τ-id) below-from-key-lemma

    -- Independence of column-standard polytabloids (James Thm 8.4, independence part),
    -- given independence of the tabloid vectors.
    independent-colstd-polytabloids :
      (sgn-id : sgn idG ≡ pos 1) (τ-id : ∀ s → τ idG s ≡ s) →
      Independent M (λ s' s → rows s' ◁ rows s) ◁-trans ◁-irrefl _≟_ b polytabloid →
      (∀ x → pos 0 ∙ x ≡ 0v) →
      ∀ l → Desc M (λ s' s → rows s' ◁ rows s) ◁-trans ◁-irrefl _≟_ b polytabloid l →
      ⟦ M ⟧ polytabloid l ≡ 0v →
      Zeros M (λ s' s → rows s' ◁ rows s) ◁-trans ◁-irrefl _≟_ b polytabloid l
    independent-colstd-polytabloids sgn-id τ-id indep ∙0 =
      independent-polytabloids M rows _≟_ b polytabloid sgn τ cg indep
        (polytabloid-expansion sgn-id τ-id) below-from-key-lemma ∙0

{-# OPTIONS --safe --without-K #-}

-- Irreducibility of a span under rank-one maps with an invertible Gram matrix.
--
-- Setting.  M is a module over a commutative ring R with a symmetric bilinear
-- form ⟨_,_⟩ (`Algebra.RankOneProjector.SymmetricForm`).  A family v₁,…,v_m of
-- vectors has Gram matrix G(t,u) = ⟨v_t,v_u⟩ and rank-one maps
-- κ_t(x) = ⟨v_t,x⟩ v_t.  A predicate W on M is *κ-invariant* if it is closed
-- under scalar multiples, under every κ_t and under equality of vectors.
--
-- Results.
--  * `coefficients-vanish`: if det G is invertible in R and Σ_s c_s v_s pairs
--    to zero with every v_t, then all c_s vanish.  (Left adjugate identity:
--    det G · c = adj G · G · c = 0.)  So the form is nondegenerate on the span.
--  * `reach-step`: if R has inverses for nonzero scalars, W is κ-invariant,
--    v_t ∈ W and G(u,t) ≠ 0, then v_u ∈ W, because κ_u v_t = G(u,t) v_u.
--  * `irreducible`: assume in addition that the graph on {1..m} with edges
--    G(t,u) ≠ 0 is connected.  If W is κ-invariant and contains a vector
--    x = Σ c_s v_s with some c_j ≠ 0, then W contains every v_u.
--    The existence of a t with ⟨v_t,x⟩ ≠ 0 uses decidable equality in R.
--  * `irreducible-char0`: the same when R has characteristic 0 (n·1 ≠ 0 for
--    n > 0) and det G is the image of a positive integer.
--
-- Connectivity cannot be dropped: for orthonormal v_t (G = I, det G = 1) the
-- span of v₁ is κ-invariant and proper.  For the Specht vectors of a
-- rectangular shape the connectivity of G must be supplied by the client.
--
-- No complex numbers, Schur–Weyl duality or Burnside theorem is used.  Source
-- context: Chen–Yuan, arXiv:2611.28474v2, irreducibility of the Specht module
-- (theorem numbers not checked here); the argument is the elementary
-- rank-one one: a nonzero invariant subspace contains some v_t.

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (Module)

module Algebra.RankOneIrreducible
  {r ℓr m ℓm} {R : CommutativeRing r ℓr} (M : Module R m ℓm) where

open import Level using (Level; _⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary using (Decidable)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open CommutativeRing R hiding (zero) renaming (Carrier to S)
open Module M renaming (Carrierᴹ to V)
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring R) using (_×_)
open import Algebra.RankOneProjector M using (SymmetricForm; κ; κ-compose)
open import Matrix.Base (CommutativeRing.semiring R)
  using (Matrix; _·_; I; ·-assoc; ·-cong; _≋_; ≋-trans; ≋-sym; sum; sum-cong-≋; ·-identityˡ; ≋-refl; sum-zero)
open import Matrix.Determinant R using (det)
open import Matrix.Adjugate R using (adj)
open import Matrix.GramProjector R using (_⋆_; ·-⋆ʳ; ⋆-cong; left-adjugate; Cancel)

private module Eq  = SetoidReasoning setoid
private module EqM = SetoidReasoning ≈ᴹ-setoid

-- Linear combination Σ c_s w_s.
comb : ∀ {n} → (Fin n → S) → (Fin n → V) → V
comb {ℕ.zero}  c w = 0ᴹ
comb {ℕ.suc n} c w = c zero *ₗ w zero +ᴹ comb (λ s → c (suc s)) (λ s → w (suc s))

-- Characteristic 0: positive integers are nonzero.
Char0 : Set ℓr
Char0 = ∀ n → ¬ (ℕ.suc n × 1#) ≈ 0#

-- Every nonzero scalar has an inverse.
NonzeroUnit : Set (r ⊔ ℓr)
NonzeroUnit = ∀ {x} → ¬ x ≈ 0# → ∃ λ y → y * x ≈ 1#

module _ (B : SymmetricForm) where
  open SymmetricForm B

  -- A κ-invariant predicate: scalar multiples, rank-one images and equality.
  record Invariant {ℓw} {n : ℕ} (v : Fin n → V) (W : V → Set ℓw) : Set (m ⊔ ℓm ⊔ r ⊔ ℓr ⊔ ℓw) where
    field
      resp   : ∀ {x y} → x ≈ᴹ y → W x → W y
      scaled : ∀ s {x} → W x → W (s *ₗ x)
      κ-inv  : ∀ t {x} → W x → W (κ B (v t) x)

  ⟨_,0⟩ : ∀ y → ⟨ y , 0ᴹ ⟩ ≈ 0#
  ⟨ y ,0⟩ = Eq.begin
    ⟨ y , 0ᴹ ⟩        Eq.≈⟨ cong₂ (≈ᴹ-sym (*ₗ-zeroˡ 0ᴹ)) ⟩
    ⟨ y , 0# *ₗ 0ᴹ ⟩  Eq.≈⟨ scale₂ y 0# 0ᴹ ⟩
    0# * ⟨ y , 0ᴹ ⟩   Eq.≈⟨ zeroˡ _ ⟩
    0#                Eq.∎

  -- ⟨y, Σ c_s w_s⟩ = Σ c_s ⟨y,w_s⟩.
  pair-comb : ∀ {n} y (c : Fin n → S) (w : Fin n → V) →
              ⟨ y , comb c w ⟩ ≈ sum (λ s → c s * ⟨ y , w s ⟩)
  pair-comb {ℕ.zero}  y c w = ⟨ y ,0⟩
  pair-comb {ℕ.suc n} y c w = Eq.begin
    ⟨ y , c zero *ₗ w zero +ᴹ comb (λ s → c (suc s)) (λ s → w (suc s)) ⟩                     Eq.≈⟨ add₂ y (c zero *ₗ w zero) (comb (λ s → c (suc s)) (λ s → w (suc s))) ⟩
    ⟨ y , c zero *ₗ w zero ⟩ + ⟨ y , comb (λ s → c (suc s)) (λ s → w (suc s)) ⟩              Eq.≈⟨ +-cong (scale₂ y (c zero) (w zero)) (pair-comb y (λ s → c (suc s)) (λ s → w (suc s))) ⟩
    c zero * ⟨ y , w zero ⟩ + sum (λ s → c (suc s) * ⟨ y , w (suc s) ⟩) Eq.∎

  module _ {n : ℕ} (v : Fin n → V) where

    G : Matrix n n
    G t u = ⟨ v t , v u ⟩

    -- Nondegeneracy of the form on the span when det G is a unit.
    coefficients-vanish : (s : S) → s * det G ≈ 1# → (c : Fin n → S) →
      (∀ t → ⟨ v t , comb c v ⟩ ≈ 0#) → ∀ j → c j ≈ 0#
    coefficients-vanish s inv c pair0 j = Eq.begin
      c j                         Eq.≈⟨ sym (*-identityˡ _) ⟩
      1# * c j                    Eq.≈⟨ *-congʳ (sym inv) ⟩
      (s * det G) * c j           Eq.≈⟨ *-assoc _ _ _ ⟩
      s * (det G * c j)           Eq.≈⟨ *-congˡ dc ⟩
      s * 0#                      Eq.≈⟨ zeroʳ _ ⟩
      0#                          Eq.∎
      where
      can : Cancel (det G)
      can {x} {y} e = Eq.begin
        x                 Eq.≈⟨ sym (*-identityˡ _) ⟩
        1# * x            Eq.≈⟨ *-congʳ (sym (trans (*-comm (det G) s) inv)) ⟩
        (det G * s) * x   Eq.≈⟨ *-assoc _ _ _ ⟩
        det G * (s * x)   Eq.≈⟨ *-congˡ (*-comm s x) ⟩
        det G * (x * s)   Eq.≈⟨ sym (*-assoc _ _ _) ⟩
        (det G * x) * s   Eq.≈⟨ *-congʳ e ⟩
        (det G * y) * s   Eq.≈⟨ *-assoc _ _ _ ⟩
        det G * (y * s)   Eq.≈⟨ *-congˡ (*-comm y s) ⟩
        det G * (s * y)   Eq.≈⟨ sym (*-assoc _ _ _) ⟩
        (det G * s) * y   Eq.≈⟨ *-congʳ (trans (*-comm (det G) s) inv) ⟩
        1# * y            Eq.≈⟨ *-identityˡ _ ⟩
        y                 Eq.∎
      C : Matrix n 1
      C i _ = c i
      GC0 : ∀ t → (G · C) t zero ≈ 0#
      GC0 t = Eq.begin
        sum (λ l → G t l * c l)   Eq.≈⟨ sum-cong-≋ {n} (λ l → *-comm (G t l) (c l)) ⟩
        sum (λ l → c l * ⟨ v t , v l ⟩) Eq.≈⟨ sym (pair-comb (v t) c v) ⟩
        ⟨ v t , comb c v ⟩        Eq.≈⟨ pair0 t ⟩
        0#                        Eq.∎
      dc : det G * c j ≈ 0#
      dc = Eq.begin
        det G * c j                         Eq.≈⟨ *-congˡ (sym (·-identityˡ C j zero)) ⟩
        det G * (I · C) j zero              Eq.≈⟨ ≋-sym (·-⋆ʳ (det G) I C) j zero ⟩
        ((det G ⋆ I) · C) j zero            Eq.≈⟨ ≋-sym (·-cong {A = adj G · G} {A′ = det G ⋆ I} {B = C} {B′ = C} (left-adjugate G can) ≋-refl) j zero ⟩
        ((adj G · G) · C) j zero            Eq.≈⟨ ·-assoc (adj G) G C j zero ⟩
        (adj G · (G · C)) j zero            Eq.≈⟨ sum-cong-≋ {n} {λ l → adj G j l * (G · C) l zero} {λ _ → 0#} (λ l → trans (*-congˡ (GC0 l)) (zeroʳ _)) ⟩
        sum {n} (λ _ → 0#)                  Eq.≈⟨ sum-zero n ⟩
        0#                                  Eq.∎

    -- Edges of the nonvanishing graph of G, and its connectedness.
    Edge : Fin n → Fin n → Set ℓr
    Edge a b = ¬ G b a ≈ 0#

    Connected : Set ℓr
    Connected = ∀ t u → Star Edge t u

    module _ {ℓw} (U : NonzeroUnit) {W : V → Set ℓw} (inv : Invariant v W) where
      open Invariant inv

      -- v_t ∈ W and G(u,t) ≠ 0 give v_u ∈ W, as κ_u v_t = G(u,t) v_u.
      reach-step : ∀ {t u} → W (v t) → Edge t u → W (v u)
      reach-step {t} {u} wt ne with U ne
      ... | y , y*g≈1 = resp (EqM.begin
          y *ₗ κ B (v u) (v t)     EqM.≈⟨ ≈ᴹ-refl ⟩
          y *ₗ (G u t *ₗ v u)      EqM.≈⟨ ≈ᴹ-sym (*ₗ-assoc y (G u t) (v u)) ⟩
          (y * G u t) *ₗ v u       EqM.≈⟨ *ₗ-congʳ y*g≈1 ⟩
          1# *ₗ v u                EqM.≈⟨ *ₗ-identityˡ _ ⟩
          v u                      EqM.∎) (scaled y (κ-inv u wt))

      reach : ∀ {t u} → Star Edge t u → W (v t) → W (v u)
      reach ε        w = w
      reach (e ◅ es) w = reach es (reach-step w e)

      -- A pairing ⟨v_t,x⟩ ≠ 0 with some x ∈ W puts v_t in W.
      pivot : ∀ {x t} → W x → ¬ ⟨ v t , x ⟩ ≈ 0# → W (v t)
      pivot {x} {t} wx ne with U ne
      ... | y , y*p≈1 = resp (EqM.begin
          y *ₗ (⟨ v t , x ⟩ *ₗ v t)   EqM.≈⟨ ≈ᴹ-sym (*ₗ-assoc y ⟨ v t , x ⟩ (v t)) ⟩
          (y * ⟨ v t , x ⟩) *ₗ v t    EqM.≈⟨ *ₗ-congʳ y*p≈1 ⟩
          1# *ₗ v t                   EqM.≈⟨ *ₗ-identityˡ _ ⟩
          v t                         EqM.∎) (scaled y (κ-inv t wx))

      -- Core theorem: an invariant W that contains Σ c_s v_s with a pairing
      -- ⟨v_t, Σ c_s v_s⟩ ≠ 0 contains the whole family, if G is connected.
      irreducible-pivot : Connected → ∀ {x t} → W x → ¬ ⟨ v t , x ⟩ ≈ 0# → ∀ u → W (v u)
      irreducible-pivot conn wx ne u = reach (conn _ u) (pivot wx ne)

      -- With det G a unit and decidable equality, a nonzero combination suffices.
      irreducible : Decidable _≈_ → (s : S) → s * det G ≈ 1# → Connected →
        ∀ (c : Fin n → S) {j} → ¬ c j ≈ 0# → W (comb c v) → ∀ u → W (v u)
      irreducible _≟_ s sd conn c {j} cj≠0 wx u with any? (λ t → ¬? (⟨ v t , comb c v ⟩ ≟ 0#))
      ... | yes (t , ne) = irreducible-pivot conn wx ne u
      ... | no none = ⊥-elim (cj≠0 (coefficients-vanish s sd c (λ t → dec-zero t) j))
        where dec-zero : ∀ t → ⟨ v t , comb c v ⟩ ≈ 0#
              dec-zero t with ⟨ v t , comb c v ⟩ ≟ 0#
              ... | yes p = p
              ... | no q = ⊥-elim (none (t , q))

      -- Characteristic 0 and det G the image of a positive integer k+1:
      -- det G is a unit, so no hypothesis on det G remains.
      irreducible-char0 : Decidable _≈_ → Char0 → ∀ {k} → det G ≈ (ℕ.suc k × 1#) → Connected →
        ∀ (c : Fin n → S) {j} → ¬ c j ≈ 0# → W (comb c v) → ∀ u → W (v u)
      irreducible-char0 dec ch {k} hdet conn c cj≠0 wx u with U {det G} (λ z → ch k (trans (sym hdet) z))
      ... | s , s*d≈1 = irreducible dec s s*d≈1 conn c cj≠0 wx u

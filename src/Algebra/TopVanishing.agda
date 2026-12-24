{-# OPTIONS --safe --without-K #-}
-- Vanishing of the arrangement homology in degree −(n−1) when ⋂ᵢ Aᵢ = 0 (n ≥ 2).
--
-- `top-vanish`: an arrangement cycle (values in ⋂_{i∈U} Aᵢ, `Within`) supported on the subsets of size n−1
-- is zero, provided the only common element of all Aᵢ is ε. Since C^{−n} = ⋂ Aᵢ = 0, this is H^{−(n−1)} = 0.
-- Proof: let x be the value at {1,…,n−1}. The cycle equation at {1,…,n−1} ∖ {1} gives
-- c({0,…}) ∙ (±x) = ε with c({0,…}) ∈ A₀ (`punch-member`), so x ∈ A₀ and hence x ∈ ⋂ Aᵢ, x = ε.
-- Then the part without 0 vanishes, and the cycle equation forces the part with 0 to vanish.
-- With ⋂ Aᵢ ≠ 0 one first quotients by the intersection (report Lemma 1.4, not formalized here).
-- Exact source citation still to be added; the intersection complex is the one of [Maszczyk, §2.1](https://arxiv.org/abs/0811.3997).
open import Algebra.Bundles using (AbelianGroup)
module Algebra.TopVanishing {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (⁻¹-involutive; ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset public using () renaming (∣_∣ to size)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Data.Vec.Properties as VP
import Data.Bool.Properties as B
import Relation.Binary.PropositionalEquality as P

-- `size` is ∣_∣ of `Data.Fin.Subset`: the number of entries `true`.

full : ∀ n → Vec Bool n
full zero = []
full (suc n) = true ∷ full n

-- full with the j-th entry removed.
punch : ∀ {n} → Fin n → Vec Bool n
punch {suc n} zero = false ∷ full n
punch {suc n} (suc j) = true ∷ punch j

private
  size≤ : ∀ {n} (V : Vec Bool n) → size V ≤ n
  size≤ [] = z≤n
  size≤ (false ∷ V) = NP.m≤n⇒m≤1+n (size≤ V)
  size≤ (true ∷ V) = s≤s (size≤ V)

  size-full : ∀ {n} (V : Vec Bool n) → size V P.≡ n → V P.≡ full n
  size-full [] _ = P.refl
  size-full {suc n} (false ∷ V) e = ⊥-elim (NP.<⇒≱ (NP.≤-<-trans (P.subst (_≤ n) P.refl (size≤ V)) (NP.n<1+n n)) (NP.≤-reflexive (P.sym e)))
  size-full (true ∷ V) e = P.cong (true ∷_) (size-full V (NP.suc-injective e))

  ∷-injʳ : ∀ {n} {b} {V W : Vec Bool n} → (b ∷ V) P.≡ (b ∷ W) → V P.≡ W
  ∷-injʳ = P.cong tail
    where open import Data.Vec.Base using (tail)

  -- A chain supported only at `full` sends its full value, up to sign, to every punched set.
  punch-member : ∀ {p m} (S : Subgroup p) (g : Chain m) → (∀ W → ¬ W P.≡ full m → g W ≈ ε) →
    ∀ j → member S (∂ g (punch j)) → member S (g (full m))
  punch-member {m = suc m} S g supp zero s =
    resp S (trans (∙-congˡ (trans (∂-cong (λ W → supp (false ∷ W) (λ ())) (full m)) (∂-zero (full m)))) (identityʳ _)) s
  punch-member {m = suc m} S g supp (suc j) s =
    punch-member S (λ W → g (true ∷ W)) (λ W ne → supp (true ∷ W) (λ e → ne (∷-injʳ e))) j
      (resp S (⁻¹-involutive _) (⁻¹-closed S s))

top-vanish : ∀ {p k} (As : Fin (suc (suc k)) → Subgroup p) →
  (∀ x → (∀ i → member (As i) x) → x ≈ ε) →
  ∀ (f : Chain (suc (suc k))) → (∀ U → Within As U (f U)) → (∀ U → ¬ size U P.≡ suc k → f U ≈ ε) →
  ∂ f ≋ (λ _ → ε) → f ≋ (λ _ → ε)
top-vanish {k = k} As meet0 f within supp cyc = all
  where
  m = suc k
  ff ft : Chain m
  ff W = f (false ∷ W)
  ft W = f (true ∷ W)
  x = ff (full m)

  ff-supp : ∀ W → ¬ W P.≡ full m → ff W ≈ ε
  ff-supp W ne = supp (false ∷ W) (λ e → ne (size-full W e))

  full-true : ∀ {n} (i : Fin n) → lookup (full n) i P.≡ true
  full-true {suc n} zero = P.refl
  full-true {suc n} (suc i) = full-true i

  -- The cycle equation at false ∷ punch 0: ft(punch 0) ∙ ∂ ff (punch 0) ≈ ε.
  x∈A₀ : member (As zero) x
  x∈A₀ = punch-member (As zero) ff ff-supp zero
    (resp (As zero) (sym (trans (sym (identityˡ (∂ ff (punch zero)))) (trans (∙-congʳ (sym (inverseˡ (ft (punch zero))))) (trans (assoc _ _ _) (trans (∙-congˡ (cyc (false ∷ punch zero))) (identityʳ _))))))
      (⁻¹-closed (As zero) (within (true ∷ punch zero) zero P.refl)))

  x∈all : ∀ i → member (As i) x
  x∈all zero = x∈A₀
  x∈all (suc i) = within (false ∷ full m) (suc i) (full-true i)

  ff0 : ff ≋ (λ _ → ε)
  ff0 W with VP.≡-dec B._≟_ W (full m)
  ... | yes P.refl = meet0 x x∈all
  ... | no ne = ff-supp W ne

  all : f ≋ (λ _ → ε)
  all (false ∷ W) = ff0 W
  all (true ∷ V) = trans (sym (identityʳ _))
    (trans (∙-congˡ (sym (trans (∂-cong ff0 V) (∂-zero V)))) (cyc (false ∷ V)))

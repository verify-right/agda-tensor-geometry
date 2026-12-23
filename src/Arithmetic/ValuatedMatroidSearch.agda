{-# OPTIONS --safe --without-K #-}
-- Local search for a minimum-objective basis.
--
-- Assume an objective f with the simultaneous exchange axiom (`Arithmetic.ValuatedMatroidLocal.Exchange`),
-- decidable `IsBasis`, and a lower bound L ≤ f B on bases. `search` repeatedly replaces the current
-- basis B by B−i+j for a basis B−i+j with f(B−i+j) < f(B). Each step lowers ∣f(B) − L∣, so the loop
-- stops, in at most ∣f(B₀) − L∣ steps, at a basis with no improving exchange. That basis is globally
-- optimal by `local⇒global′`.
-- Each step scans all n² pairs (i, j); no bound better than ∣f(B₀) − L∣ steps is claimed, and
-- no greedy algorithm is implied.
module Arithmetic.ValuatedMatroidSearch where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Empty
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.ValuatedMatroidLocal

-- The gap above the lower bound.
gap : ℤ → ℤ → ℕ
gap L a = ℤ.∣ a ℤ.- L ∣

gap-dec : ∀ L a b → L ℤ.≤ a → a ℤ.< b → gap L a ℕ.< gap L b
gap-dec L a b La a<b = ZP.drop‿+<+ (subst₂ ℤ._<_ (sym (ZP.0≤i⇒+∣i∣≡i (ZP.i≤j⇒0≤j-i La)))
  (sym (ZP.0≤i⇒+∣i∣≡i (ZP.i≤j⇒0≤j-i (ZP.≤-trans La (ZP.<⇒≤ a<b)))))
  (ZP.+-monoˡ-< (ℤ.- L) a<b))
  where subst₂ = E.subst₂

module _ {n : ℕ} {IsBasis : Subset n → Set} {f : Subset n → ℤ} (X : Exchange IsBasis f)
  (isBasis? : ∀ B → Dec (IsBasis B)) (L : ℤ) (bound : ∀ B → IsBasis B → L ℤ.≤ f B) where

  Improving : Subset n → Set
  Improving B = Σ (Fin n) λ i → Σ (Fin n) λ j →
    B i ≡ true × B j ≡ false × IsBasis (swap B i j) × f (swap B i j) ℤ.< f B

  improving? : ∀ B → Dec (Improving B)
  improving? B = any? λ i → any? λ j →
    (B i BP.≟ true) ×? ((B j BP.≟ false) ×? (isBasis? (swap B i j) ×? (f (swap B i j) ZP.<? f B)))

  private
    stuck : ∀ B → ¬ Improving B → Local X B
    stuck B ¬imp i j Bi Bj bb = ZP.≮⇒≥ (λ lt → ¬imp (i , j , Bi , Bj , bb , lt))

  -- Fuel-bounded search; fuel ≥ gap L (f B) suffices.
  search : ∀ fuel B → IsBasis B → gap L (f B) ℕ.≤ fuel → Σ (Subset n) λ B′ → IsBasis B′ × Local X B′ × f B′ ℤ.≤ f B
  search fuel B bB hf = go (improving? B) fuel hf
    where
    go : Dec (Improving B) → ∀ fuel → gap L (f B) ℕ.≤ fuel → Σ (Subset n) λ B′ → IsBasis B′ × Local X B′ × f B′ ℤ.≤ f B
    go (no ¬imp) fuel hf = B , bB , stuck B ¬imp , ZP.≤-refl
    go (yes (i , j , Bi , Bj , bb , lt)) zero hf = ⊥ (NP.n≮0 (NP.<-≤-trans (gap-dec L _ _ (bound _ bb) lt) hf))
      where ⊥ = λ (x : Data.Empty.⊥) → Data.Empty.⊥-elim x
    go (yes (i , j , Bi , Bj , bb , lt)) (suc fuel) hf with search fuel (swap B i j) bb (NP.<⇒≤pred (NP.<-≤-trans (gap-dec L _ _ (bound _ bb) lt) hf))
    ... | B′ , b′ , l′ , le = B′ , b′ , l′ , ZP.≤-trans le (ZP.<⇒≤ lt)

  -- A minimum basis exists, found by local search from any starting basis.
  optimum : ∀ B → IsBasis B → Σ (Subset n) λ B′ → IsBasis B′ × (∀ C → IsBasis C → f B′ ℤ.≤ f C)
  optimum B bB with search (gap L (f B)) B bB NP.≤-refl
  ... | B′ , b′ , l′ , _ = B′ , b′ , λ C bC → local⇒global′ X B′ C b′ l′ bC

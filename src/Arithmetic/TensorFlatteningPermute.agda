{-# OPTIONS --safe --without-K #-}
-- Leg permutations given by a bijection of positions.
--
-- `Arithmetic.TensorFlatteningRegroup.rk-permute` takes a permutation proof `ds ↭ es`.  Here the legs of
-- ds = tabulate dim are permuted by a bijection σ : Fin k ↔ Fin k of positions, so that the new leg i is the
-- old leg σ i:
--
--   rk cs (push (perm π) T) ≡ rk (pull (perm π) cs) T      for π : tabulate dim ↭ tabulate (dim ∘ σ)   (`rk-bijection`).
--
-- `↭-bijection` builds π by induction on k: remove the image j of position 0 (`↭-punchIn`), and apply the
-- induction hypothesis to the remaining bijection `Data.Fin.Permutation.remove`.
module Arithmetic.TensorFlatteningPermute where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Fin.Base using (Fin; zero; suc; punchIn)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_; insert; remove; insert-remove; insert-punchIn)
open import Data.List.Properties using (tabulate-cong)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
import Relation.Binary.PropositionalEquality as ≡
open import Arithmetic.TensorFlattening
open import Arithmetic.TensorFlatteningRegroup
open import Tensor.Finite QS using (Tensor)

-- Moving the leg j to the front.
↭-punchIn : ∀ {k} (f : Fin (suc k) → ℕ) (j : Fin (suc k)) → tabulate f ↭ f j ∷ tabulate (f ∘ punchIn j)
↭-punchIn f zero = refl
↭-punchIn {suc k} f (suc j) = trans (prep (f zero) (↭-punchIn (f ∘ suc) j)) (swap (f zero) (f (suc j)) refl)

↭-bijection : ∀ {k} (f : Fin k → ℕ) (σ : Permutation′ k) → tabulate f ↭ tabulate (f ∘ (σ ⟨$⟩ʳ_))
↭-bijection {zero} f σ = refl
↭-bijection {suc k} f σ = trans (↭-punchIn f j)
  (subst (f j ∷ tabulate (f ∘ punchIn j) ↭_) eq (prep (f j) (↭-bijection (f ∘ punchIn j) σ′)))
  where
    j = σ ⟨$⟩ʳ zero
    σ′ = remove zero σ
    tail : ∀ i → f (punchIn j (σ′ ⟨$⟩ʳ i)) ≡ f (σ ⟨$⟩ʳ suc i)
    tail i = cong f (sym (≡.trans (sym (insert-remove zero σ (suc i))) (insert-punchIn zero j σ′ i)))
    eq : f j ∷ tabulate (f ∘ punchIn j ∘ (σ′ ⟨$⟩ʳ_)) ≡ tabulate (f ∘ (σ ⟨$⟩ʳ_))
    eq = cong (f j ∷_) (tabulate-cong tail)

-- Permuting the legs of T by a bijection of positions: the cut across cs of the permuted tensor is a cut of T.
rk-bijection : ∀ {k} (dim : Fin k → ℕ) (σ : Permutation′ k) (cs : Sel (tabulate (dim ∘ (σ ⟨$⟩ʳ_))))
  (T : Tensor (tabulate dim)) →
  rk cs (push (perm (↭-bijection dim σ)) T) ≡ rk (pull (perm (↭-bijection dim σ)) cs) T
rk-bijection dim σ = rk-permute (↭-bijection dim σ)

-- A leg of dimension 1 at the front may be a row or a column: the flattening is the same matrix.
-- (A unit leg at another position first moves to the front by `rk-permute`.)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_)
open import Function.Base using (id)
open import Arithmetic.TensorFlatteningReindex using (CutMaps; rk-cut)
open CutMaps

unit-leg-cut : ∀ {ds} (cs : Sel ds) → CutMaps {1 ∷ ds} {1 ∷ ds} id (false , cs) (true , cs)
unit-leg-cut cs = record
  { ρ′ = λ { (_ , r) → r } ; γ′ = λ c → zero , c
  ; ρ = λ r → zero , r ; γ = λ { (_ , c) → c }
  ; ρ′ρ = λ _ → refl ; γ′γ = λ { (zero , c) → refl }
  ; law = λ { (zero , r) c → refl } }

rk-unit-leg : ∀ {ds} (cs : Sel ds) (T : Tensor (1 ∷ ds)) → rk (true , cs) T ≡ rk (false , cs) T
rk-unit-leg cs T = rk-cut (unit-leg-cut cs) T

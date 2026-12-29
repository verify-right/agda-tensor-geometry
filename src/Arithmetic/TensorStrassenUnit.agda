{-# OPTIONS --safe --without-K #-}
-- Pure-tensor decompositions and restriction from the unit tensor ⟨r⟩ = Σ_{s<r} eₛ ⊗ ⋯ ⊗ eₛ.
--
-- Over any commutative semiring and any number of legs:
--   `act-unit`           applying matrices to ⟨r⟩ gives the sum of the pure tensors whose
--                        vectors are the columns of the matrices (`cols`);
--   `restricts-exact`    a decomposition T = Σ_{s<r} (pure tensors) makes T a restriction of ⟨r⟩;
--   `exact-unit`         conversely every restriction of ⟨r⟩ has rank at most r
--                        (`exact-restricts` from Tensor.Rank);
--   `slice-exact`        a tensor of shape a × b × c is a sum of a·b pure tensors (the slices T(u,v,−)).
-- This is the elementary correspondence between tensor rank and restriction from the unit tensor,
-- Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988), §2,
-- https://doi.org/10.1515/crll.1988.384.102.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorStrassenUnit {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Decomposition R
open import Tensor.Restriction R using (Restricts; restricts)
open import Arithmetic.CopyRestriction R using (labels; diagonal; unit)

-- Column s of a family of matrices on the legs of ⟨m⟩, one pure vector per output leg.
cols : ∀ {m es} ds → Maps es (labels m ds) → Fin m → Pure es
cols []       []       s = []
cols (d ∷ ds) (A ∷ As) s = (λ j → A j s) ∷ cols ds As s

private
  value-transform-diag : ∀ {m es} ds (As : Maps es (labels m ds)) (s : Fin m) →
    value (transform As (diagonal ds s)) ≈ᵗ value (cols ds As s)
  value-transform-diag []       []       s tt       = refl
  value-transform-diag {m} (d ∷ ds) (A ∷ As) s (j , js) =
    *-cong (trans (sum-cong-≋ {m} (λ i → *-comm (A j i) (I s i))) (delta-left s (λ i → A j i)))
           (value-transform-diag ds As s js)

-- Maps applied to ⟨m⟩ sum the pure tensors given by their columns.
act-unit : ∀ {m es} ds (As : Maps es (labels m ds)) → act As (unit m ds) ≈ᵗ eval (cols ds As)
act-unit {m} ds As x = trans (sym (act-law As (diagonal ds) x))
  (sum-cong-≋ {m} (λ s → value-transform-diag ds As s x))

-- ⟨r⟩ has the decomposition by the basis vectors.
exact-unit : ∀ r ds → Exact (unit r ds) r
exact-unit r ds = exact (diagonal ds) (λ _ → refl)

-- Maps with prescribed columns.
private
  hd : ∀ {d ds} → Pure (d ∷ ds) → Fin d → Carrier
  hd (u ∷ us) = u

  tl : ∀ {d ds} → Pure (d ∷ ds) → Pure ds
  tl (u ∷ us) = us

  value-nil : (p : Pure []) → value p tt ≈ 1#
  value-nil [] = refl

  value-eta : ∀ {d ds} (p : Pure (d ∷ ds)) j js → value p (j , js) ≈ hd p j * value (tl p) js
  value-eta (u ∷ us) j js = refl

rows : ∀ {r} ds → (Fin r → Pure ds) → Maps ds (labels r ds)
rows []       f = []
rows (d ∷ ds) f = (λ j s → hd (f s) j) ∷ rows ds (λ s → tl (f s))

private
  value-cols-rows : ∀ {r} ds (f : Fin r → Pure ds) s → value (cols ds (rows ds f) s) ≈ᵗ value (f s)
  value-cols-rows []       f s tt       = sym (value-nil (f s))
  value-cols-rows (d ∷ ds) f s (j , js) =
    trans (*-cong refl (value-cols-rows ds (λ s′ → tl (f s′)) s js)) (sym (value-eta (f s) j js))

-- A decomposition into r pure tensors makes T a restriction of ⟨r⟩.
restricts-exact : ∀ {ds r} {T : Tensor ds} → Exact T r → Restricts (unit r ds) T
restricts-exact {ds} {r} {T} (exact f p) = restricts (rows ds f) λ x →
  trans (act-unit ds (rows ds f) x) (trans (sum-cong-≋ {r} (λ s → value-cols-rows ds f s x)) (p x))

-- Slices of an a × b × c tensor: T = Σ_{u,v} e_u ⊗ e_v ⊗ T(u,v,−).
slice : ∀ {a b c} → Tensor (a ∷ b ∷ c ∷ []) → Fin a → Fin b → Pure (a ∷ b ∷ c ∷ [])
slice T u v = (λ i → I i u) ∷ (λ j → I j v) ∷ (λ k → T (u , v , k , tt)) ∷ []

private
  slice-inner : ∀ {a b c} (T : Tensor (a ∷ b ∷ c ∷ [])) i j k u →
    eval (slice T u) (i , j , k , tt) ≈ I i u * T (u , j , k , tt)
  slice-inner {b = b} T i j k u = begin
    sum {b} (λ v → I i u * (I j v * (T (u , v , k , tt) * 1#)))
      ≈⟨ sym (*-distribˡ-sum {b} (I i u) (λ v → I j v * (T (u , v , k , tt) * 1#))) ⟩
    I i u * sum {b} (λ v → I j v * (T (u , v , k , tt) * 1#))
      ≈⟨ *-cong refl (trans (delta-left j (λ v → T (u , v , k , tt) * 1#)) (*-identityʳ _)) ⟩
    I i u * T (u , j , k , tt) ∎

slice-exact : ∀ {a b c} (T : Tensor (a ∷ b ∷ c ∷ [])) → Exact T (a N.* b)
slice-exact {a} {b} {c} T = exact (flatten (slice T)) λ where
  (i , j , k , tt) → begin
    eval (flatten (slice T)) (i , j , k , tt)
      ≈⟨ flatten-law (slice T) (i , j , k , tt) ⟩
    sum {a} (λ u → eval (slice T u) (i , j , k , tt))
      ≈⟨ sum-cong-≋ {a} (slice-inner T i j k) ⟩
    sum {a} (λ u → I i u * T (u , j , k , tt))
      ≈⟨ delta-left i (λ u → T (u , j , k , tt)) ⟩
    T (i , j , k , tt) ∎

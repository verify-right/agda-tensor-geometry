{-# OPTIONS --safe --without-K #-}
-- Width-bucket grouping (followup §1.1, step 2): regrouping a sum over branch sequences by an outer bucket index.
-- For sequences s : Vec (Fin a) n, any bucket map key : Vec (Fin a) n → Fin k (for example the index of the aggregate
-- width vector v(s) in a finite enumeration of the possible widths) and any weight F,
--     Σ_s F s  =  Σ_{v : Fin k} Σ_s [key s = v] · F s                                   (`buckets`).
-- Each sequence lies in exactly one bucket, so no sequence is counted twice and no empty bucket contributes.
-- Combined with `Arithmetic.SelectorCount.count` (selector agreement on a connected graph) and
-- `Arithmetic.PayloadSplit` (payload concatenation), this is the accounting of the grouped expansion.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WidthBuckets {c ℓ} (R : CommutativeSemiring c ℓ) where
open CommutativeSemiring R using (Carrier; _≈_; _*_; refl; sym; trans; semiring)
open import Matrix.Base semiring using (sum; sum-cong-≋; ∑-comm; I; delta-left)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Arithmetic.SelectorCount R using (svec; svec-cong)

svec-sum : ∀ {a k} n (G : Vec (Fin a) n → Fin k → Carrier) →
  svec n (λ s → sum {k} (G s)) ≈ sum {k} (λ v → svec n (λ s → G s v))
svec-sum zero G = refl
svec-sum {a} {k} (suc n) G = trans (sum-cong-≋ {a} (λ x → svec-sum n (λ t → G (x ∷ t))))
  (∑-comm {a} {k} (λ x v → svec n (λ t → G (x ∷ t) v)))

buckets : ∀ {a k} n (key : Vec (Fin a) n → Fin k) (F : Vec (Fin a) n → Carrier) →
  svec n F ≈ sum {k} (λ v → svec n (λ s → I (key s) v * F s))
buckets n key F = trans (svec-cong n (λ s → sym (delta-left (key s) (λ _ → F s))))
  (svec-sum n (λ s v → I (key s) v * F s))

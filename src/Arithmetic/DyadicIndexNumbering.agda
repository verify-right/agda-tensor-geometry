{-# OPTIONS --safe --without-K #-}
-- Numbering the indices of a shape.
--
-- `Tensor.IndexFin` gives `enum : Fin (size ds) → Index ds` and `ix : Index ds → Fin (size ds)` with
-- enum (ix x) = x.  The other composite is the identity as well, so the two are mutually inverse:
-- this is the pair (dec , enc) needed by `Arithmetic.DyadicOneCopyRestriction.one-copy-restriction`.  The
-- size of the shape of a tensor power is the power of the size, size (ds with each leg d ↦ d^j) = (size ds)^j,
-- which is the number of copies R^j of `Arithmetic.DyadicCopyCount`.
module Arithmetic.DyadicIndexNumbering where

open import Data.Nat.Base as ℕ using (ℕ; _^_) renaming (_*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base using (Fin; zero; combine; remQuot)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Index)
open import Tensor.IndexFin

ix-enum : ∀ ds (k : Fin (size ds)) → ix ds (enum ds k) ≡ k
ix-enum []       zero = refl
ix-enum (d ∷ ds) k = trans (cong (combine (proj₁ q)) (ix-enum ds (proj₂ q))) (FP.combine-remQuot {d} (size ds) k)
  where q = remQuot {d} (size ds) k

size-pow : ∀ j ds → size (map (_^ j) ds) ≡ size ds ^ j
size-pow j []       = sym (NP.^-zeroˡ j)
size-pow j (d ∷ ds) = trans (cong (d ^ j ×ₙ_) (size-pow j ds)) (sym (NP.^-distribʳ-* j d (size ds)))

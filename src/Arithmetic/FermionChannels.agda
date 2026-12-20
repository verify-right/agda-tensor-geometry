{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.FermionChannels {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Arithmetic.Crossing R
open import Matrix.Base semiring using (sum; I; delta-left; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Kronecker R using (sum-combine)
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_,_; uncurry)
import Relation.Binary.PropositionalEquality as E

private variable m n r s a b : ℕ

-- Join the summation index to the internal channel, leaving external legs fixed.
pack : (Fin a → Cut m n r) → Cut m n (a ×ₙ r)
pack {a = a} {r = r} F = cut
  (λ i y t → uncurry (λ u → Cut.left (F u) i y) (remQuot {a} r t))
  (λ j z t → uncurry (λ u → Cut.right (F u) j z) (remQuot {a} r t))

unpack : (F : Fin a → Cut m n r) (q : Quad m n) →
         eval (pack F) q ≈ sum (λ u → eval (F u) q)
unpack {a} {m} {n} {r} F ((i , j) , y , z) =
  trans (sum-combine a {r} term) (sum-cong-≋ {a} (λ u → sum-cong-≋ {r} (step u)))
  where
  term : Fin (a ×ₙ r) → Carrier
  term t = Cut.left (pack F) i y t * Cut.right (pack F) j z t
  step : ∀ u v → term (combine u v) ≈ Cut.left (F u) i y v * Cut.right (F u) j z v
  step u v = E.subst (λ p → uncurry (λ w t → Cut.left (F w) i y t * Cut.right (F w) j z t) p ≈
    Cut.left (F u) i y v * Cut.right (F u) j z v) (E.sym (remQuot-combine u v)) refl

-- Only the right factor sees j. It selects the block that the left factor needs.
select : (Fin m → Fin b) → (Fin b → Cut m n r) → Cut m n (b ×ₙ r)
select tag F = pack λ u → cut (Cut.left (F u))
  (λ j z t → Cut.right (F u) j z t * I (tag j) u)

selected : ∀ (tag : Fin m → Fin b) (F : Fin b → Cut m n r) i j y z →
  eval (select tag F) ((i , j) , y , z) ≈ eval (F (tag j)) ((i , j) , y , z)
selected {m} {b} {n} {r} tag F i j y z = trans
  (unpack (λ u → cut (Cut.left (F u)) (λ l w t → Cut.right (F u) l w t * I (tag l) u)) q)
  (trans (sum-cong-≋ {b} step) (delta-left (tag j) (λ u → eval (F u) q)))
  where
  q = (i , j) , y , z
  step : ∀ u → sum (λ t → Cut.left (F u) i y t * (Cut.right (F u) j z t * I (tag j) u))
                 ≈ I (tag j) u * eval (F u) q
  step u = trans (sum-cong-≋ {r} (λ t → trans (sym (*-assoc _ _ _)) (*-comm _ _)))
    (sym (*-distribˡ-sum {r} (I (tag j) u) _))

scale : (Fin m → Carrier) → Cut m n r → Cut m n r
scale w F = cut (λ i y t → w i * Cut.left F i y t) (Cut.right F)

scaled : ∀ (w : Fin m → Carrier) (F : Cut m n r) i j y z →
  eval (scale w F) ((i , j) , y , z) ≈ w i * eval F ((i , j) , y , z)
scaled {r = r} w F i j y z = trans (sum-cong-≋ {r} (λ t → *-assoc _ _ _))
  (sym (*-distribˡ-sum {r} (w i) _))

module Assembly (tag : Fin m → Fin b)
                (F : Fin b → Fin a → Cut m n r)
                (G : Fin b → Fin a → Cut m n s) where
  plus : Cut m n (b ×ₙ (a ×ₙ r))
  plus = select tag (λ u → pack (F u))

  minus : Cut m n (b ×ₙ (a ×ₙ s))
  minus = select tag (λ u → pack (G u))

  coefficient : ∀ i j y z →
    let q = (i , j) , y , z in
    eval plus q + eval minus (rev q) ≈
      sum (λ t → eval (F (tag j) t) q + eval (G (tag j) t) (rev q))
  coefficient i j y z = trans (+-cong
    (trans (selected tag (λ u → pack (F u)) i j y z) (unpack (F (tag j)) ((i , j) , y , z)))
    (trans (selected tag (λ u → pack (G u)) i j z y) (unpack (G (tag j)) ((i , j) , z , y))))
    (sym (∑-distrib-+ {a} _ _))

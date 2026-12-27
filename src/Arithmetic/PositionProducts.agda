{-# OPTIONS --safe --without-K #-}
-- Positions of the surviving legs after deleting a set of legs, and products over them.
--
-- Deleting the legs of a mask L from a shape fs leaves `Unsel fs L`.  A position p of the smaller shape is sent to the position
-- `liftPos L p` of fs; a position i of fs with `maskAt fs L i ≡ false` is sent back by `dropPos`.  Both are defined by recursion
-- on (fs, L), so the identification length (Unsel fs L) = |fs| − |L| is never used as an equality.
-- A family on the positions of fs is built from a family g on the surviving positions and a family h on all positions
-- (`ext L h g`: h on deleted legs, g on surviving ones), and its product splits (`∏-ext`):
--     ∏ (ext L h g) = ∏ g · ∏ (h on the deleted legs).
-- No coefficient ring is involved.
module Arithmetic.PositionProducts where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (*-comm; *-assoc; *-identityʳ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Arithmetic.FinProductPower using (∏)

------------------------------------------------------------------------
-- Positions

liftPos : ∀ {fs} (L : Mask fs) → Fin (length (Unsel fs L)) → Fin (length fs)
liftPos {[]}     _            ()
liftPos {d ∷ fs} (true  , L)  p       = suc (liftPos L p)
liftPos {d ∷ fs} (false , L)  zero    = zero
liftPos {d ∷ fs} (false , L)  (suc p) = suc (liftPos L p)

dropPos : ∀ {fs} (L : Mask fs) (i : Fin (length fs)) → maskAt fs L i ≡ false → Fin (length (Unsel fs L))
dropPos {[]}     _            ()
dropPos {d ∷ fs} (true  , L)  zero    ()
dropPos {d ∷ fs} (false , L)  zero    e = zero
dropPos {d ∷ fs} (true  , L)  (suc i) e = dropPos L i e
dropPos {d ∷ fs} (false , L)  (suc i) e = suc (dropPos L i e)

-- A surviving position is not deleted.
maskAt-lift : ∀ {fs} (L : Mask fs) (p : Fin (length (Unsel fs L))) → maskAt fs L (liftPos L p) ≡ false
maskAt-lift {[]}     _            ()
maskAt-lift {d ∷ fs} (true  , L)  p       = maskAt-lift L p
maskAt-lift {d ∷ fs} (false , L)  zero    = refl
maskAt-lift {d ∷ fs} (false , L)  (suc p) = maskAt-lift L p

lift-drop : ∀ {fs} (L : Mask fs) (i : Fin (length fs)) (e : maskAt fs L i ≡ false) → liftPos L (dropPos L i e) ≡ i
lift-drop {[]}     _            ()
lift-drop {d ∷ fs} (true  , L)  zero    ()
lift-drop {d ∷ fs} (false , L)  zero    e = refl
lift-drop {d ∷ fs} (true  , L)  (suc i) e = cong suc (lift-drop L i e)
lift-drop {d ∷ fs} (false , L)  (suc i) e = cong suc (lift-drop L i e)

drop-lift : ∀ {fs} (L : Mask fs) (p : Fin (length (Unsel fs L))) (e : maskAt fs L (liftPos L p) ≡ false) → dropPos L (liftPos L p) e ≡ p
drop-lift {[]}     _            ()
drop-lift {d ∷ fs} (true  , L)  p       e = drop-lift L p e
drop-lift {d ∷ fs} (false , L)  zero    e = refl
drop-lift {d ∷ fs} (false , L)  (suc p) e = cong suc (drop-lift L p e)

-- The legs of N that survive keep their flag.
maskAt-kept : ∀ {fs} (N L : Mask fs) (p : Fin (length (Unsel fs L))) →
  maskAt (Unsel fs L) (keptMask N L) p ≡ maskAt fs N (liftPos L p)
maskAt-kept {[]}     _            _            ()
maskAt-kept {d ∷ fs} (n , N)      (true  , L)  p       = maskAt-kept N L p
maskAt-kept {d ∷ fs} (n , N)      (false , L)  zero    = refl
maskAt-kept {d ∷ fs} (n , N)      (false , L)  (suc p) = maskAt-kept N L p

------------------------------------------------------------------------
-- Families on positions

-- h on the deleted legs, g on the surviving legs.
ext : ∀ {fs} (L : Mask fs) → (Fin (length fs) → ℕ) → (Fin (length (Unsel fs L)) → ℕ) → Fin (length fs) → ℕ
ext {[]}     _            h g ()
ext {d ∷ fs} (true  , L)  h g zero    = h zero
ext {d ∷ fs} (true  , L)  h g (suc i) = ext L (h ∘ suc) g i
ext {d ∷ fs} (false , L)  h g zero    = g zero
ext {d ∷ fs} (false , L)  h g (suc i) = ext L (h ∘ suc) (g ∘ suc) i

-- The product of h over the deleted legs.
∏-marked : ∀ {fs} (L : Mask fs) → (Fin (length fs) → ℕ) → ℕ
∏-marked {[]}     _            h = 1
∏-marked {d ∷ fs} (true  , L)  h = h zero * ∏-marked L (h ∘ suc)
∏-marked {d ∷ fs} (false , L)  h = ∏-marked L (h ∘ suc)

ext-lift : ∀ {fs} (L : Mask fs) (h : Fin (length fs) → ℕ) (g : Fin (length (Unsel fs L)) → ℕ) (p : Fin (length (Unsel fs L))) →
  ext L h g (liftPos L p) ≡ g p
ext-lift {[]}     _            h g ()
ext-lift {d ∷ fs} (true  , L)  h g p       = ext-lift L (h ∘ suc) g p
ext-lift {d ∷ fs} (false , L)  h g zero    = refl
ext-lift {d ∷ fs} (false , L)  h g (suc p) = ext-lift L (h ∘ suc) (g ∘ suc) p

ext-marked : ∀ {fs} (L : Mask fs) (h : Fin (length fs) → ℕ) (g : Fin (length (Unsel fs L)) → ℕ) (i : Fin (length fs)) →
  maskAt fs L i ≡ true → ext L h g i ≡ h i
ext-marked {[]}     _            h g ()
ext-marked {d ∷ fs} (true  , L)  h g zero    e = refl
ext-marked {d ∷ fs} (false , L)  h g zero    ()
ext-marked {d ∷ fs} (true  , L)  h g (suc i) e = ext-marked L (h ∘ suc) g i e
ext-marked {d ∷ fs} (false , L)  h g (suc i) e = ext-marked L (h ∘ suc) (g ∘ suc) i e

-- The product over all positions splits into the surviving and the deleted legs.
∏-ext : ∀ {fs} (L : Mask fs) (h : Fin (length fs) → ℕ) (g : Fin (length (Unsel fs L)) → ℕ) →
  ∏ (ext L h g) ≡ ∏ g * ∏-marked L h
∏-ext {[]}     _            h g = refl
∏-ext {d ∷ fs} (true  , L)  h g = trans (cong (h zero *_) (∏-ext L (h ∘ suc) g)) (swap (h zero) (∏ g) (∏-marked L (h ∘ suc)))
  where
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap a b c = trans (sym (*-assoc a b c)) (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))
∏-ext {d ∷ fs} (false , L)  h g = trans (cong (g zero *_) (∏-ext L (h ∘ suc) (g ∘ suc))) (sym (*-assoc (g zero) (∏ (g ∘ suc)) (∏-marked L (h ∘ suc))))

-- A product of ones.
∏-marked-one : ∀ {fs} (L : Mask fs) (h : Fin (length fs) → ℕ) → (∀ i → maskAt fs L i ≡ true → h i ≡ 1) → ∏-marked L h ≡ 1
∏-marked-one {[]}     _            h _ = refl
∏-marked-one {d ∷ fs} (true  , L)  h e = trans (cong₂ _*_ (e zero refl) (∏-marked-one L (h ∘ suc) (λ i → e (suc i)))) refl
∏-marked-one {d ∷ fs} (false , L)  h e = ∏-marked-one L (h ∘ suc) (λ i → e (suc i))

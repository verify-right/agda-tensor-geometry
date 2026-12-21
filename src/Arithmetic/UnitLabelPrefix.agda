{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, §3.1 and §4.2.
-- https://arxiv.org/abs/2612.04265v1
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.UnitLabelPrefix {c e} (R : CommutativeSemiring c e) where
open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using ()
open import Data.Fin.Subset using (Subset; inside; outside; Nonempty)
open import Data.List.Base using ([]; _∷_)
open import Data.Vec.Base using ([]; _∷_; here; there)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as E
open import Arithmetic.UnitPrefix R
open import Arithmetic.MaskPrefix using (prefix)
open import Arithmetic.CopyRestriction R using (labels; unit; diagonal; unit-entry)
open import Tensor.Decomposition R using (value)

private variable n : ℕ

-- Only active legs enter the diagonal sum. Each inactive leg has
-- precisely one possible index, so forgetting it loses no information.
active : Subset n → Shape
active [] = []
active (inside ∷ A) = 1 ∷ active A
active (outside ∷ A) = active A

shape : ℕ → Subset n → Shape
shape q [] = []
shape q (inside ∷ A) = q ∷ shape q A
shape q (outside ∷ A) = 1 ∷ shape q A

read : ∀ q (A : Subset n) → Index (shape q A) → Index (labels q (active A))
read q [] tt = tt
read q (inside ∷ A) (i , is) = i , read q A is
read q (outside ∷ A) (_ , is) = read q A is

shared : ∀ q (A : Subset n) → Tensor (shape q A)
shared q A is = unit q (active A) (read q A is)

dimensions : ∀ k q (A : Subset n) → shape q (prefix k A) E.≡ unitPrefix k (shape q A)
dimensions zero q A = E.refl
dimensions (suc k) q A = E.cong (1 ∷_) (dimensions k q A)

cast : ∀ {ds es} → ds E.≡ es → Index ds → Index es
cast E.refl i = i

tail-cast : ∀ {ds es} (e : ds E.≡ es) (is : Index ds) →
  cast (E.cong (1 ∷_) e) (F.zero , is) E.≡ (F.zero , cast e is)
tail-cast E.refl is = E.refl

agrees : ∀ k q (A : Subset n) is → shared q (prefix k A) is ≈
  extend k (shared q A) (cast (dimensions k q A) is)
agrees zero q A is = refl
agrees (suc k) q A (F.zero , is) = trans (agrees k q A is)
  (reflexive (E.cong (extend (suc k) (shared q A)) (E.sym (tail-cast (dimensions k q A) is))))

first : ∀ q (A : Subset n) → Index (shape (suc q) A)
first q [] = tt
first q (inside ∷ A) = F.zero , first q A
first q (outside ∷ A) = F.zero , first q A

row : ∀ q (A : Subset n) →
  value (diagonal {suc q} (active A) F.zero) (read (suc q) A (first q A)) ≈ 1#
row q [] = refl
row q (inside ∷ A) = trans (*-identityˡ _) (row q A)
row q (outside ∷ A) = row q A

entry : ∀ q (A : Subset n) → Nonempty A → shared (suc q) A (first q A) ≈ 1#
entry q (inside ∷ A) h = trans (unit-entry {suc q} {1} {active A} F.zero _) (row q A)
entry q (outside ∷ A) (_ , there h) = entry q A (_ , h)
entry q [] (_ , ())

unique : ∀ (A : Subset n) is → is E.≡ first 0 A
unique [] tt = E.refl
unique (inside ∷ A) (F.zero , is) = E.cong (F.zero ,_) (unique A is)
unique (outside ∷ A) (F.zero , is) = E.cong (F.zero ,_) (unique A is)

single : ∀ (A : Subset n) is → shared 1 A is ≈ 1#
single [] tt = +-identityʳ _
single (outside ∷ A) (_ , is) = single A is
single (inside ∷ A) is = trans (reflexive (E.cong (shared 1 (inside ∷ A))
  (unique (inside ∷ A) is))) (entry 0 (inside ∷ A) (F.zero , here))

{-# OPTIONS --safe --without-K #-}
-- Stuhler's inequality in ℤ³ ⊂ ℚ³ with the standard form.
--   w = (1,1,0) spans U ∩ V,  u = (0,1,1),  v = (1,0,1),
--   U = ⟨w,u⟩ and V = ⟨w,v⟩ are saturated: D(U) = D(V) = 3, D(U∩V) = 2.
--   w,u,v generate a sublattice of index 2 in ℤ³ (det = 2), so D(U+V) = 4 and the saturation ℤ³ has D = 1.
-- Then D(U+V)·D(U∩V) = 8 ≤ 9 = D(U)·D(V). Each Gram determinant is computed by `refl`.
module Stuhler.InequalityExample where

open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Rational.Base using (ℚ; _≤_; 0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Stuhler.Shrink {3} using (V)
open import Stuhler.Inequality {3}

two three four : ℚ
two = 1ℚ Data.Rational.Base.+ 1ℚ
three = two Data.Rational.Base.+ 1ℚ
four = two Data.Rational.Base.+ two

vec : ℚ → ℚ → ℚ → V
vec a b c fz = a
vec a b c (fs fz) = b
vec a b c (fs (fs fz)) = c

w : Fin 1 → V
w _ = vec 1ℚ 1ℚ 0ℚ

u : Fin 1 → V
u _ = vec 0ℚ 1ℚ 1ℚ

v : Fin 1 → V
v _ = vec 1ℚ 0ℚ 1ℚ

D∩ D-U D-V D-sum : ℚ
D∩ = G w
D-U = G (ext w u)
D-V = G (ext w v)
D-sum = G (ext (ext w u) v)

check-∩ : D∩ ≡ two
check-∩ = refl

check-U : D-U ≡ three
check-U = refl

check-V : D-V ≡ three
check-V = refl

check-sum : D-sum ≡ four
check-sum = refl

-- 8 ≤ 9, an instance of `stuhler`.
instance-of-stuhler : D-sum Data.Rational.Base.* D∩ ≤ D-U Data.Rational.Base.* D-V
instance-of-stuhler = stuhler w u v

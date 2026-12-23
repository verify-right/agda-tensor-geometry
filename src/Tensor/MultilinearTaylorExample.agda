{-# OPTIONS --safe --without-K #-}
-- Taylor expansion over 𝔽₂ for d = 1, 2, 3 legs, checked by computation, and the theorem instance.
module Tensor.MultilinearTaylorExample where

open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ; lift)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; _⊕_; _⊗_; ⊖_; isField)

ring : CommutativeRing 0ℓ 0ℓ
ring = record { Carrier = F ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = o ; 1# = i ; isCommutativeRing = isField }

open import Tensor.MultilinearTaylor (CommutativeRing.commutativeSemiring ring)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ring) using (Tensor)

vec2 : F → F → Fin 2 → F
vec2 x y zero = x
vec2 x y (suc _) = y

-- d = 1: a linear form.
T1 : Tensor (2 ∷ [])
T1 (zero , _) = i
T1 (suc _ , _) = o

-- d = 2: a bilinear form (a 2×2 matrix).
T2 : Tensor (2 ∷ 2 ∷ [])
T2 (zero , (zero , _)) = i
T2 (zero , (suc _ , _)) = i
T2 (suc _ , (zero , _)) = o
T2 (suc _ , (suc _ , _)) = i

-- d = 3: a trilinear form, T(x,y,z) = x₀y₀z₀ + x₁y₁z₁ + x₀y₁z₁.
T3 : Tensor (2 ∷ 2 ∷ 2 ∷ [])
T3 (zero , (zero , (zero , _))) = i
T3 (suc _ , (suc _ , (suc _ , _))) = i
T3 (zero , (suc _ , (suc _ , _))) = i
T3 _ = o

p1 : Vecs (2 ∷ [])
p1 = vec2 i o , lift tt
q1 : Vecs (2 ∷ [])
q1 = vec2 i i , lift tt

p2 q2 : Vecs (2 ∷ 2 ∷ [])
p2 = vec2 i o , vec2 i i , lift tt
q2 = vec2 o i , vec2 i o , lift tt

p3 q3 : Vecs (2 ∷ 2 ∷ 2 ∷ [])
p3 = vec2 i o , vec2 i i , vec2 o i , lift tt
q3 = vec2 i i , vec2 o i , vec2 i i , lift tt

-- Both sides are computed.
check1 : evalT T1 (addV p1 q1) ≡ sumMask (2 ∷ []) (λ S → evalT T1 (mix S p1 q1))
check1 = refl
check2 : evalT T2 (addV p2 q2) ≡ sumMask (2 ∷ 2 ∷ []) (λ S → evalT T2 (mix S p2 q2))
check2 = refl
check3 : evalT T3 (addV p3 q3) ≡ sumMask (2 ∷ 2 ∷ 2 ∷ []) (λ S → evalT T3 (mix S p3 q3))
check3 = refl

-- The same through partial contractions.
check3-pc : evalT T3 (addV p3 q3) ≡ sumMask (2 ∷ 2 ∷ 2 ∷ []) (λ S → evalT (pc S p3 T3) (restr S q3))
check3-pc = refl

-- The theorem, instantiated.
thm3 : evalT T3 (addV p3 q3) ≡ sumMask (2 ∷ 2 ∷ 2 ∷ []) (λ S → evalT (pc S p3 T3) (restr S q3))
thm3 = taylor-pc T3 p3 q3

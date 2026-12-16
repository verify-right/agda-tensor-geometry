{-# OPTIONS --safe --without-K #-}
-- det Symⁿ A = (det A)^E(n) for A = [a b; c d] over a commutative ring when a is regular (a·x = a·y ⟹ x = y).
-- Fraction-free elimination: L = [1 0; −c a] gives L·A = [a b; 0 Δ] with Δ = ad − bc = det A. Both L and L·A are
-- triangular, so det Symⁿ L = aᴱ and det Symⁿ(L·A) = (aΔ)ᴱ (`Arithmetic.SymmetricPowerTriangular`); multiplicativity
-- of Sym (`sym-comp`) and of det gives aᴱ · det Symⁿ A = aᴱ · Δᴱ, and aᴱ is regular because powers of regular elements are.
-- No hypothesis beyond regularity of a; the integer proof (`Arithmetic.SymmetricPowerDeterminant`) is the case ℤ, a ≠ 0.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SymmetricPowerDeterminantRegular {κ ℓ} (R : CommutativeRing κ ℓ) where

open import Level using (_⊔_)
open CommutativeRing R using (Carrier; _+_; _*_; -_; 0#; 1#; _≈_; refl; sym; trans; *-cong; +-identityˡ; *-identityˡ)
open import Arithmetic.PolynomialBounds R using (_^_)
open import Arithmetic.SymmetricPower R renaming (sym to Sym)
open import Arithmetic.SymmetricPowerTriangular R using (E; det-upper; det-lower; ^-*)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.Determinant.Triangular R using (upper; lower)
import Ring.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; :-_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; s≤s)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
import Data.Fin.Base as Fin

Regular : Carrier → Set (κ ⊔ ℓ)
Regular a = ∀ {x y} → a * x ≈ a * y → x ≈ y

regular-* : ∀ {a b} → Regular a → Regular b → Regular (a * b)
regular-* {a} {b} ra rb {x} {y} e = rb (ra (trans (S.solve 3 (λ a b x → a :* (b :* x) := (a :* b) :* x) refl a b x)
  (trans e (S.solve 3 (λ a b y → (a :* b) :* y := a :* (b :* y)) refl a b y))))

regular-1 : Regular 1#
regular-1 {x} {y} e = trans (sym (*-identityˡ x)) (trans e (*-identityˡ y))

regular-^ : ∀ {a} → Regular a → ∀ k → Regular (a ^ k)
regular-^ ra zero = regular-1
regular-^ ra (suc k) = regular-* ra (regular-^ ra k)

mk : Carrier → Carrier → Carrier → Carrier → Matrix 2 2
mk a b c d fz fz = a
mk a b c d fz (fs fz) = b
mk a b c d (fs fz) fz = c
mk a b c d (fs fz) (fs fz) = d

det-sym-regular : ∀ n (A : Matrix 2 2) → Regular (A fz fz) → det (Sym n A) ≈ det A ^ E n
det-sym-regular n A ra = result
  where
  a = A fz fz
  b = A fz (fs fz)
  c = A (fs fz) fz
  d = A (fs fz) (fs fz)
  L : Matrix 2 2
  L = mk 1# 0# (- c) a
  LA : Matrix 2 2
  LA = L · A

  LA00 : LA fz fz ≈ a
  LA00 = S.solve 2 (λ a c → S.con (+ 1) :* a :+ (S.con (+ 0) :* c :+ S.con (+ 0)) := a) refl a c
  LA10 : LA (fs fz) fz ≈ 0#
  LA10 = S.solve 2 (λ a c → (:- c) :* a :+ (a :* c :+ S.con (+ 0)) := S.con (+ 0)) refl a c

  dLA : det LA ≈ LA fz fz * (LA (fs fz) (fs fz) * 1#)
  dLA = upper LA tri
    where
    tri : ∀ i j → Fin._<_ j i → LA i j ≈ 0#
    tri fz j ()
    tri (fs fz) fz _ = LA10
    tri (fs fz) (fs fz) (s≤s ())
  dL : det L ≈ 1# * (a * 1#)
  dL = lower L tri
    where
    tri : ∀ i j → Fin._<_ i j → L i j ≈ 0#
    tri fz fz ()
    tri fz (fs fz) _ = refl
    tri (fs fz) fz ()
    tri (fs fz) (fs fz) (s≤s ())

  eqn : LA fz fz * (LA (fs fz) (fs fz) * 1#) ≈ (1# * (a * 1#)) * det A
  eqn = trans (sym dLA) (trans (det-mul L A) (*-cong dL refl))

  Δ≈ : LA (fs fz) (fs fz) ≈ det A
  Δ≈ = ra (elim LA00 eqn)
    where
    elim : ∀ {x y z} → x ≈ a → x * (y * 1#) ≈ (1# * (a * 1#)) * z → a * y ≈ a * z
    elim {x} {y} {z} ex h = trans (S.solve 2 (λ a y → a :* y := a :* (y :* S.con (+ 1))) refl a y)
      (trans (*-cong (sym ex) refl) (trans h (S.solve 2 (λ a z → (S.con (+ 1) :* (a :* S.con (+ 1))) :* z := a :* z) refl a z)))

  s1 : det (Sym n LA) ≈ (LA fz fz * LA (fs fz) (fs fz)) ^ E n
  s1 = det-upper n LA LA10
  s2 : det (Sym n L) ≈ (1# * a) ^ E n
  s2 = det-lower n L refl
  s3 : det (Sym n LA) ≈ det (Sym n L) * det (Sym n A)
  s3 = trans (det-cong (sym-comp n L A)) (det-mul (Sym n L) (Sym n A))

  s4 : a ^ E n * det A ^ E n ≈ a ^ E n * det (Sym n A)
  s4 = trans (sym (^-* a (det A) (E n)))
        (trans (pow-cong (*-cong (sym LA00) (sym Δ≈)))
          (trans (sym s1) (trans s3 (*-cong (trans s2 (pow-cong (*-identityˡ a))) refl))))
    where
    pow-cong : ∀ {x y} → x ≈ y → x ^ E n ≈ y ^ E n
    pow-cong {x} {y} e = pc (E n)
      where pc : ∀ k → x ^ k ≈ y ^ k
            pc zero = refl
            pc (suc k) = *-cong e (pc k)

  result : det (Sym n A) ≈ det A ^ E n
  result = sym (regular-^ ra (E n) s4)

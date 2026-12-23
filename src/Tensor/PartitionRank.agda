{-# OPTIONS --safe --without-K #-}
-- Partition-rank certificates for finite tensors.
--
-- A tensor T with legs ds has partition rank ≤ r if T is a sum of r product terms. A term chooses
-- a nonempty set S of legs (a `Mask`), a scalar table a on the legs in S and a scalar table b on the
-- remaining legs; its coefficient at i is a(i|S) · b(i|S̄). S may be all legs, then b is a constant.
-- `PR r T` is a certificate of length r; it is data, so lengths can be compared and extracted.
-- A d-linear map to K^w is the case of a (d+1)-leg tensor, the output leg being one of the legs.
-- Laws: `PR-zero`, `PR-+` (lengths add), `PR-cong` (equal tensors share certificates),
-- `PR-matrix` (rows give rank ≤ number of rows).
-- Source: Naslund, "The partition rank of a tensor and k-right corners in F_q^n",
-- doi:10.1016/j.jcta.2020.105190, Definition 1.1; for the slice-rank variant see Tao's blog
-- post "A symmetric formulation of the Croot-Lev-Pach-Ellenberg-Gijswijt capset bound".
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PartitionRank {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (refl to ≡-refl; sym to ≡-sym)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Tensor.Index using (Shape; Index)
open import Tensor.Finite R using (Tensor; _≈ᵗ_)

-- A subset of legs, as one flag per leg.
Mask : Shape → Set
Mask []       = ⊤
Mask (d ∷ ds) = Bool × Mask ds

-- Indices of the selected legs and of the others.
In Out : (ds : Shape) → Mask ds → Set
In  []       _           = ⊤
In  (d ∷ ds) (true  , m) = Fin d × In ds m
In  (d ∷ ds) (false , m) = In ds m
Out []       _           = ⊤
Out (d ∷ ds) (true  , m) = Out ds m
Out (d ∷ ds) (false , m) = Fin d × Out ds m

inPart : ∀ {ds} (m : Mask ds) → Index ds → In ds m
inPart {[]}     _           _        = tt
inPart {d ∷ ds} (true  , m) (i , is) = i , inPart m is
inPart {d ∷ ds} (false , m) (i , is) = inPart m is

outPart : ∀ {ds} (m : Mask ds) → Index ds → Out ds m
outPart {[]}     _           _        = tt
outPart {d ∷ ds} (true  , m) (i , is) = outPart m is
outPart {d ∷ ds} (false , m) (i , is) = i , outPart m is

-- At least one leg is selected.
Some : (ds : Shape) → Mask ds → Set
Some []       _           = ⊥
Some (d ∷ ds) (true  , m) = ⊤
Some (d ∷ ds) (false , m) = Some ds m

record Term (ds : Shape) : Set c where
  field
    mask     : Mask ds
    nonempty : Some ds mask
    a        : In ds mask → Carrier
    b        : Out ds mask → Carrier

termVal : ∀ {ds} → Term ds → Tensor ds
termVal t i = a (inPart mask i) * b (outPart mask i)
  where open Term t

infixl 6 _+ᵗ_
_+ᵗ_ : ∀ {ds} → Tensor ds → Tensor ds → Tensor ds
(S +ᵗ T) i = S i + T i

0ᵗ : ∀ {ds} → Tensor ds
0ᵗ _ = 0#

-- A certificate of length r: r terms whose sum is T.
data PR {ds : Shape} : ℕ → Tensor ds → Set (c ⊔ ℓ) where
  nil  : ∀ {T} → T ≈ᵗ 0ᵗ → PR 0 T
  cons : ∀ {r T U} (t : Term ds) → PR r U → T ≈ᵗ termVal t +ᵗ U → PR (suc r) T

PR-cong : ∀ {ds r} {T T′ : Tensor ds} → PR r T → T ≈ᵗ T′ → PR r T′
PR-cong (nil z)       e = nil (λ i → trans (sym (e i)) (z i))
PR-cong (cons t p f)  e = cons t p (λ i → trans (sym (e i)) (f i))

PR-zero : ∀ {ds} → PR {ds} 0 0ᵗ
PR-zero = nil (λ _ → refl)

PR-+ : ∀ {ds r r′} {F G : Tensor ds} → PR r F → PR r′ G → PR (r +ℕ r′) (F +ᵗ G)
PR-+ (nil z)      pg = PR-cong pg (λ i → sym (trans (+-cong (z i) refl) (+-identityˡ _)))
PR-+ (cons t p f) pg = cons t (PR-+ p pg) (λ i → trans (+-cong (f i) refl) (+-assoc _ _ _))

------------------------------------------------------------------------
-- A tensor with m rows has partition rank ≤ m (`PR-rows`)

-- Prepend a zero slice to the first leg.
shift : ∀ {m ds} → Tensor (m ∷ ds) → Tensor (suc m ∷ ds)
shift U (zero , is)  = 0#
shift U (suc j , is) = U (j , is)

-- A term on (m ∷ ds) becomes a term on (suc m ∷ ds) that vanishes on the new slice.
liftTerm : ∀ {m ds} → Term (m ∷ ds) → Term (suc m ∷ ds)
liftTerm record { mask = (true  , mk) ; nonempty = ne ; a = a ; b = b } = record
  { mask = true , mk ; nonempty = ne
  ; a = λ { (zero , x) → 0# ; (suc j , x) → a (j , x) } ; b = b }
liftTerm record { mask = (false , mk) ; nonempty = ne ; a = a ; b = b } = record
  { mask = false , mk ; nonempty = ne
  ; a = a ; b = λ { (zero , y) → 0# ; (suc j , y) → b (j , y) } }

liftTerm-val : ∀ {m ds} (t : Term (m ∷ ds)) → termVal (liftTerm t) ≈ᵗ shift (termVal t)
liftTerm-val record { mask = (true  , mk) } (zero , is)  = zeroˡ _
liftTerm-val record { mask = (true  , mk) } (suc j , is) = refl
liftTerm-val record { mask = (false , mk) } (zero , is)  = zeroʳ _
liftTerm-val record { mask = (false , mk) } (suc j , is) = refl

PR-shift : ∀ {m ds r} {U : Tensor (m ∷ ds)} → PR r U → PR r (shift U)
PR-shift (nil z) = nil λ { (zero , is) → refl ; (suc j , is) → z (j , is) }
PR-shift (cons t p f) = cons (liftTerm t) (PR-shift p) λ
  { (zero , is)  → sym (trans (+-cong (liftTerm-val t (zero , is)) refl) (+-identityˡ _))
  ; (suc j , is) → trans (f (j , is)) (+-cong (sym (liftTerm-val t (suc j , is))) refl) }

-- The legs other than the first, all outside S.
falses : (ds : Shape) → Mask ds
falses []       = tt
falses (d ∷ ds) = false , falses ds

unIn : ∀ ds → In ds (falses ds)
unIn []       = tt
unIn (d ∷ ds) = unIn ds

unOut : ∀ ds → Out ds (falses ds) → Index ds
unOut []       _        = tt
unOut (d ∷ ds) (i , ys) = i , unOut ds ys

unOut-outPart : ∀ ds (is : Index ds) → unOut ds (outPart (falses ds) is) ≡ is
unOut-outPart []       tt       = ≡-refl
unOut-outPart (d ∷ ds) (i , is) = cong (i ,_) (unOut-outPart ds is)

-- The slice at index 0 of the first leg, as a term supported on the first leg only.
rowTerm : ∀ {m ds} → Tensor (suc m ∷ ds) → Term (suc m ∷ ds)
rowTerm {m} {ds} T = record
  { mask = true , falses ds ; nonempty = tt
  ; a = λ { (j , _) → unit j } ; b = λ y → T (zero , unOut ds y) }
  where
  unit : Fin (suc m) → Carrier
  unit zero    = 1#
  unit (suc _) = 0#

PR-rows : ∀ {ds} m (T : Tensor (m ∷ ds)) → PR m T
PR-rows zero    T = nil λ { (() , _) }
PR-rows {ds} (suc m) T = cons (rowTerm T) (PR-shift (PR-rows m (λ { (j , is) → T (suc j , is) }))) λ
  { (zero , is)  → trans (reindex is) (trans (sym (*-identityˡ _)) (sym (+-identityʳ _)))
  ; (suc j , is) → sym (trans (+-cong (zeroˡ _) refl) (+-identityˡ _)) }
  where
  reindex : ∀ is → T (zero , is) ≈ T (zero , unOut ds (outPart (falses ds) is))
  reindex is = reflexive (cong (λ x → T (zero , x)) (≡-sym (unOut-outPart ds is)))

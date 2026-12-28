{-# OPTIONS --safe --without-K #-}
-- The EPR tensors `EprM P m` on a marked set of legs, as an `EPRFamily` of the concrete restriction algebra.
--
-- `Tensor.RestrictionAlgebraConcrete.tensorAlgebra k` has objects (v, T) with v a vector of N = k+1 dimensions.
-- For a mask P on the legs of v, `Pvec v P m` is the vector with m on the marked legs and 1 elsewhere,
-- and `EV v P m` is `EprM P m` on that shape (`castI` only reads the index along the equal shapes
-- `toList (Pvec v P m) = Pshape (toList v) P m`).  The family m ↦ (Pvec v P m, EV v P m) satisfies the laws of `EPRFamily`:
--   E-mono   m ≤ n:  inject≤ on the marked legs;
--   E-mul(⁻) E m ⊠ E n ≈ E (m·n): identity on every leg.  A marked leg of E m ⊠ E n has Fin (m·n) = Fin m × Fin n
--            (`remQuot`, `combine`), and the coordinates are all equal in the product iff they are in both factors
--            (`eqc`: the pair (a, b) ↦ n·a + b is injective);
--   E-one(⁻) E 1 ≈ ⟨1⟩: constant maps zero on legs of dimension 1.
-- The pair family of `Tensor.EPRConcrete` (legs 0, 1) is the case of the mask with two marks.
-- `restricts-EV` transports a witness for `EprM P m` to one for `EV v P m`.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.EPRMaskFamily (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_; _≡ᵇ_) renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; T)
open import Data.Bool.Properties using (T-∧)
open import Data.Empty using (⊥-elim)
open import Function.Bundles using (Equivalence)
open import Data.Vec.Base using (Vec; []; _∷_; toList; replicate; zipWith)
open import Data.List.Base as L using (List; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Fin.Base using (Fin; zero; toℕ; remQuot; combine; inject≤)
open import Data.Fin.Properties using (combine-remQuot; combine-injectiveˡ; combine-injectiveʳ; toℕ-injective; toℕ-inject≤)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂)
import Relation.Binary.PropositionalEquality as ≡
open import Tensor.PartitionMask using (Mask)
open import Tensor.Finite R using (Tensor; Index)
open import Tensor.Restriction R using (Restricts; restricts-trans)
open import Tensor.EPRMask R using (EprM; marks; allEq; Pshape)
open import Tensor.Reindex R using (Legs; []; _∷_; at; restricts-along)
open import Arithmetic.CopyRestriction R using (unit; labels)
open import Arithmetic.UnitReindex R using (unit-one)
open import Arithmetic.TensorKronLaws R using (K; π₁; π₂)
open import Tensor.RestrictionAlgebraConcrete R
open import Tensor.EPRGrowth using (EPRFamily)

------------------------------------------------------------------------
-- Shapes and tensors

Pvec : ∀ {N} (v : Vec ℕ N) → Mask (toList v) → ℕ → Vec ℕ N
Pvec []       _           m = []
Pvec (d ∷ v)  (true  , P) m = m ∷ Pvec v P m
Pvec (d ∷ v)  (false , P) m = 1 ∷ Pvec v P m

castI : ∀ {N m} (v : Vec ℕ N) (P : Mask (toList v)) → Index (toList (Pvec v P m)) → Index (Pshape (toList v) P m)
castI []       _           _        = tt
castI (d ∷ v)  (true  , P) (a , x) = a , castI v P x
castI (d ∷ v)  (false , P) (a , x) = a , castI v P x

EV : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) (m : ℕ) → Tensor (toList (Pvec v P m))
EV v P m x = EprM P m (castI v P x)

Eo : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) (m : ℕ) → Obj N
Eo v P m = Pvec v P m , EV v P m

-- A restriction witness for `EprM P m` is one for `EV v P m`.
castF : ∀ {N m} (v : Vec ℕ N) (P : Mask (toList v)) → Legs (toList (Pvec v P m)) (Pshape (toList v) P m)
castF []       _           = []
castF (d ∷ v)  (true  , P) = (λ i → i) ∷ castF v P
castF (d ∷ v)  (false , P) = (λ i → i) ∷ castF v P

idx-castF : ∀ {N m} (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (Pvec v P m))) → at (castF v P) x ≡ castI v P x
idx-castF []       _           tt       = ≡.refl
idx-castF (d ∷ v)  (true  , P) (a , x) = cong (a ,_) (idx-castF v P x)
idx-castF (d ∷ v)  (false , P) (a , x) = cong (a ,_) (idx-castF v P x)

restricts-EV : ∀ {N m} (v : Vec ℕ N) (P : Mask (toList v)) {S : Tensor (toList v)} →
  Restricts S (EprM P m) → Restricts S (EV v P m)
restricts-EV v P w = restricts-trans w
  (restricts-along (castF v P) (λ x → reflexive (cong (EprM _ _) (idx-castF v P x))))

------------------------------------------------------------------------
-- Monotonicity

injF : ∀ {N m n} (p : m ≤ n) (v : Vec ℕ N) (P : Mask (toList v)) → Legs (toList (Pvec v P m)) (toList (Pvec v P n))
injF p []       _           = []
injF p (d ∷ v)  (true  , P) = (λ i → inject≤ i p) ∷ injF p v P
injF p (d ∷ v)  (false , P) = (λ i → i) ∷ injF p v P

marks-inj : ∀ {N m n} (p : m ≤ n) (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (Pvec v P m))) →
  marks P (castI v P (at (injF p v P) x)) ≡ marks P (castI v P x)
marks-inj p []       _           tt       = ≡.refl
marks-inj p (d ∷ v)  (true  , P) (a , x) = cong₂ L._∷_ (toℕ-inject≤ a p) (marks-inj p v P x)
marks-inj p (d ∷ v)  (false , P) (a , x) = marks-inj p v P x

mono : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) {m n} → m ≤ n → Restricts (EV v P n) (EV v P m)
mono v P p = restricts-along (injF p v P)
  (λ x → reflexive (cong (λ l → if allEq l then 1# else 0#) (marks-inj p v P x)))

------------------------------------------------------------------------
-- Products

private
  -- Lists of coordinates are all equal in the product iff in both factors.
  bool-ext : ∀ {p q : Bool} → (T p → T q) → (T q → T p) → p ≡ q
  bool-ext {true}  {true}  _ _ = ≡.refl
  bool-ext {true}  {false} f _ = ⊥-elim (f _)
  bool-ext {false} {true}  _ g = ⊥-elim (g _)
  bool-ext {false} {false} _ _ = ≡.refl

  eqc : ∀ {m n} (a a′ : Fin m) (b b′ : Fin n) →
    (toℕ (combine a b) ≡ᵇ toℕ (combine a′ b′)) ≡ ((toℕ a ≡ᵇ toℕ a′) ∧ (toℕ b ≡ᵇ toℕ b′))
  eqc a a′ b b′ = bool-ext fwd bwd
    where
    fwd : T (toℕ (combine a b) ≡ᵇ toℕ (combine a′ b′)) → T ((toℕ a ≡ᵇ toℕ a′) ∧ (toℕ b ≡ᵇ toℕ b′))
    fwd t = Equivalence.from T-∧
      ( ≡⇒≡ᵇ (toℕ a) (toℕ a′) (cong toℕ (combine-injectiveˡ a b a′ b′ e))
      , ≡⇒≡ᵇ (toℕ b) (toℕ b′) (cong toℕ (combine-injectiveʳ a b a′ b′ e)))
      where e = toℕ-injective (≡ᵇ⇒≡ (toℕ (combine a b)) (toℕ (combine a′ b′)) t)
    bwd : T ((toℕ a ≡ᵇ toℕ a′) ∧ (toℕ b ≡ᵇ toℕ b′)) → T (toℕ (combine a b) ≡ᵇ toℕ (combine a′ b′))
    bwd t with Equivalence.to T-∧ t
    ... | ta , tb = ≡⇒≡ᵇ (toℕ (combine a b)) (toℕ (combine a′ b′))
      (cong toℕ (cong₂ combine (toℕ-injective (≡ᵇ⇒≡ (toℕ a) (toℕ a′) ta)) (toℕ-injective (≡ᵇ⇒≡ (toℕ b) (toℕ b′) tb))))

  and4 : ∀ p q r s → ((p ∧ q) ∧ (r ∧ s)) ≡ ((p ∧ r) ∧ (q ∧ s))
  and4 true  true  true  true  = ≡.refl
  and4 true  true  true  false = ≡.refl
  and4 true  true  false true  = ≡.refl
  and4 true  true  false false = ≡.refl
  and4 true  false true  true  = ≡.refl
  and4 true  false true  false = ≡.refl
  and4 true  false false true  = ≡.refl
  and4 true  false false false = ≡.refl
  and4 false _     _     _     = ≡.refl

  allEq-map : ∀ {A : Set} (c f g : A → ℕ) → (∀ p q → (c p ≡ᵇ c q) ≡ ((f p ≡ᵇ f q) ∧ (g p ≡ᵇ g q))) →
    ∀ ps → allEq (map c ps) ≡ (allEq (map f ps) ∧ allEq (map g ps))
  allEq-map c f g h L.[]          = ≡.refl
  allEq-map c f g h (p L.∷ L.[])  = ≡.refl
  allEq-map c f g h (p L.∷ q L.∷ ps) =
    ≡.trans (cong₂ _∧_ (h p q) (allEq-map c f g h (q L.∷ ps))) (and4 (f p ≡ᵇ f q) (g p ≡ᵇ g q) (allEq (map f (q L.∷ ps))) (allEq (map g (q L.∷ ps))))

  -- The pair (a, b) of coordinates behind each marked leg of a product index.
  pairsV : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) →
    Index (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n))) → List (Fin m × Fin n)
  pairsV m n []       _           tt       = L.[]
  pairsV m n (d ∷ v)  (true  , P) (i , x) = remQuot {m} n i L.∷ pairsV m n v P x
  pairsV m n (d ∷ v)  (false , P) (_ , x) = pairsV m n v P x

fromProd : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) →
  Legs (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n))) (toList (Pvec v P (m ×ₙ n)))
fromProd m n []       _           = []
fromProd m n (d ∷ v)  (true  , P) = (λ i → i) ∷ fromProd m n v P
fromProd m n (d ∷ v)  (false , P) = (λ i → i) ∷ fromProd m n v P

toProd : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) →
  Legs (toList (Pvec v P (m ×ₙ n))) (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n)))
toProd m n []       _           = []
toProd m n (d ∷ v)  (true  , P) = (λ i → i) ∷ toProd m n v P
toProd m n (d ∷ v)  (false , P) = (λ i → i) ∷ toProd m n v P

private
  comb : ∀ {m n} → Fin m × Fin n → ℕ
  comb p = toℕ (combine (proj₁ p) (proj₂ p))

  marks-prod : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n)))) →
    marks P (castI v P (at (fromProd m n v P) x)) ≡ map comb (pairsV m n v P x)
  marks-prod m n []       _           tt       = ≡.refl
  marks-prod m n (d ∷ v)  (true  , P) (i , x) =
    cong₂ L._∷_ (cong toℕ (≡.sym (combine-remQuot {m} n i))) (marks-prod m n v P x)
  marks-prod m n (d ∷ v)  (false , P) (_ , x) = marks-prod m n v P x

  marks-prod⁻ : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) (j : Index (toList (Pvec v P (m ×ₙ n)))) →
    marks P (castI v P j) ≡ map comb (pairsV m n v P (at (toProd m n v P) j))
  marks-prod⁻ m n []       _           tt       = ≡.refl
  marks-prod⁻ m n (d ∷ v)  (true  , P) (i , x) =
    cong₂ L._∷_ (cong toℕ (≡.sym (combine-remQuot {m} n i))) (marks-prod⁻ m n v P x)
  marks-prod⁻ m n (d ∷ v)  (false , P) (_ , x) = marks-prod⁻ m n v P x

  marks-π₁ : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n)))) →
    marks P (castI v P (π₁ (Pvec v P m) (Pvec v P n) x)) ≡ map (λ p → toℕ (proj₁ p)) (pairsV m n v P x)
  marks-π₁ m n []       _           tt       = ≡.refl
  marks-π₁ m n (d ∷ v)  (true  , P) (i , x) = cong (toℕ (proj₁ (remQuot {m} n i)) L.∷_) (marks-π₁ m n v P x)
  marks-π₁ m n (d ∷ v)  (false , P) (_ , x) = marks-π₁ m n v P x

  marks-π₂ : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n)))) →
    marks P (castI v P (π₂ (Pvec v P m) (Pvec v P n) x)) ≡ map (λ p → toℕ (proj₂ p)) (pairsV m n v P x)
  marks-π₂ m n []       _           tt       = ≡.refl
  marks-π₂ m n (d ∷ v)  (true  , P) (i , x) = cong (toℕ (proj₂ (remQuot {m} n i)) L.∷_) (marks-π₂ m n v P x)
  marks-π₂ m n (d ∷ v)  (false , P) (_ , x) = marks-π₂ m n v P x

  allEq-pairs : ∀ {m n} (ps : List (Fin m × Fin n)) →
    allEq (map comb ps) ≡ (allEq (map (λ p → toℕ (proj₁ p)) ps) ∧ allEq (map (λ p → toℕ (proj₂ p)) ps))
  allEq-pairs = allEq-map comb (λ p → toℕ (proj₁ p)) (λ p → toℕ (proj₂ p))
    (λ p q → eqc (proj₁ p) (proj₁ q) (proj₂ p) (proj₂ q))

  ind : Bool → Carrier
  ind b = if b then 1# else 0#

  ind-∧ : ∀ p q → ind (p ∧ q) ≈ ind p * ind q
  ind-∧ true  true  = sym (*-identityˡ 1#)
  ind-∧ true  false = sym (zeroʳ 1#)
  ind-∧ false q     = sym (zeroˡ (ind q))

  -- The three marks lists in terms of one Boolean identity.
  allEq-prod : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (zipWith _×ₙ_ (Pvec v P m) (Pvec v P n)))) →
    allEq (marks P (castI v P (at (fromProd m n v P) x)))
      ≡ (allEq (marks P (castI v P (π₁ (Pvec v P m) (Pvec v P n) x))) ∧ allEq (marks P (castI v P (π₂ (Pvec v P m) (Pvec v P n) x))))
  allEq-prod m n v P x = ≡.trans (cong allEq (marks-prod m n v P x))
    (≡.trans (allEq-pairs (pairsV m n v P x))
      (cong₂ _∧_ (≡.sym (cong allEq (marks-π₁ m n v P x))) (≡.sym (cong allEq (marks-π₂ m n v P x)))))

  allEq-prod⁻ : ∀ {N} m n (v : Vec ℕ N) (P : Mask (toList v)) (j : Index (toList (Pvec v P (m ×ₙ n)))) →
    allEq (marks P (castI v P j))
      ≡ (allEq (marks P (castI v P (π₁ (Pvec v P m) (Pvec v P n) (at (toProd m n v P) j))))
         ∧ allEq (marks P (castI v P (π₂ (Pvec v P m) (Pvec v P n) (at (toProd m n v P) j)))))
  allEq-prod⁻ m n v P j = ≡.trans (cong allEq (marks-prod⁻ m n v P j))
    (≡.trans (allEq-pairs (pairsV m n v P (at (toProd m n v P) j)))
      (cong₂ _∧_ (≡.sym (cong allEq (marks-π₁ m n v P _))) (≡.sym (cong allEq (marks-π₂ m n v P _)))))

mul : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) m n →
  Restricts (EV v P (m ×ₙ n)) (K (Pvec v P m) (Pvec v P n) (EV v P m) (EV v P n))
mul v P m n = restricts-along (fromProd m n v P)
  (λ x → trans (reflexive (cong ind (allEq-prod m n v P x))) (ind-∧ _ _))

mul⁻ : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) m n →
  Restricts (K (Pvec v P m) (Pvec v P n) (EV v P m) (EV v P n)) (EV v P (m ×ₙ n))
mul⁻ v P m n = restricts-along (toProd m n v P)
  (λ j → sym (trans (reflexive (cong ind (allEq-prod⁻ m n v P j))) (ind-∧ _ _)))

------------------------------------------------------------------------
-- Dimension one

private
  allEq-zeros : ∀ (l : List ℕ) → All (_≡ 0) l → allEq l ≡ true
  allEq-zeros L.[]            _               = ≡.refl
  allEq-zeros (x L.∷ L.[])    _               = ≡.refl
  allEq-zeros (x L.∷ y L.∷ xs) (≡.refl ∷ ≡.refl ∷ ps) = allEq-zeros (0 L.∷ xs) (≡.refl ∷ ps)

  z1 : (a : Fin 1) → toℕ a ≡ 0
  z1 zero = ≡.refl

  marks-zero : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (Pvec v P 1))) →
    All (_≡ 0) (marks P (castI v P x))
  marks-zero []       _           tt       = []
  marks-zero (d ∷ v)  (true  , P) (a , x) = z1 a ∷ marks-zero v P x
  marks-zero (d ∷ v)  (false , P) (_ , x) = marks-zero v P x

  EV-one : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) (x : Index (toList (Pvec v P 1))) → EV v P 1 x ≈ 1#
  EV-one v P x = reflexive (cong ind (allEq-zeros _ (marks-zero v P x)))

  zeroF : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) → Legs (toList (Pvec v P 1)) (labels 1 (toList (replicate N 1)))
  zeroF []       _           = []
  zeroF (d ∷ v)  (true  , P) = (λ _ → zero) ∷ zeroF v P
  zeroF (d ∷ v)  (false , P) = (λ _ → zero) ∷ zeroF v P

  zeroF⁻ : ∀ {N} (v : Vec ℕ N) (P : Mask (toList v)) → Legs (labels 1 (toList (replicate N 1))) (toList (Pvec v P 1))
  zeroF⁻ []       _           = []
  zeroF⁻ (d ∷ v)  (true  , P) = (λ _ → zero) ∷ zeroF⁻ v P
  zeroF⁻ (d ∷ v)  (false , P) = (λ _ → zero) ∷ zeroF⁻ v P

  one-core : ∀ {k} (v : Vec ℕ (suc k)) (P : Mask (toList v)) → Restricts (unit 1 (base k)) (EV v P 1)
  one-core {k} v P = restricts-along (zeroF v P)
    (λ x → trans (unit-one 1 (toList (replicate k 1)) (at (zeroF v P) x)) (sym (EV-one v P x)))

  one-core⁻ : ∀ {k} (v : Vec ℕ (suc k)) (P : Mask (toList v)) → Restricts (EV v P 1) (unit 1 (base k))
  one-core⁻ {k} v P = restricts-along (zeroF⁻ v P)
    (λ x → trans (EV-one v P _) (sym (unit-one 1 (toList (replicate k 1)) x)))

one : ∀ {k} (v : Vec ℕ (suc k)) (P : Mask (toList v)) → Restricts (Δ k 1) (EV v P 1)
one {k} v P = restricts-trans (cast← (labels-replicate (suc k) 1 1) (unit 1 (base k))) (one-core v P)

one⁻ : ∀ {k} (v : Vec ℕ (suc k)) (P : Mask (toList v)) → Restricts (EV v P 1) (Δ k 1)
one⁻ {k} v P = restricts-trans (one-core⁻ v P) (cast→ (labels-replicate (suc k) 1 1) (unit 1 (base k)))

-- The EPR family of a mask P on the legs of v, in the algebra of tensors with k+1 legs.
eprFamilyMask : ∀ {k} (v : Vec ℕ (suc k)) (P : Mask (toList v)) → EPRFamily (tensorAlgebra k)
eprFamilyMask v P = record
  { E = Eo v P ; E-mono = mono v P ; E-mul = mul v P ; E-mul⁻ = mul⁻ v P ; E-one = one v P ; E-one⁻ = one⁻ v P }

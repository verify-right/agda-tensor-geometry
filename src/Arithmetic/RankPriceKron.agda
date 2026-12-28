{-# OPTIONS --safe --without-K #-}
-- The rank price is multiplicative on legwise Kronecker products of nonzero tensors, hence on powers.
--
--   price y₃ (kron z S T) = price y S ∙ price y₂ T                (`kron-price`, Eto Def 3.2 (mul))
--   price (power T k)     = k × price T                            (`power-price`)
--
-- At each site s the selection of the legs placed at s is carried along the zip (`selZ₂`, `selZ₃`), so
-- `Arithmetic.TensorFlatteningKron.rank-kron` gives rk (kron S T) = rk S · rk T, and the unit price
-- ι (m · n) = ι m ∙ ι n (`Arithmetic.ProductCarrier.ι-∙`) turns the product of ranks into the product ∙.
module Arithmetic.RankPriceKron where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n; _^_) renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (≤-antisym; ≤-reflexive)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc; cast)
open import Data.Fin.Properties using (any?)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Tensor.Index using (Shape; Index)
open import Tensor.Legwise using (Zip; end; leg; power-step; pairIx; unpair-pairIx)
import Tensor.Legwise
open import Arithmetic.ProductCarrier using (M; _∙_; ι; ι-∙; ι-mono; ∙-mono; ∙-comm; ∙-assoc)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.TensorFlattening using (QS; Sel; rk; rk-cert; size; inS)
open import Arithmetic.TensorFlatteningKron using (zsel₂; zsel₃; rank-kron)
open import Arithmetic.TensorFlatteningPure using (rk-entry)
open import Arithmetic.RationalRankKronecker using (*-nonzero)
open import Arithmetic.RationalRankEntry using (rank-rows)
open import Arithmetic.RationalRankBound using (rank-bound)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.RankPricePlacement
open import Arithmetic.RankPrice
open import Tensor.Finite QS using (Tensor)
open Tensor.Legwise.Ops QS using (kron; power)
import Algebra.Bundles
open import Algebra.Properties.CommutativeSemigroup (Algebra.Bundles.CommutativeMonoid.commutativeSemigroup M) using (medial)
  
------------------------------------------------------------------------
-- Nonzero tensors, constructively

HasEntry : ∀ {ds} → Tensor ds → Set
HasEntry {ds} T = ∃ λ (x : Index ds) → T x ≢ 0ℚ

nonzero? : ∀ ds (T : Tensor ds) → Dec (HasEntry T)
nonzero? [] T with T tt Q.≟ 0ℚ
... | yes p = no (λ { (tt , nz) → nz p })
... | no nz = yes (tt , nz)
nonzero? (d ∷ ds) T with any? {n = d} (λ i → nonzero? ds (λ is → T (i , is)))
... | yes (i , x , nz) = yes ((i , x) , nz)
... | no ¬e = no (λ { ((i , x) , nz) → ¬e (i , x , nz) })

-- Not all entries zero: some entry is nonzero.
entry-of : ∀ {ds} (T : Tensor ds) → ¬ (∀ x → T x ≡ 0ℚ) → HasEntry T
entry-of {ds} T nz with nonzero? ds T
... | yes e = e
... | no ¬e = ⊥-elim (nz (λ x → decide x))
  where
  decide : ∀ x → T x ≡ 0ℚ
  decide x with T x Q.≟ 0ℚ
  ... | yes p = p
  ... | no q = ⊥-elim (¬e (x , q))


kron-entry : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {S : Tensor ds} {T : Tensor es} →
  HasEntry S → HasEntry T → HasEntry (kron z S T)
kron-entry z {S} {T} (x , nx) (y , ny) = pairIx z x y , λ e → *-nonzero nx ny
  (trans (sym (cong (λ p → S (proj₁ p) * T (proj₂ p)) (unpair-pairIx z x y))) e)

------------------------------------------------------------------------
-- The product of four unit prices

ι-mul : ∀ m n → 1 ≤ m → 1 ≤ n → ι m ∙ ι n ≡ ι (m ×ₙ n)
ι-mul (suc m) (suc n) _ _ = ι-∙ (suc m) (suc n)

P-split : ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ →
  ((x₁ ∙ y₁) ∙ ((x₂ ∙ y₂) ∙ ((x₃ ∙ y₃) ∙ (x₄ ∙ y₄)))) ≡ ((x₁ ∙ (x₂ ∙ (x₃ ∙ x₄))) ∙ (y₁ ∙ (y₂ ∙ (y₃ ∙ y₄))))
P-split x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ =
  trans (cong ((x₁ ∙ y₁) ∙_) (trans (cong ((x₂ ∙ y₂) ∙_) (medial x₃ y₃ x₄ y₄)) (medial x₂ y₂ (x₃ ∙ x₄) (y₃ ∙ y₄))))
    (medial x₁ y₁ (x₂ ∙ (x₃ ∙ x₄)) (y₂ ∙ (y₃ ∙ y₄)))

P-mul : ∀ {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄} → 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ m₃ → 1 ≤ m₄ →
  1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ n₃ → 1 ≤ n₄ →
  P (m₁ ×ₙ n₁) (m₂ ×ₙ n₂) (m₃ ×ₙ n₃) (m₄ ×ₙ n₄) ≡ P m₁ m₂ m₃ m₄ ∙ P n₁ n₂ n₃ n₄
P-mul {m₁} {m₂} {m₃} {m₄} {n₁} {n₂} {n₃} {n₄} p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ =
  trans (cong₄ (sym (ι-mul m₁ n₁ p₁ q₁)) (sym (ι-mul m₂ n₂ p₂ q₂)) (sym (ι-mul m₃ n₃ p₃ q₃)) (sym (ι-mul m₄ n₄ p₄ q₄)))
    (P-split (ι m₁) (ι m₂) (ι m₃) (ι m₄) (ι n₁) (ι n₂) (ι n₃) (ι n₄))
  where
  cong₄ : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄} → a₁ ≡ b₁ → a₂ ≡ b₂ → a₃ ≡ b₃ → a₄ ≡ b₄ →
    (a₁ ∙ (a₂ ∙ (a₃ ∙ a₄))) ≡ (b₁ ∙ (b₂ ∙ (b₃ ∙ b₄)))
  cong₄ refl refl refl refl = refl

------------------------------------------------------------------------
-- Multiplicativity

kron-price : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) (S : Tensor ds) (T : Tensor es)
  (y : Fin (length ds) → Site) (y₂ : Fin (length es) → Site) (y₃ : Fin (length fs) → Site) →
  (∀ k → y₂ k ≡ y (cast (lenZ₂ z) k)) → (∀ k → y₃ k ≡ y (cast (lenZ₃ z) k)) →
  HasEntry S → HasEntry T → price y₃ (kron z S T) ≡ price y S ∙ price y₂ T
kron-price {ds} {es} {fs} z S T y y₂ y₃ h₂ h₃ eS eT =
  trans (P-cong (site a) (site a′) (site b) (site b′))
    (P-mul (pos S eS a) (pos S eS a′) (pos S eS b) (pos S eS b′)
           (pos T eT a) (pos T eT a′) (pos T eT b) (pos T eT b′))
  where
  site : ∀ s → rk (selS fs s y₃) (kron z S T) ≡ rk (selS ds s y) S ×ₙ rk (selS es s y₂) T
  site s = trans (cong (λ c → rk c (kron z S T)) (selZ₃ z s y y₃ h₃))
    (trans (rank-kron z (selS ds s y) S T)
      (cong (rk (selS ds s y) S ×ₙ_) (cong (λ c → rk c T) (sym (selZ₂ z s y y₂ h₂)))))
  pos : ∀ {gs} (U : Tensor gs) → HasEntry U → ∀ {y′ : Fin (length gs) → Site} s → 1 ≤ rk (selS gs s y′) U
  pos U (x , nz) s = rk-entry _ U x nz

------------------------------------------------------------------------
-- Powers

one-index : ∀ ds → Index (map (_^ 0) ds)
one-index [] = tt
one-index (d ∷ ds) = zero , one-index ds

size-ones : ∀ ds (bs : Sel (map (_^ 0) ds)) → size (inS (map (_^ 0) ds) bs) ≡ 1
size-ones [] tt = refl
size-ones (d ∷ ds) (true , bs) = cong (1 ×ₙ_) (size-ones ds bs)
size-ones (d ∷ ds) (false , bs) = size-ones ds bs

-- The tensor power 0 is the constant 1 on dimension-1 legs, of flattening rank 1.
rk-power₀ : ∀ {ds} (T : Tensor ds) (bs : Sel (map (_^ 0) ds)) → rk bs (power T 0) ≡ 1
rk-power₀ {ds} T bs = ≤-antisym
  (subst (rk bs (power T 0) ≤_) (size-ones ds bs) (rank-rows (rk-cert bs (power T 0))))
  (rk-entry bs (power T 0) (one-index ds) (λ ()))

power-entry : ∀ {ds} (T : Tensor ds) → HasEntry T → ∀ k → HasEntry (power T k)
power-entry {ds} T e zero = one-index ds , λ ()
power-entry {ds} T e (suc k) = kron-entry (power-step ds k) e (power-entry T e k)

-- price (T^{⊗k}) = k × price T, at the placements pl (length ·).
power-price : ∀ (pl : ∀ n → Fin n → Site) {ds} (T : Tensor ds) → HasEntry T → ∀ k →
  price (pl (length (map (_^ k) ds))) (power T k) ≡ k × price (pl (length ds)) T
power-price pl {ds} T e zero = P-cong (rk-power₀ T _) (rk-power₀ T _) (rk-power₀ T _) (rk-power₀ T _)
power-price pl {ds} T e (suc k) = trans
  (kron-price (power-step ds k) T (power T k) (pl (length ds)) (pl (length (map (_^ k) ds)))
    (pl (length (map (_^ suc k) ds)))
    (λ i → castPl (lenZ₂ (power-step ds k)) pl i) (λ i → castPl (lenZ₃ (power-step ds k)) pl i)
    e (power-entry T e k))
  (cong (price (pl (length ds)) T ∙_) (power-price pl T e k))

------------------------------------------------------------------------
-- Zero tensors and the factors of a nonzero product

all-zero : ∀ {ds} (S : Tensor ds) → ¬ HasEntry S → ∀ x → S x ≡ 0ℚ
all-zero S ¬e x with S x Q.≟ 0ℚ
... | yes p = p
... | no q = ⊥-elim (¬e (x , q))

entry-kron₁ : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {S : Tensor ds} {T : Tensor es} →
  HasEntry (kron z S T) → HasEntry S
entry-kron₁ {ds} z {S} {T} (i , nz) with nonzero? ds S
... | yes e = e
... | no ¬e = ⊥-elim (nz (trans (cong (_* T (proj₂ (Tensor.Legwise.unpair z i))) (all-zero S ¬e (proj₁ (Tensor.Legwise.unpair z i)))) (Q.*-zeroˡ (T (proj₂ (Tensor.Legwise.unpair z i))))))

entry-kron₂ : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {S : Tensor ds} {T : Tensor es} →
  HasEntry (kron z S T) → HasEntry T
entry-kron₂ {es = es} z {S} {T} (i , nz) with nonzero? es T
... | yes e = e
... | no ¬e = ⊥-elim (nz (trans (cong (S (proj₁ (Tensor.Legwise.unpair z i)) *_) (all-zero T ¬e (proj₂ (Tensor.Legwise.unpair z i)))) (Q.*-zeroʳ (S (proj₁ (Tensor.Legwise.unpair z i))))))

-- A zero tensor has flattening rank 0: the zero matrix factors through Fin 0.
rk-zero : ∀ {ds} (bs : Sel ds) (T : Tensor ds) → (∀ x → T x ≡ 0ℚ) → rk bs T ≡ 0
rk-zero {ds} bs T z = ≤-antisym (rank-bound (rk-cert bs T) (λ i ()) (λ ()) (λ i j → sym (z _))) z≤n

------------------------------------------------------------------------
-- lower and upper

power-lower : ∀ (pl : ∀ n → Fin n → Site) {ds} (T : Tensor ds) k → HasEntry (power T (suc k)) →
  suc k × price (pl (length ds)) T ≡ price (pl (length (map (_^ suc k) ds))) (power T (suc k))
power-lower pl {ds} T k e = sym (power-price pl T (entry-kron₁ (power-step ds k) {T} {power T k} e) (suc k))

power-upper : ∀ (pl : ∀ n → Fin n → Site) {ds} (T : Tensor ds) k →
  price (pl (length (map (_^ suc k) ds))) (power T (suc k)) ≤ suc k × price (pl (length ds)) T
power-upper pl {ds} T k with nonzero? _ (power T (suc k))
... | yes e = ≤-reflexive (power-price pl T (entry-kron₁ (power-step ds k) {T} {power T k} e) (suc k))
... | no ¬e = subst (_≤ suc k × price (pl (length ds)) T) (sym zero-price) z≤n
  where
  zeros : (bs : Sel (map (_^ suc k) ds)) → rk bs (power T (suc k)) ≡ 0
  zeros bs = rk-zero bs (power T (suc k)) (all-zero (power T (suc k)) ¬e)
  zero-price : price (pl (length (map (_^ suc k) ds))) (power T (suc k)) ≡ 0
  zero-price = P-cong (zeros _) (zeros _) (zeros _) (zeros _)

{-# OPTIONS --safe --without-K #-}
-- The mean-width law of the rank price: copying the alphabet costs four unit prices.
--
--   price (⟨(n+1)^s⟩ ⊗ T) ≤ price T ∙ charge 4 (B s n),   s = number of legs of T minus one,
--
-- charge 4 m = ι ((m+1)^4).  The unit tensor ⟨m⟩ = Σ_{i<m} e_i^{⊗legs} is a sum of m pure tensors, so each flattening
-- has rank ≤ m (`Arithmetic.TensorFlatteningPure.rank-eval`); with `Arithmetic.TensorFlatteningKron.rank-kron`
-- every site pays a factor ι m, four sites in all.  T. Eto, *The Integers We Thought We Knew*, v1, Theorem 3.9 (mean-width
-- law) for a price with four rank factors, https://hexagonmath.org/pdf/2612.04265v1 .
module Arithmetic.RankPriceCopy where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; z≤n; _^_) renaming (_*_ to _×ₙ_)
open import Data.Nat.Properties using (*-monoˡ-≤; *-monoʳ-≤; ≤-trans; ≤-reflexive; ^-monoˡ-≤; m^n≢0; m^n>0)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.Fin.Base using (Fin; zero; suc; cast)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Tensor.Index using (Shape; Index)
open import Tensor.Legwise using (Zip; end; leg)
open import Arithmetic.ProductCarrier using (M; _∙_; ι; ι-mono; ∙-mono; ∙-comm; charge; suc-charge; ×-power; suc-ι; suc-inj; ι-∙; ∙-identityˡ)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B; closed)
open import Arithmetic.TensorFlattening using (QS; Sel; rk)
open import Arithmetic.TensorFlatteningKron using (zsel₂; zsel₃; rank-kron)
open import Arithmetic.TensorFlatteningPure using (rank-eval)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.RankPricePlacement
open import Arithmetic.RankPrice
open import Arithmetic.RankPriceKron using (P-split)
open import Arithmetic.CopyRestriction QS using (labels; copies; unit; diagonal; ⟨_⟩⊗_)
open import Tensor.Finite QS using (Tensor)

-- The selection of the copy labels follows the selection of the letters.
labsel : ∀ m {ds} → Sel ds → Sel (labels m ds)
labsel m {[]} tt = tt
labsel m {d ∷ ds} (t , bs) = t , labsel m bs

zsel₂-lab : ∀ m ds (bs : Sel ds) → zsel₂ (copies m ds) (labsel m bs) ≡ bs
zsel₂-lab m [] tt = refl
zsel₂-lab m (d ∷ ds) (t , bs) = cong (t ,_) (zsel₂-lab m ds bs)

selC : ∀ m ds s (y : Fin (length ds) → Site) (y₃ : Fin (length (map (m ×ₙ_) ds)) → Site) →
  (∀ k → y₃ k ≡ y (cast (length-map (m ×ₙ_) ds) k)) →
  selS (map (m ×ₙ_) ds) s y₃ ≡ zsel₃ (copies m ds) (labsel m (selS ds s y))
selC m [] s y y₃ h = refl
selC m (d ∷ ds) s y y₃ h = cong₂ _,_ (cong (λ t → isS t s) (h zero))
  (selC m ds s (λ k → y (suc k)) (λ k → y₃ (suc k)) (λ k → h (suc k)))

------------------------------------------------------------------------
-- One site

-- ι (m · r) ≤ ι m ∙ ι r for m ≥ 1.
ι-mul-≤ : ∀ m r → 1 ≤ m → ι (m ×ₙ r) ≤ ι m ∙ ι r
ι-mul-≤ m zero _ = subst (_≤ ι m ∙ ι 0) (sym (cong ι (*-zeroʳ-eq m))) z≤n
  where *-zeroʳ-eq : ∀ k → k ×ₙ 0 ≡ 0
        *-zeroʳ-eq zero = refl
        *-zeroʳ-eq (suc k) = *-zeroʳ-eq k
ι-mul-≤ (suc m) (suc r) _ = ≤-reflexive (sym (ι-∙ (suc m) (suc r)))

site-copy : ∀ m ds (T : Tensor ds) s (y : Fin (length ds) → Site) (y₃ : Fin (length (map (m ×ₙ_) ds)) → Site) →
  (∀ k → y₃ k ≡ y (cast (length-map (m ×ₙ_) ds) k)) →
  rk (selS (map (m ×ₙ_) ds) s y₃) (⟨ m ⟩⊗ T) ≤ m ×ₙ rk (selS ds s y) T
site-copy m ds T s y y₃ h = ≤-trans (≤-reflexive e) (*-monoˡ-≤ (rk (selS ds s y) T) (rank-eval bs′ (diagonal ds)))
  where
  bs′ = labsel m (selS ds s y)
  e : rk (selS (map (m ×ₙ_) ds) s y₃) (⟨ m ⟩⊗ T) ≡ rk bs′ (unit m ds) ×ₙ rk (selS ds s y) T
  e = trans (cong (λ c → rk c (⟨ m ⟩⊗ T)) (selC m ds s y y₃ h))
        (trans (rank-kron (copies m ds) bs′ (unit m ds) T)
          (cong (rk bs′ (unit m ds) ×ₙ_) (cong (λ c → rk c T) (zsel₂-lab m ds (selS ds s y)))))

P-mul-≤ : ∀ m r₁ r₂ r₃ r₄ → 1 ≤ m →
  P (m ×ₙ r₁) (m ×ₙ r₂) (m ×ₙ r₃) (m ×ₙ r₄) ≤ P m m m m ∙ P r₁ r₂ r₃ r₄
P-mul-≤ m r₁ r₂ r₃ r₄ p = ≤-trans
  (∙-mono (ι-mul-≤ m r₁ p) (∙-mono (ι-mul-≤ m r₂ p) (∙-mono (ι-mul-≤ m r₃ p) (ι-mul-≤ m r₄ p))))
  (≤-reflexive (P-split (ι m) (ι m) (ι m) (ι m) (ι r₁) (ι r₂) (ι r₃) (ι r₄)))

-- price (⟨m⟩ ⊗ T) ≤ P m m m m ∙ price T.
copy-price : ∀ m ds (T : Tensor ds) (y : Fin (length ds) → Site) (y₃ : Fin (length (map (m ×ₙ_) ds)) → Site) →
  (∀ k → y₃ k ≡ y (cast (length-map (m ×ₙ_) ds) k)) → 1 ≤ m →
  price y₃ (⟨ m ⟩⊗ T) ≤ P m m m m ∙ price y T
copy-price m ds T y y₃ h p = ≤-trans
  (P-mono (site-copy m ds T a y y₃ h) (site-copy m ds T a′ y y₃ h) (site-copy m ds T b y y₃ h) (site-copy m ds T b′ y y₃ h))
  (P-mul-≤ m _ _ _ _ p)

-- Four unit prices of the alphabet (n+1)^s cost charge 4 (B s n).
four-charge : ∀ s n → P (suc n ^ s) (suc n ^ s) (suc n ^ s) (suc n ^ s) ≡ charge 4 (B s n)
four-charge s n = suc-inj (trans (cong suc four-eq) (trans (×-power 4 (ι m)) (trans (cong (_^ 4) (suc-ι m))
  (sym (trans (suc-charge 4 (B s n)) (cong (_^ 4) (closed s n)))))))
  where
  m = suc n ^ s
  instance _ = m^n≢0 (suc n) s
  four-eq : P m m m m ≡ 4 × ι m
  four-eq = cong (ι m ∙_) (cong (ι m ∙_) (cong (ι m ∙_) (sym (trans (∙-comm (ι m) 0) (∙-identityˡ (ι m))))))

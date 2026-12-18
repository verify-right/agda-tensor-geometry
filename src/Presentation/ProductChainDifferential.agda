{-# OPTIONS --safe --without-K #-}
-- The product differential preserves admissible values.
--
-- For the product arrangement of `ProductArrangementChains`, a chain is a family C(A, B) of n × p matrices over subsets
-- A of the first and B of the second index set. Its differential is (`ProductSubsets.differential`, entrywise)
--   (dC)(A, B) = Σ_{A′} D(A, A′) C(A′, B) + Σ_{A′} σ(A, A′) Σ_{B′} D(B, B′) C(A′, B′).
-- If every C(A, B) satisfies the constraints of A and B (`ProductConstrained`), so does every (dC)(A, B)
-- (`differential-admissible`): D(A, A′) = 0 unless A ⊆ A′ (`DeletionMatrix.D-sup`) and σ(A, A′) = 0 unless A = A′
-- (`σ-sup`), so each nonzero term is a value admissible for a superset of the constraints, and the constraint
-- predicates are closed under zero, sums and scalar multiples.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.ProductChainDifferential {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; dot-scale; dot-add)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; dot-sym)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-+ʳ; dot-congˡ)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (ProductConstrained)
open import Presentation.DeletionMatrix Field using (Subset; sumV; sumV-cong; D; D-sup)
open import Presentation.ProductSubsets Field using (σ)
open CommutativeRing Field using (0#; _+_; _*_; zeroˡ; zeroʳ; +-identityʳ)
open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-0#≈0#)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)

-- σ(A, A′) = 0 unless A and A′ agree.
σ-sup : ∀ {k} (W V : Subset k) i → lookup W i ≡ true → lookup V i ≡ false → σ W V ≡ 0#
σ-sup (true ∷ W) (false ∷ V) fz _ _ = refl
σ-sup (false ∷ W) (false ∷ V) (fs i) a b = σ-sup W V i a b
σ-sup (false ∷ W) (true ∷ V) (fs i) a b = refl
σ-sup (true ∷ W) (false ∷ V) (fs i) a b = refl
σ-sup (true ∷ W) (true ∷ V) (fs i) a b = trans (cong (CommutativeRing.-_ Field) (σ-sup W V i a b)) -0#≈0#

------------------------------------------------------------------------
-- Matrices as chains values: pointwise zero, sum and scalar multiple, and sums over subsets.
Mat : Set
Mat = Matrix n p

mzero : Mat
mzero _ _ = 0#
madd : Mat → Mat → Mat
madd X Y a b = X a b + Y a b
msc : Fin q → Mat → Mat
msc t X a b = t * X a b
msum : ∀ {k} → (Subset k → Mat) → Mat
msum g a b = sumV (λ W → g W a b)

-- A predicate on matrices closed under 0, + and scalar multiples (a scalar 0 needs no hypothesis).
record Closed (P : Mat → Set) : Set where
  field
    z : P mzero
    add : ∀ X Y → P X → P Y → P (madd X Y)
    sc : ∀ t X → (t ≡ 0# ⊎ P X) → P (msc t X)

msum-closed : ∀ {P} → Closed P → ∀ {k} (g : Subset k → Mat) → (∀ W → P (g W)) → P (msum g)
msum-closed cl {zero} g h = h []
msum-closed cl {suc k} g h = Closed.add cl _ _ (msum-closed cl (λ W → g (false ∷ W)) (λ W → h (false ∷ W)))
  (msum-closed cl (λ W → g (true ∷ W)) (λ W → h (true ∷ W)))

-- The differential, entrywise as in `ProductSubsets.differential`.
dC : (Subset m → Subset m′ → Mat) → Subset m → Subset m′ → Mat
dC C A B = madd (msum (λ A′ → msc (D A A′) (C A′ B)))
                (msum (λ A′ → msc (σ A A′) (msum (λ B′ → msc (D B B′) (C A′ B′)))))

diff-closed : ∀ {P} → Closed P → ∀ (C : Subset m → Subset m′ → Mat) (A : Subset m) (B : Subset m′) →
  (∀ A′ → D A A′ ≡ 0# ⊎ P (C A′ B)) →
  (∀ A′ → σ A A′ ≡ 0# ⊎ (∀ B′ → D B B′ ≡ 0# ⊎ P (C A′ B′))) → P (dC C A B)
diff-closed {P} cl C A B h1 h2 = Closed.add cl _ _
  (msum-closed cl _ (λ A′ → Closed.sc cl _ _ (h1 A′)))
  (msum-closed cl _ (λ A′ → Closed.sc cl _ _ (inner A′ (h2 A′))))
  where
  inner : ∀ A′ → (σ A A′ ≡ 0# ⊎ (∀ B′ → D B B′ ≡ 0# ⊎ P (C A′ B′))) → σ A A′ ≡ 0# ⊎ P (msum (λ B′ → msc (D B B′) (C A′ B′)))
  inner A′ (inj₁ e) = inj₁ e
  inner A′ (inj₂ h) = inj₂ (msum-closed cl _ (λ B′ → Closed.sc cl _ _ (h B′)))

------------------------------------------------------------------------
-- The constraint predicates.
Pl : Fin m → Mat → Set
Pl i X = ∀ a j → (Rs i ∙ X) a j ≡ 0#

Pr : Fin m′ → Mat → Set
Pr j X = ∀ a b → (X ∙ (Ss j ᵀ)) a b ≡ 0#

scale-right : ∀ {k} t (r x : Row k) → dot r (λ c → t * x c) ≡ t * dot r x
scale-right t r x = trans (dot-sym r _) (trans (dot-scale t x r) (cong (t *_) (dot-sym x r)))

by-zero : ∀ {P : Set} t (u : Fin q) → (t ≡ 0# ⊎ P) → (P → u ≡ 0#) → t * u ≡ 0#
by-zero t u (inj₁ e) _ = trans (cong (_* u) e) (zeroˡ u)
by-zero t u (inj₂ x) f = trans (cong (t *_) (f x)) (zeroʳ t)

Pl-closed : ∀ i → Closed (Pl i)
Pl-closed i = record
  { z = λ a j → dot-zeroVec (Rs i a)
  ; add = λ X Y hX hY a j → trans (dot-+ʳ (Rs i a) (λ c → X c j) (λ c → Y c j)) (trans (cong₂ _+_ (hX a j) (hY a j)) (+-identityʳ 0#))
  ; sc = λ t X h a j → trans (scale-right t (Rs i a) (λ c → X c j)) (by-zero t _ h (λ hx → hx a j)) }

Pr-closed : ∀ j → Closed (Pr j)
Pr-closed j = record
  { z = λ a b → dot-zeroRow (λ _ → 0#) (λ c → Ss j b c) (λ _ → refl)
  ; add = λ X Y hX hY a b → trans (dot-add (X a) (Y a) (λ c → Ss j b c)) (trans (cong₂ _+_ (hX a b) (hY a b)) (+-identityʳ 0#))
  ; sc = λ t X h a b → trans (dot-scale t (X a) (λ c → Ss j b c)) (by-zero t _ h (λ hx → hx a b)) }

-- The differential of an admissible chain is admissible.
differential-admissible : ∀ (C : Subset m → Subset m′ → Mat) → (∀ A B → ProductConstrained A B (C A B)) →
  ∀ A B → ProductConstrained A B (dC C A B)
differential-admissible C hC A B = left , right
  where
  left : ∀ i → lookup A i ≡ true → Pl i (dC C A B)
  left i ai = diff-closed (Pl-closed i) C A B h1 h2
    where
    h1 : ∀ A′ → D A A′ ≡ 0# ⊎ Pl i (C A′ B)
    h1 A′ with lookup A′ i in e
    ... | false = inj₁ (D-sup A A′ i ai e)
    ... | true = inj₂ (proj₁ (hC A′ B) i e)
    h2 : ∀ A′ → σ A A′ ≡ 0# ⊎ (∀ B′ → D B B′ ≡ 0# ⊎ Pl i (C A′ B′))
    h2 A′ with lookup A′ i in e
    ... | false = inj₁ (σ-sup A A′ i ai e)
    ... | true = inj₂ (λ B′ → inj₂ (proj₁ (hC A′ B′) i e))
  right : ∀ j → lookup B j ≡ true → Pr j (dC C A B)
  right j bj = diff-closed (Pr-closed j) C A B (λ A′ → inj₂ (proj₂ (hC A′ B) j bj)) h2
    where
    h2 : ∀ A′ → σ A A′ ≡ 0# ⊎ (∀ B′ → D B B′ ≡ 0# ⊎ Pr j (C A′ B′))
    h2 A′ = inj₂ (λ B′ → h3 B′)
      where
      h3 : ∀ B′ → D B B′ ≡ 0# ⊎ Pr j (C A′ B′)
      h3 B′ with lookup B′ j in e
      ... | false = inj₁ (D-sup B B′ j bj e)
      ... | true = inj₂ (proj₂ (hC A′ B′) j e)

------------------------------------------------------------------------
-- Coordinates. Admissible values at (A, B) are K_A c L_Bᵀ for a unique coefficient matrix c (`chain-values`), so the
-- differential transports to coefficients: d̂ c = coefficients (d (embed c)). The embedding commutes with the two
-- differentials (`embed-differential`), and d̂ c is the only coefficient family with this property (`chain-values`).
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU; chain-values; values-admissible)
import Presentation.TensorIntersection isField inverse nontrivial as TI
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)

-- Coefficient families: one matrix per (A, B), of the size of the kernel bases there.
Coef : Subset m → Subset m′ → Set
Coef A B = Matrix (TI.νR (stackU Rs A) (stackU Ss B)) (TI.νS (stackU Rs A) (stackU Ss B))

embedC : (∀ A B → Coef A B) → Subset m → Subset m′ → Mat
embedC c A B = TI.embed (stackU Rs A) (stackU Ss B) (c A B)

coefficient-differential : (∀ A B → Coef A B) → ∀ A B → Coef A B
coefficient-differential c A B = TI.coefficients (stackU Rs A) (stackU Ss B) (dC (embedC c) A B)

embed-differential : ∀ c A B → TI.embed (stackU Rs A) (stackU Ss B) (coefficient-differential c A B) ≈ dC (embedC c) A B
embed-differential c A B = chain-values A B (dC (embedC c) A B)
  (differential-admissible (embedC c) (λ A′ B′ → values-admissible A′ B′ (c A′ B′)) A B)

------------------------------------------------------------------------
-- Linearity of the coordinate map Φ X = (P·X)·Q′ (used with P = coordinates at (A, B) and Q′ = the transposed
-- coordinates), hence the coefficient differential is the D/σ-weighted sum of change-of-basis maps.
private
  Madd : ∀ {a b} → Matrix a b → Matrix a b → Matrix a b
  Madd X Y i j = X i j + Y i j
  Msc : ∀ {a b} → Fin q → Matrix a b → Matrix a b
  Msc t X i j = t * X i j
  Msum : ∀ {a b k} → (Subset k → Matrix a b) → Matrix a b
  Msum g i j = sumV (λ W → g W i j)

module _ {a b} (P : Matrix a n) (Q′ : Matrix p b) where
  Φ : Mat → Matrix a b
  Φ X = (P ∙ X) ∙ Q′

  Φ-add : ∀ X Y i j → Φ (madd X Y) i j ≡ Madd (Φ X) (Φ Y) i j
  Φ-add X Y i j = trans (dot-congˡ (λ l → (P ∙ madd X Y) i l) (λ l → (P ∙ X) i l + (P ∙ Y) i l) (λ l → Q′ l j)
      (λ l → dot-+ʳ (P i) (λ t → X t l) (λ t → Y t l)))
    (dot-add (λ l → (P ∙ X) i l) (λ l → (P ∙ Y) i l) (λ l → Q′ l j))

  Φ-sc : ∀ t X i j → Φ (msc t X) i j ≡ Msc t (Φ X) i j
  Φ-sc t X i j = trans (dot-congˡ (λ l → (P ∙ msc t X) i l) (λ l → t * (P ∙ X) i l) (λ l → Q′ l j)
      (λ l → scale-right t (P i) (λ u → X u l)))
    (dot-scale t (λ l → (P ∙ X) i l) (λ l → Q′ l j))

  Φ-sum : ∀ {k} (g : Subset k → Mat) i j → Φ (msum g) i j ≡ Msum (λ W → Φ (g W)) i j
  Φ-sum {zero} g i j = refl
  Φ-sum {suc k} g i j = trans (Φ-add (msum (λ W → g (false ∷ W))) (msum (λ W → g (true ∷ W))) i j)
    (cong₂ _+_ (Φ-sum (λ W → g (false ∷ W)) i j) (Φ-sum (λ W → g (true ∷ W)) i j))

open import LinearAlgebra.KernelBasis isField inverse nontrivial using (Coord)

-- The coordinates at (A, B) are Φ with these matrices (by definition of `TensorIntersection.coefficients`).
Θ : ∀ A B A′ B′ → Coef A′ B′ → Coef A B
Θ A B A′ B′ c′ = TI.coefficients (stackU Rs A) (stackU Ss B) (TI.embed (stackU Rs A′) (stackU Ss B′) c′)

-- The coefficient differential is the D/σ-weighted sum of the change-of-basis maps Θ (coefficients at (A, B) of the
-- basis expansions at (A′, B′)): entrywise,
--   (d̂c)(A,B) = Σ_{A′} D(A,A′) Θ_{(A,B)←(A′,B)} c(A′,B) + Σ_{A′} σ(A,A′) Σ_{B′} D(B,B′) Θ_{(A,B)←(A′,B′)} c(A′,B′).
coefficient-differential-sum : ∀ (c : ∀ A B → Coef A B) (A : Subset m) (B : Subset m′) i j →
  coefficient-differential c A B i j ≡
    sumV (λ A′ → D A A′ * Θ A B A′ B (c A′ B) i j) + sumV (λ A′ → σ A A′ * sumV (λ B′ → D B B′ * Θ A B A′ B′ (c A′ B′) i j))
coefficient-differential-sum c A B i j =
  trans (Φ-add P Q′ (msum (λ A′ → msc (D A A′) (embedC c A′ B))) (msum (λ A′ → msc (σ A A′) (msum (λ B′ → msc (D B B′) (embedC c A′ B′))))) i j)
    (cong₂ _+_
      (trans (Φ-sum P Q′ (λ A′ → msc (D A A′) (embedC c A′ B)) i j) (sumV-cong (λ A′ → Φ-sc P Q′ (D A A′) (embedC c A′ B) i j)))
      (trans (Φ-sum P Q′ (λ A′ → msc (σ A A′) (msum (λ B′ → msc (D B B′) (embedC c A′ B′)))) i j)
        (sumV-cong (λ A′ → trans (Φ-sc P Q′ (σ A A′) _ i j)
          (cong (σ A A′ *_) (trans (Φ-sum P Q′ (λ B′ → msc (D B B′) (embedC c A′ B′)) i j) (sumV-cong (λ B′ → Φ-sc P Q′ (D B B′) (embedC c A′ B′) i j))))))))
  where
  P = Coord (stackU Rs A)
  Q′ = Coord ((stackU Ss B ᵀ) ᵀ) ᵀ

-- Θ is a two-sided matrix product: Θ c = T c Ũ with T = Coord_A · K_{A′} (rows) and Ũ = K_{B′}ᵀ · Coord_Bᵀ (columns).
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (≈-sym; ≈-trans; ∙-assoc; ∙-congˡ)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)

Θ-factor : ∀ A B A′ B′ (c′ : Coef A′ B′) →
  Θ A B A′ B′ c′ ≈
  ((Coord (stackU Rs A) ∙ K (stackU Rs A′)) ∙ c′) ∙ ((K ((stackU Ss B′ ᵀ) ᵀ) ᵀ) ∙ (Coord ((stackU Ss B ᵀ) ᵀ) ᵀ))
Θ-factor A B A′ B′ c′ =
  ≈-trans (∙-congˡ Q′ (≈-sym (∙-assoc P (K1 ∙ c′) (K2 ᵀ))))
  (≈-trans (∙-assoc (P ∙ (K1 ∙ c′)) (K2 ᵀ) Q′)
           (∙-congˡ ((K2 ᵀ) ∙ Q′) (≈-sym (∙-assoc P K1 c′))))
  where
  P = Coord (stackU Rs A)
  K1 = K (stackU Rs A′)
  K2 = K ((stackU Ss B′ ᵀ) ᵀ)
  Q′ = Coord ((stackU Ss B ᵀ) ᵀ) ᵀ

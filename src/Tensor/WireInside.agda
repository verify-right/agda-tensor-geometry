{-# OPTIONS --safe --without-K #-}
-- Flattening rank of a wire inside a tensor with other legs, across any set of legs.
--
-- A tensor with legs r₁ … r_k, each either an end of the wire (dimension m) or a dummy leg (dimension 1),
-- exactly two being ends, has the entries  W(x) = δ(x_p, x_q)  where p, q are the ends.  For a set N of legs
-- (a `Mask`, not necessarily a prefix) the cut rank `rankCut N W` is
--
--   m ^ (sep a b),   a, b the sides (selected or not) of the two ends,
--
-- that is m if N separates the ends and 1 otherwise (`rank-wire-inside`, for m ≥ 1).  The proof reads off
-- the sides of the ends (`sides`):
--   upper bound  rank ≤ number of rows and ≤ number of columns of the flattening, which are m ^ (selected ends)
--                and m ^ (unselected ends) (`size-sel`, `size-unsel`);
--   lower bound  a submatrix of the flattening is the identity of size m, resp. 1 (`rank-lower`): the entry at the
--                index with value i on the selected ends and j on the unselected ends is δ(i, j).
-- Together with `Arithmetic.FourPointCondition` the six wires of a four-leg tensor have cut ranks satisfying the
-- four-point condition for every 2-colouring (`rank-wire-inside-four-point`).
-- Source: head comment of `New/Seed/Main.lean` (wires and four-point condition); flattening ranks:
-- Strassen, "The asymptotic spectrum of tensors" (1988), doi:10.1515/crll.1988.384.102.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.WireInside {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _*_; _^_; _⊔_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (does)
import Relation.Nullary
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
import LinearAlgebra.RankTranspose isField inverse nontrivial as RT
open import Tensor.IndexFin using (size)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; factor-flatten)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor; Index; sum; sum-cong-≋)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring Field) using (Factor; left; right; equal)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Field) using (cat; ⊗-cat)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape using (Sel; Unsel; mergeT)
open import Tensor.LegContractionRank isField inverse nontrivial using (rankCut; view; view-cat)
open import Arithmetic.FourPointCondition using (p₀; p₁; p₂; p₃; sep; cut; cut-four-point; four-point-pow)

-- Shapes: true = end of the wire (dimension m), false = dummy leg (dimension 1).
shape : ℕ → List Bool → List ℕ
shape m [] = []
shape m (true ∷ r) = m ∷ shape m r
shape m (false ∷ r) = 1 ∷ shape m r

ends : ∀ m r → Index (shape m r) → List (Fin m)
ends m [] tt = []
ends m (true ∷ r) (i , is) = i ∷ ends m r is
ends m (false ∷ r) (_ , is) = ends m r is

δ₂ : ∀ {m} → List (Fin m) → Fin q
δ₂ (i ∷ j ∷ []) = if does (i ≟ j) then 𝟙 else 𝟘
δ₂ _ = 𝟘

wireT : ∀ m r → Tensor (shape m r)
wireT m r x = δ₂ (ends m r x)

-- Which side each end lies on.
sides : ∀ m r → Mask (shape m r) → List Bool
sides m [] _ = []
sides m (true ∷ r) (b , N) = b ∷ sides m r N
sides m (false ∷ r) (_ , N) = sides m r N

-- The index with value i on the selected ends, j on the unselected ends, and 0 on dummy legs.
selPick : ∀ {n} r (N : Mask (shape (suc n) r)) → Fin (suc n) → Index (Sel (shape (suc n) r) N)
selPick [] N i = tt
selPick (true ∷ r) (true , N) i = i , selPick r N i
selPick (true ∷ r) (false , N) i = selPick r N i
selPick (false ∷ r) (true , N) i = Fin.zero , selPick r N i
selPick (false ∷ r) (false , N) i = selPick r N i

unPick : ∀ {n} r (N : Mask (shape (suc n) r)) → Fin (suc n) → Index (Unsel (shape (suc n) r) N)
unPick [] N j = tt
unPick (true ∷ r) (true , N) j = unPick r N j
unPick (true ∷ r) (false , N) j = j , unPick r N j
unPick (false ∷ r) (true , N) j = unPick r N j
unPick (false ∷ r) (false , N) j = Fin.zero , unPick r N j

labels : ∀ {m} → List Bool → Fin m → Fin m → List (Fin m)
labels s i j = map (λ b → if b then i else j) s

ends-merge : ∀ {n} r (N : Mask (shape (suc n) r)) i j →
  ends (suc n) r (mergeT N (selPick r N i) (unPick r N j)) ≡ labels (sides (suc n) r N) i j
ends-merge [] N i j = refl
ends-merge (true ∷ r) (true , N) i j = cong (i ∷_) (ends-merge r N i j)
ends-merge (true ∷ r) (false , N) i j = cong (j ∷_) (ends-merge r N i j)
ends-merge (false ∷ r) (true , N) i j = ends-merge r N i j
ends-merge (false ∷ r) (false , N) i j = ends-merge r N i j

entry : ∀ {n} r (N : Mask (shape (suc n) r)) i j →
  wireT (suc n) r (mergeT N (selPick r N i) (unPick r N j)) ≡ δ₂ (labels (sides (suc n) r N) i j)
entry r N i j = cong δ₂ (ends-merge r N i j)

-- Lower bound: a submatrix of the flattening is an identity matrix.
rank-lower : ∀ {ds} (N : Mask ds) (T : Tensor ds) k
  (π : Fin k → Index (Sel ds N)) (σ : Fin k → Index (Unsel ds N)) →
  (∀ i j → T (mergeT N (π i) (σ j)) ≡ RT.Id k i j) → k ≤ rankCut N T
rank-lower {ds} N T k π σ sub = go (Solve.rank (flatten {Sel ds N} {Unsel ds N} (view N T))) (factor-flatten {Sel ds N} {Unsel ds N} (view N T))
  where
  go : ∀ r → Factor {Sel ds N} {Unsel ds N} r (view N T) → k ≤ r
  go r F = subst (_≤ r) (RT.rank-identity k) (subst (_≤ r) (sym (RT.rank-cong {M = RT.Id k} {M′ = X ∙ Y} eq)) (rank-through X Y))
    where
    X : Matrix k r
    X i l = left F l (π i)
    Y : Matrix r k
    Y l j = right F l (σ j)
    eq : ∀ i j → RT.Id k i j ≡ (X ∙ Y) i j
    eq i j = trans (sym (sub i j)) (trans (sym (view-cat N T (π i) (σ j)))
      (trans (equal F (cat (π i) (σ j))) (sum-cong-≋ {r} (λ l → ⊗-cat {Sel ds N} {Unsel ds N} (left F l) (right F l) (π i) (σ j)))))

-- Upper bounds: the numbers of rows and columns.
selCount unselCount : List Bool → ℕ
selCount [] = 0
selCount (true ∷ s) = suc (selCount s)
selCount (false ∷ s) = selCount s
unselCount [] = 0
unselCount (true ∷ s) = unselCount s
unselCount (false ∷ s) = suc (unselCount s)

size-sel : ∀ m r (N : Mask (shape m r)) → size (Sel (shape m r) N) ≡ m ^ selCount (sides m r N)
size-sel m [] N = refl
size-sel m (true ∷ r) (true , N) = cong (m *_) (size-sel m r N)
size-sel m (true ∷ r) (false , N) = size-sel m r N
size-sel m (false ∷ r) (true , N) = trans (NP.*-identityˡ _) (size-sel m r N)
size-sel m (false ∷ r) (false , N) = size-sel m r N

size-unsel : ∀ m r (N : Mask (shape m r)) → size (Unsel (shape m r) N) ≡ m ^ unselCount (sides m r N)
size-unsel m [] N = refl
size-unsel m (true ∷ r) (true , N) = size-unsel m r N
size-unsel m (true ∷ r) (false , N) = cong (m *_) (size-unsel m r N)
size-unsel m (false ∷ r) (true , N) = size-unsel m r N
size-unsel m (false ∷ r) (false , N) = trans (NP.*-identityˡ _) (size-unsel m r N)

rank-≤-sel : ∀ {ds} (N : Mask ds) (T : Tensor ds) → rankCut N T ≤ size (Sel ds N)
rank-≤-sel {ds} N T = rank≤rows (flatten {Sel ds N} {Unsel ds N} (view N T))

rank-≤-unsel : ∀ {ds} (N : Mask ds) (T : Tensor ds) → rankCut N T ≤ size (Unsel ds N)
rank-≤-unsel {ds} N T = RT.rank≤columns (flatten {Sel ds N} {Unsel ds N} (view N T))

-- The rank of the wire across N, by the sides a, b of its ends.
module _ {n} (r : List Bool) (N : Mask (shape (suc n) r)) where
  private
    M = suc n
    W = wireT M r

  ≤-by : ∀ {a b} → sides M r N ≡ (a ∷ b ∷ []) → rankCut N W ≤ M ^ sep a b
  ≤-by {a} {b} h = go a b (subst (λ s → size (Sel (shape M r) N) ≡ M ^ selCount s) h (size-sel M r N))
                              (subst (λ s → size (Unsel (shape M r) N) ≡ M ^ unselCount s) h (size-unsel M r N))
    where
    go : ∀ a b → size (Sel (shape M r) N) ≡ M ^ selCount (a ∷ b ∷ []) → size (Unsel (shape M r) N) ≡ M ^ unselCount (a ∷ b ∷ []) → rankCut N W ≤ M ^ sep a b
    go true true _ u = NP.≤-trans (rank-≤-unsel N W) (NP.≤-reflexive u)
    go false false e _ = NP.≤-trans (rank-≤-sel N W) (NP.≤-reflexive e)
    go true false e _ = NP.≤-trans (rank-≤-sel N W) (NP.≤-reflexive e)
    go false true _ u = NP.≤-trans (rank-≤-unsel N W) (NP.≤-reflexive u)

  -- Lower bounds.
  private
    δ-self : ∀ (i : Fin M) → (if does (i ≟ i) then 𝟙 else 𝟘) ≡ 𝟙
    δ-self i with i ≟ i
    ... | Relation.Nullary.yes _ = refl
    ... | Relation.Nullary.no ¬p = ⊥-elim (¬p refl)

  private
    dsym : ∀ (i j : Fin M) → does (j ≟ i) ≡ does (i ≟ j)
    dsym i j with i ≟ j | j ≟ i
    ... | Relation.Nullary.yes _ | Relation.Nullary.yes _ = refl
    ... | Relation.Nullary.no _ | Relation.Nullary.no _ = refl
    ... | Relation.Nullary.yes p | Relation.Nullary.no ¬q = ⊥-elim (¬q (sym p))
    ... | Relation.Nullary.no ¬p | Relation.Nullary.yes q = ⊥-elim (¬p (sym q))

    same : ∀ c → δ₂ (labels (c ∷ c ∷ []) (Fin.zero {n}) (Fin.zero {n})) ≡ 𝟙
    same true = δ-self Fin.zero
    same false = δ-self Fin.zero

    entry-at : ∀ {s} → sides M r N ≡ s → ∀ i j →
      wireT M r (mergeT N (selPick r N i) (unPick r N j)) ≡ δ₂ (labels s i j)
    entry-at h i j = trans (entry r N i j) (cong (λ s → δ₂ (labels s i j)) h)

  ≥-by : ∀ a b → sides M r N ≡ (a ∷ b ∷ []) → M ^ sep a b ≤ rankCut N W
  ≥-by true true h = rank-lower N W 1 (λ _ → selPick r N Fin.zero) (λ _ → unPick r N Fin.zero)
    (λ { Fin.zero Fin.zero → trans (entry-at h Fin.zero Fin.zero) (same true) })
  ≥-by false false h = rank-lower N W 1 (λ _ → selPick r N Fin.zero) (λ _ → unPick r N Fin.zero)
    (λ { Fin.zero Fin.zero → trans (entry-at h Fin.zero Fin.zero) (same false) })
  ≥-by true false h = NP.≤-trans (NP.≤-reflexive (NP.^-identityʳ M))
    (rank-lower N W M (selPick r N) (unPick r N) (λ i j → entry-at h i j))
  ≥-by false true h = NP.≤-trans (NP.≤-reflexive (NP.^-identityʳ M))
    (rank-lower N W M (selPick r N) (unPick r N) (λ i j → trans (entry-at h i j) (cong (λ b → if b then 𝟙 else 𝟘) (dsym i j))))

  -- The cut rank of a wire whose ends lie on sides a and b.
  rank-wire-inside : ∀ a b → sides M r N ≡ (a ∷ b ∷ []) → rankCut N W ≡ M ^ sep a b
  rank-wire-inside a b h = NP.≤-antisym (≤-by h) (≥-by a b h)

-- The six wires of a four-leg tensor (the ends are the legs marked true) and a 2-colouring c of the legs.
r₀₁ r₀₂ r₀₃ r₁₂ r₁₃ r₂₃ : List Bool
r₀₁ = true ∷ true ∷ false ∷ false ∷ []
r₀₂ = true ∷ false ∷ true ∷ false ∷ []
r₀₃ = true ∷ false ∷ false ∷ true ∷ []
r₁₂ = false ∷ true ∷ true ∷ false ∷ []
r₁₃ = false ∷ true ∷ false ∷ true ∷ []
r₂₃ = false ∷ false ∷ true ∷ true ∷ []

-- The cut rank of each wire across the legs coloured true is m ^ cut, so the ranks satisfy the four-point condition.
rank-wire-inside-four-point : ∀ n (c : Fin 4 → Bool) →

  rankCut (c p₀ , c p₁ , c p₂ , c p₃ , tt) (wireT (suc n) r₀₂) * rankCut (c p₀ , c p₁ , c p₂ , c p₃ , tt) (wireT (suc n) r₁₃)
    ≤ (rankCut (c p₀ , c p₁ , c p₂ , c p₃ , tt) (wireT (suc n) r₀₁) * rankCut (c p₀ , c p₁ , c p₂ , c p₃ , tt) (wireT (suc n) r₂₃))
      ⊔ (rankCut (c p₀ , c p₁ , c p₂ , c p₃ , tt) (wireT (suc n) r₀₃) * rankCut (c p₀ , c p₁ , c p₂ , c p₃ , tt) (wireT (suc n) r₁₂))
rank-wire-inside-four-point n c
  rewrite rank-wire-inside {n} r₀₂ (c p₀ , c p₁ , c p₂ , c p₃ , tt) (c p₀) (c p₂) refl
        | rank-wire-inside {n} r₁₃ (c p₀ , c p₁ , c p₂ , c p₃ , tt) (c p₁) (c p₃) refl
        | rank-wire-inside {n} r₀₁ (c p₀ , c p₁ , c p₂ , c p₃ , tt) (c p₀) (c p₁) refl
        | rank-wire-inside {n} r₂₃ (c p₀ , c p₁ , c p₂ , c p₃ , tt) (c p₂) (c p₃) refl
        | rank-wire-inside {n} r₀₃ (c p₀ , c p₁ , c p₂ , c p₃ , tt) (c p₀) (c p₃) refl
        | rank-wire-inside {n} r₁₂ (c p₀ , c p₁ , c p₂ , c p₃ , tt) (c p₁) (c p₂) refl
  = four-point-pow (suc n) (cut c) (s≤s z≤n) (cut-four-point c)

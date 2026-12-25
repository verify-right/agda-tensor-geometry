{-# OPTIONS --safe --without-K #-}
-- Rank of a direct sum is at least the sum of the ranks.
--
-- Matrix level (`rank-diag-≤`): if a matrix M has rows fl x, fr x′ and columns gl y, gr y′ whose
-- four blocks are A, 0, 0, B, then M contains diag A B as a row and column selection, so
--   rank A + rank B ≤ rank M.
--
-- Tensor level (`rank-flatten-direct-≥`): for T on ds ++ es and U on ds′ ++ es′, with legwise sums zl on the
-- left parties and zr on the right parties of the cut, both sides nonempty,
--   rank (flatten T) + rank (flatten U) ≤ rank (flatten (direct (zip-++ zl zr) T U)).
-- The all-left rows and columns see T, the all-right ones see U, and mixed entries vanish
-- (`Arithmetic.DirectEntry`).  Both sides must be nonempty: with an empty side no entry is mixed.
-- Matrix lemma uses `rank-diag` (Tensor.CutSpectrum) and `reindex-rank` (Tensor.CutFlattenProduct).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenSum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_; _+_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Matrix.BlockCat (CommutativeRing.semiring Field) using (fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; hcat)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import Tensor.CutFlattenProduct isField inverse nontrivial using (reindex-rank)
open import Tensor.CutSpectrum isField inverse nontrivial using (diag; rank-diag)

module _ {m n a b c d} (M : Matrix m n) (A : Matrix a b) (B : Matrix c d)
  (fl : Fin a → Fin m) (fr : Fin c → Fin m) (gl : Fin b → Fin n) (gr : Fin d → Fin n)
  (ll : ∀ x y → M (fl x) (gl y) ≡ A x y) (rr : ∀ x y → M (fr x) (gr y) ≡ B x y)
  (lr : ∀ x y → M (fl x) (gr y) ≡ 𝟘) (rl : ∀ x y → M (fr x) (gl y) ≡ 𝟘) where

  private
    f : Fin (a + c) → Fin m
    f i = [ fl , fr ]′ (splitAt a i)
    g : Fin (b + d) → Fin n
    g j = [ gl , gr ]′ (splitAt b j)
    f-l : ∀ x → f (x ↑ˡ c) ≡ fl x
    f-l x rewrite splitAt-↑ˡ a x c = refl
    f-r : ∀ x → f (a ↑ʳ x) ≡ fr x
    f-r x rewrite splitAt-↑ʳ a c x = refl
    g-l : ∀ y → g (y ↑ˡ d) ≡ gl y
    g-l y rewrite splitAt-↑ˡ b y d = refl
    g-r : ∀ y → g (b ↑ʳ y) ≡ gr y
    g-r y rewrite splitAt-↑ʳ b d y = refl

    T : Matrix a (b + d)
    T = hcat A (KR.O {a} {d})
    Bt : Matrix c (b + d)
    Bt = hcat (KR.O {c} {b}) B
    diag-ll : ∀ x y → diag A B (x ↑ˡ c) (y ↑ˡ d) ≡ A x y
    diag-ll x y = trans (vcat-↑ˡ T Bt x _) (hcat-↑ˡ A (KR.O {a} {d}) x y)
    diag-lr : ∀ x y → diag A B (x ↑ˡ c) (b ↑ʳ y) ≡ 𝟘
    diag-lr x y = trans (vcat-↑ˡ T Bt x _) (hcat-↑ʳ A (KR.O {a} {d}) x y)
    diag-rl : ∀ x y → diag A B (a ↑ʳ x) (y ↑ˡ d) ≡ 𝟘
    diag-rl x y = trans (vcat-↑ʳ T Bt x _) (hcat-↑ˡ (KR.O {c} {b}) B x y)
    diag-rr : ∀ x y → diag A B (a ↑ʳ x) (b ↑ʳ y) ≡ B x y
    diag-rr x y = trans (vcat-↑ʳ T Bt x _) (hcat-↑ʳ (KR.O {c} {b}) B x y)

    sel≈diag : (λ i j → M (f i) (g j)) ≈ diag A B
    sel≈diag = λ i j → fin-cases a c (λ i → M (f i) (g j) ≡ diag A B i j)
      (λ x → fin-cases b d (λ j → M (f (x ↑ˡ c)) (g j) ≡ diag A B (x ↑ˡ c) j)
        (λ y → trans (cong₂ M (f-l x) (g-l y)) (trans (ll x y) (sym (diag-ll x y))))
        (λ y → trans (cong₂ M (f-l x) (g-r y)) (trans (lr x y) (sym (diag-lr x y)))) j)
      (λ x → fin-cases b d (λ j → M (f (a ↑ʳ x)) (g j) ≡ diag A B (a ↑ʳ x) j)
        (λ y → trans (cong₂ M (f-r x) (g-l y)) (trans (rl x y) (sym (diag-rl x y))))
        (λ y → trans (cong₂ M (f-r x) (g-r y)) (trans (rr x y) (sym (diag-rr x y)))) j) i

  rank-diag-≤ : Solve.rank A + Solve.rank B ≤ Solve.rank M
  rank-diag-≤ = ≤-trans (≤-reflexive (sym (rank-diag A B)))
    (≤-trans (≤-reflexive (sym (rank-cong sel≈diag))) (reindex-rank f g M))

------------------------------------------------------------------------
-- Direct sums of tensors across a cut

open import Data.Nat.Base using () renaming (_+_ to _+ₙ_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Tensor.Legwise using (Zip; end; leg)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor; Index)
open import Tensor.CutRankProduct (CommutativeRing.commutativeSemiring Field) using (cat)
open import Arithmetic.DirectEntry (CommutativeRing.commutativeSemiring Field)
  using (inl; inr; HasLeft; HasRight; here; there; inl-left; inr-right; direct-inl; direct-inr; direct-mixed)
open Tensor.Legwise.Ops (CommutativeRing.commutativeSemiring Field) using (direct)

-- Legwise sums on the two sides of a cut give a legwise sum on the concatenated shape.
zip-++ : ∀ {ds ds′ fs es es′ gs} → Zip _+ₙ_ ds ds′ fs → Zip _+ₙ_ es es′ gs →
  Zip _+ₙ_ (ds ++ es) (ds′ ++ es′) (fs ++ gs)
zip-++ end zr = zr
zip-++ (leg zl) zr = leg (zip-++ zl zr)

inl-cat : ∀ {ds ds′ fs es es′ gs} (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs) x y →
  inl (zip-++ zl zr) (cat x y) ≡ cat (inl zl x) (inl zr y)
inl-cat end zr tt y = refl
inl-cat (leg zl) zr (i , is) y = cong (_ ,_) (inl-cat zl zr is y)

inr-cat : ∀ {ds ds′ fs es es′ gs} (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs) x y →
  inr (zip-++ zl zr) (cat x y) ≡ cat (inr zl x) (inr zr y)
inr-cat end zr tt y = refl
inr-cat (leg zl) zr (i , is) y = cong (_ ,_) (inr-cat zl zr is y)

left-cat : ∀ {ds ds′ fs es es′ gs} (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs) {x} y →
  HasLeft zl x → HasLeft (zip-++ zl zr) (cat x y)
left-cat (leg zl) zr y (here e) = here e
left-cat (leg zl) zr y (there h) = there (left-cat zl zr y h)

right-cat : ∀ {ds ds′ fs es es′ gs} (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs) x {y} →
  HasRight zr y → HasRight (zip-++ zl zr) (cat x y)
right-cat end zr tt h = h
right-cat (leg zl) zr (i , is) h = there (right-cat zl zr is h)

right-cat′ : ∀ {ds ds′ fs es es′ gs} (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs) {x} y →
  HasRight zl x → HasRight (zip-++ zl zr) (cat x y)
right-cat′ (leg zl) zr y (here e) = here e
right-cat′ (leg zl) zr y (there h) = there (right-cat′ zl zr y h)

left-cat′ : ∀ {ds ds′ fs es es′ gs} (zl : Zip _+ₙ_ ds ds′ fs) (zr : Zip _+ₙ_ es es′ gs) x {y} →
  HasLeft zr y → HasLeft (zip-++ zl zr) (cat x y)
left-cat′ end zr tt h = h
left-cat′ (leg zl) zr (i , is) h = there (left-cat′ zl zr is h)

flatten-ix : ∀ {ds es} (S : Tensor (ds ++ es)) a b → flatten {ds} {es} S (ix ds a) (ix es b) ≡ S (cat a b)
flatten-ix {ds} {es} S a b = cong₂ (λ u v → S (cat u v)) (enum-ix ds a) (enum-ix es b)


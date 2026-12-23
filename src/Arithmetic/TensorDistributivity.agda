{-# OPTIONS --safe --without-K #-}
-- The Kronecker product of tensors distributes over the direct sum, in both restriction directions.
--
-- Shapes ds, es, fs are lists of leg dimensions: X ⊗ (Y ⊕ Z) has leg dimensions d·(e+f) and X⊗Y ⊕ X⊗Z has d·e + d·f.
-- A restriction is given by 0/1 selection matrices that send the block (a, b) with b in the Y block of
-- e+f to the block a·e + b of d·e + d·f, and likewise for Z (`σ→`, `σ←`).  Each direction is proved by
-- writing both sides as sums of mode products of X⊗Y and X⊗Z: X ⊗ (act L Y + act R Z) is a sum of two
-- products of X with a mode product, and `act-product` turns each into a mode product of X⊗Y or X⊗Z.
-- The selection matrices then compose to the block-inclusion matrices `left` and `right` of the direct sum.
--   `distribute`   X ⊗ (Y ⊕ Z) ≥ X⊗Y ⊕ X⊗Z
--   `factor`       X⊗Y ⊕ X⊗Z ≥ X ⊗ (Y ⊕ Z)
-- Distributivity of the tensor product over the direct sum is elementary; this is an explicit constructive witness
-- over any commutative semiring, for the legwise product and direct sum of Christandl–Vrana–Zuiddam,
-- J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorDistributivity {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_; _+_ to _+ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; splitAt-↑ˡ; splitAt-↑ʳ; splitAt⁻¹-↑ˡ; splitAt⁻¹-↑ʳ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂; uncurry; ∃)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong; cong₂; subst)
open import Tensor.Legwise using (Zip; end; leg)
open import Tensor.Finite R
open Tensor.Legwise.Ops R using (kron; direct; left; right)
open import Matrix.Kronecker R using (I-combine)
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.PartitionRankRestrict R using (act-+)
open import Arithmetic.RestrictionPower R using (product-maps; act-product)
open import Relation.Binary.Reasoning.Setoid setoid

-- Selection of the d·(e+f) coordinates by the two blocks of d·e + d·f.
σ→ : ∀ d e f → Fin (d ×ₙ e +ₙ d ×ₙ f) → Fin (d ×ₙ (e +ₙ f))
σ→ d e f y = [_,_] (λ u → combine (proj₁ (remQuot {d} e u)) (proj₂ (remQuot {d} e u) ↑ˡ f))
                   (λ v → combine (proj₁ (remQuot {d} f v)) (e ↑ʳ proj₂ (remQuot {d} f v))) (splitAt (d ×ₙ e) y)
  where open import Data.Sum.Base using ([_,_])

σ←′ : ∀ d e f → Fin d → Fin (e +ₙ f) → Fin (d ×ₙ e +ₙ d ×ₙ f)
σ←′ d e f a w = [_,_] (λ b → combine a b ↑ˡ (d ×ₙ f)) (λ c → (d ×ₙ e) ↑ʳ combine a c) (splitAt e w)
  where open import Data.Sum.Base using ([_,_])

σ← : ∀ d e f → Fin (d ×ₙ (e +ₙ f)) → Fin (d ×ₙ e +ₙ d ×ₙ f)
σ← d e f x = σ←′ d e f (proj₁ (remQuot {d} (e +ₙ f) x)) (proj₂ (remQuot {d} (e +ₙ f) x))

private
  variable ds es fs gs hs is js ks : Shape

  headM : ∀ {e d} {xs ys : Shape} → Maps (e ∷ xs) (d ∷ ys) → Matrix e d
  headM (A ∷ _) = A

-- Leg matrices of the three block maps for dimensions d, e, f.
-- Left inclusion of the Y block into e + f, and the matrix of 𝟙 ⊗ left on one leg.
module Leg (d e f : ℕ) where
  Lₑ : Matrix (e +ₙ f) e
  Lₑ = headM (left (leg {d = e} {e = f} end))
  Rₑ : Matrix (e +ₙ f) f
  Rₑ = headM (right (leg {d = e} {e = f} end))
  L₃ : Matrix (d ×ₙ e +ₙ d ×ₙ f) (d ×ₙ e)
  L₃ = headM (left (leg {d = d ×ₙ e} {e = d ×ₙ f} end))
  R₃ : Matrix (d ×ₙ e +ₙ d ×ₙ f) (d ×ₙ f)
  R₃ = headM (right (leg {d = d ×ₙ e} {e = d ×ₙ f} end))
  -- the product matrices of `product-maps` with the identity on the X leg
  P′ : Fin d → Fin (e +ₙ f) → Fin (d ×ₙ e) → Carrier
  P′ a w b = I a (proj₁ (remQuot {d} e b)) * Lₑ w (proj₂ (remQuot {d} e b))
  Q′ : Fin d → Fin (e +ₙ f) → Fin (d ×ₙ f) → Carrier
  Q′ a w b = I a (proj₁ (remQuot {d} f b)) * Rₑ w (proj₂ (remQuot {d} f b))
  P : Matrix (d ×ₙ (e +ₙ f)) (d ×ₙ e)
  P x b = P′ (proj₁ (remQuot {d} (e +ₙ f) x)) (proj₂ (remQuot {d} (e +ₙ f) x)) b
  Q : Matrix (d ×ₙ (e +ₙ f)) (d ×ₙ f)
  Q x b = Q′ (proj₁ (remQuot {d} (e +ₙ f) x)) (proj₂ (remQuot {d} (e +ₙ f) x)) b

  -- Entries of the block inclusions at the two kinds of coordinates.
  Lₑ-inl : ∀ b j → Lₑ (b ↑ˡ f) j ≈ I b j
  Lₑ-inl b j rewrite splitAt-↑ˡ e b f = refl
  Lₑ-inr : ∀ c j → Lₑ (e ↑ʳ c) j ≈ 0#
  Lₑ-inr c j rewrite splitAt-↑ʳ e f c = refl
  Rₑ-inl : ∀ b j → Rₑ (b ↑ˡ f) j ≈ 0#
  Rₑ-inl b j rewrite splitAt-↑ˡ e b f = refl
  Rₑ-inr : ∀ c j → Rₑ (e ↑ʳ c) j ≈ I c j
  Rₑ-inr c j rewrite splitAt-↑ʳ e f c = refl
  L₃-inl : ∀ u i → L₃ (u ↑ˡ (d ×ₙ f)) i ≈ I u i
  L₃-inl u i rewrite splitAt-↑ˡ (d ×ₙ e) u (d ×ₙ f) = refl
  L₃-inr : ∀ v i → L₃ ((d ×ₙ e) ↑ʳ v) i ≈ 0#
  L₃-inr v i rewrite splitAt-↑ʳ (d ×ₙ e) (d ×ₙ f) v = refl
  R₃-inl : ∀ u j → R₃ (u ↑ˡ (d ×ₙ f)) j ≈ 0#
  R₃-inl u j rewrite splitAt-↑ˡ (d ×ₙ e) u (d ×ₙ f) = refl
  R₃-inr : ∀ v j → R₃ ((d ×ₙ e) ↑ʳ v) j ≈ I v j
  R₃-inr v j rewrite splitAt-↑ʳ (d ×ₙ e) (d ×ₙ f) v = refl

-- Every coordinate of a block sum lies in the first or the second block.
cases : ∀ m n (w : Fin (m +ₙ n)) → (∃ λ b → b ↑ˡ n ≡ w) ⊎ (∃ λ c → m ↑ʳ c ≡ w)
cases m n w with splitAt m w in eq
... | inj₁ b = inj₁ (b , splitAt⁻¹-↑ˡ eq)
... | inj₂ c = inj₂ (c , splitAt⁻¹-↑ʳ eq)

-- Identity entries split along a product decomposition.
I-rq : ∀ {m p} (u i : Fin (m ×ₙ p)) → I u i ≈
  I (proj₁ (remQuot {m} p u)) (proj₁ (remQuot {m} p i)) * I (proj₂ (remQuot {m} p u)) (proj₂ (remQuot {m} p i))
I-rq {m} {p} u i = begin
  I u i ≈⟨ reflexive (cong₂ I (PE.sym (combine-remQuot {m} p u)) (PE.sym (combine-remQuot {m} p i))) ⟩
  I (combine (proj₁ (remQuot {m} p u)) (proj₂ (remQuot {m} p u))) (combine (proj₁ (remQuot {m} p i)) (proj₂ (remQuot {m} p i)))
    ≈⟨ I-combine (proj₁ (remQuot {m} p u)) (proj₁ (remQuot {m} p i)) (proj₂ (remQuot {m} p u)) (proj₂ (remQuot {m} p i)) ⟩
  I (proj₁ (remQuot {m} p u)) (proj₁ (remQuot {m} p i)) * I (proj₂ (remQuot {m} p u)) (proj₂ (remQuot {m} p i)) ∎

I-cr : ∀ {m p} (a : Fin m) (b : Fin p) (i : Fin (m ×ₙ p)) → I (combine a b) i ≈
  I a (proj₁ (remQuot {m} p i)) * I b (proj₂ (remQuot {m} p i))
I-cr {m} {p} a b i = trans (reflexive (cong (I (combine a b)) (PE.sym (combine-remQuot {m} p i))))
  (I-combine a (proj₁ (remQuot {m} p i)) b (proj₂ (remQuot {m} p i)))

σ→-inl : ∀ d e f (u : Fin (d ×ₙ e)) → σ→ d e f (u ↑ˡ (d ×ₙ f)) ≡
  combine (proj₁ (remQuot {d} e u)) (proj₂ (remQuot {d} e u) ↑ˡ f)
σ→-inl d e f u rewrite splitAt-↑ˡ (d ×ₙ e) u (d ×ₙ f) = PE.refl

σ→-inr : ∀ d e f (v : Fin (d ×ₙ f)) → σ→ d e f ((d ×ₙ e) ↑ʳ v) ≡
  combine (proj₁ (remQuot {d} f v)) (e ↑ʳ proj₂ (remQuot {d} f v))
σ→-inr d e f v rewrite splitAt-↑ʳ (d ×ₙ e) (d ×ₙ f) v = PE.refl

σ←-combine : ∀ d e f (a : Fin d) (w : Fin (e +ₙ f)) → σ← d e f (combine a w) ≡ σ←′ d e f a w
σ←-combine d e f a w = cong (λ p → σ←′ d e f (proj₁ p) (proj₂ p)) (remQuot-combine {d} {e +ₙ f} a w)

σ←-inl : ∀ d e f (a : Fin d) (b : Fin e) → σ← d e f (combine a (b ↑ˡ f)) ≡ combine a b ↑ˡ (d ×ₙ f)
σ←-inl d e f a b = PE.trans (σ←-combine d e f a (b ↑ˡ f)) lem
  where lem : σ←′ d e f a (b ↑ˡ f) ≡ combine a b ↑ˡ (d ×ₙ f)
        lem rewrite splitAt-↑ˡ e b f = PE.refl

σ←-inr : ∀ d e f (a : Fin d) (c : Fin f) → σ← d e f (combine a (e ↑ʳ c)) ≡ (d ×ₙ e) ↑ʳ combine a c
σ←-inr d e f a c = PE.trans (σ←-combine d e f a (e ↑ʳ c)) lem
  where lem : σ←′ d e f a (e ↑ʳ c) ≡ (d ×ₙ e) ↑ʳ combine a c
        lem rewrite splitAt-↑ʳ e f c = PE.refl

module Facts (d e f : ℕ) where
  open Leg d e f

  P-combine : ∀ a w i → P (combine a w) i ≈
    I a (proj₁ (remQuot {d} e i)) * Lₑ w (proj₂ (remQuot {d} e i))
  P-combine a w i = reflexive (cong (λ p → P′ (proj₁ p) (proj₂ p) i) (remQuot-combine {d} {e +ₙ f} a w))

  Q-combine : ∀ a w j → Q (combine a w) j ≈
    I a (proj₁ (remQuot {d} f j)) * Rₑ w (proj₂ (remQuot {d} f j))
  Q-combine a w j = reflexive (cong (λ p → Q′ (proj₁ p) (proj₂ p) j) (remQuot-combine {d} {e +ₙ f} a w))

  -- selection followed by the block matrices of the sum equals the block inclusions
  →L : ∀ y i → P (σ→ d e f y) i ≈ L₃ y i
  →L y i with cases (d ×ₙ e) (d ×ₙ f) y
  ... | inj₁ (u , PE.refl) rewrite σ→-inl d e f u = begin
    P (combine (proj₁ (remQuot {d} e u)) (proj₂ (remQuot {d} e u) ↑ˡ f)) i
      ≈⟨ P-combine _ _ i ⟩
    I (proj₁ (remQuot {d} e u)) (proj₁ (remQuot {d} e i)) * Lₑ (proj₂ (remQuot {d} e u) ↑ˡ f) (proj₂ (remQuot {d} e i))
      ≈⟨ *-cong refl (Lₑ-inl _ _) ⟩
    I (proj₁ (remQuot {d} e u)) (proj₁ (remQuot {d} e i)) * I (proj₂ (remQuot {d} e u)) (proj₂ (remQuot {d} e i))
      ≈⟨ sym (I-rq {d} {e} u i) ⟩
    I u i ≈⟨ sym (L₃-inl u i) ⟩
    L₃ (u ↑ˡ (d ×ₙ f)) i ∎
  ... | inj₂ (v , PE.refl) rewrite σ→-inr d e f v = begin
    P (combine (proj₁ (remQuot {d} f v)) (e ↑ʳ proj₂ (remQuot {d} f v))) i
      ≈⟨ P-combine _ _ i ⟩
    I (proj₁ (remQuot {d} f v)) (proj₁ (remQuot {d} e i)) * Lₑ (e ↑ʳ proj₂ (remQuot {d} f v)) (proj₂ (remQuot {d} e i))
      ≈⟨ *-cong refl (Lₑ-inr _ _) ⟩
    _ * 0# ≈⟨ zeroʳ _ ⟩
    0# ≈⟨ sym (L₃-inr v i) ⟩
    L₃ ((d ×ₙ e) ↑ʳ v) i ∎

  →R : ∀ y j → Q (σ→ d e f y) j ≈ R₃ y j
  →R y j with cases (d ×ₙ e) (d ×ₙ f) y
  ... | inj₁ (u , PE.refl) rewrite σ→-inl d e f u = begin
    Q (combine (proj₁ (remQuot {d} e u)) (proj₂ (remQuot {d} e u) ↑ˡ f)) j
      ≈⟨ Q-combine _ _ j ⟩
    _ * Rₑ (proj₂ (remQuot {d} e u) ↑ˡ f) (proj₂ (remQuot {d} f j))
      ≈⟨ *-cong refl (Rₑ-inl _ _) ⟩
    _ * 0# ≈⟨ zeroʳ _ ⟩
    0# ≈⟨ sym (R₃-inl u j) ⟩
    R₃ (u ↑ˡ (d ×ₙ f)) j ∎
  ... | inj₂ (v , PE.refl) rewrite σ→-inr d e f v = begin
    Q (combine (proj₁ (remQuot {d} f v)) (e ↑ʳ proj₂ (remQuot {d} f v))) j
      ≈⟨ Q-combine _ _ j ⟩
    _ * Rₑ (e ↑ʳ proj₂ (remQuot {d} f v)) (proj₂ (remQuot {d} f j))
      ≈⟨ *-cong refl (Rₑ-inr _ _) ⟩
    I (proj₁ (remQuot {d} f v)) (proj₁ (remQuot {d} f j)) * I (proj₂ (remQuot {d} f v)) (proj₂ (remQuot {d} f j))
      ≈⟨ sym (I-rq {d} {f} v j) ⟩
    I v j ≈⟨ sym (R₃-inr v j) ⟩
    R₃ ((d ×ₙ e) ↑ʳ v) j ∎

  ←L′ : ∀ a w i → L₃ (σ← d e f (combine a w)) i ≈ P (combine a w) i
  ←L′ a w i with cases e f w
  ... | inj₁ (b , PE.refl) rewrite σ←-inl d e f a b = begin
    L₃ (combine a b ↑ˡ (d ×ₙ f)) i ≈⟨ L₃-inl _ i ⟩
    I (combine a b) i ≈⟨ I-cr a b i ⟩
    I a (proj₁ (remQuot {d} e i)) * I b (proj₂ (remQuot {d} e i))
      ≈⟨ *-cong refl (sym (Lₑ-inl b _)) ⟩
    I a (proj₁ (remQuot {d} e i)) * Lₑ (b ↑ˡ f) (proj₂ (remQuot {d} e i))
      ≈⟨ sym (P-combine a _ i) ⟩
    P (combine a (b ↑ˡ f)) i ∎
  ... | inj₂ (c , PE.refl) rewrite σ←-inr d e f a c = begin
    L₃ ((d ×ₙ e) ↑ʳ combine a c) i ≈⟨ L₃-inr _ i ⟩
    0# ≈⟨ sym (zeroʳ _) ⟩
    I a (proj₁ (remQuot {d} e i)) * 0# ≈⟨ *-cong refl (sym (Lₑ-inr c _)) ⟩
    I a (proj₁ (remQuot {d} e i)) * Lₑ (e ↑ʳ c) (proj₂ (remQuot {d} e i))
      ≈⟨ sym (P-combine a _ i) ⟩
    P (combine a (e ↑ʳ c)) i ∎

  ←R′ : ∀ a w j → R₃ (σ← d e f (combine a w)) j ≈ Q (combine a w) j
  ←R′ a w j with cases e f w
  ... | inj₁ (b , PE.refl) rewrite σ←-inl d e f a b = begin
    R₃ (combine a b ↑ˡ (d ×ₙ f)) j ≈⟨ R₃-inl _ j ⟩
    0# ≈⟨ sym (zeroʳ _) ⟩
    I a (proj₁ (remQuot {d} f j)) * 0# ≈⟨ *-cong refl (sym (Rₑ-inl b _)) ⟩
    I a (proj₁ (remQuot {d} f j)) * Rₑ (b ↑ˡ f) (proj₂ (remQuot {d} f j))
      ≈⟨ sym (Q-combine a _ j) ⟩
    Q (combine a (b ↑ˡ f)) j ∎
  ... | inj₂ (c , PE.refl) rewrite σ←-inr d e f a c = begin
    R₃ ((d ×ₙ e) ↑ʳ combine a c) j ≈⟨ R₃-inr _ j ⟩
    I (combine a c) j ≈⟨ I-cr a c j ⟩
    I a (proj₁ (remQuot {d} f j)) * I c (proj₂ (remQuot {d} f j))
      ≈⟨ *-cong refl (sym (Rₑ-inr c _)) ⟩
    I a (proj₁ (remQuot {d} f j)) * Rₑ (e ↑ʳ c) (proj₂ (remQuot {d} f j))
      ≈⟨ sym (Q-combine a _ j) ⟩
    Q (combine a (e ↑ʳ c)) j ∎

  ←L : ∀ x i → L₃ (σ← d e f x) i ≈ P x i
  ←L x i = subst (λ x′ → L₃ (σ← d e f x′) i ≈ P x′ i) (combine-remQuot {d} (e +ₙ f) x)
    (←L′ (proj₁ (remQuot {d} (e +ₙ f) x)) (proj₂ (remQuot {d} (e +ₙ f) x)) i)

  ←R : ∀ x j → R₃ (σ← d e f x) j ≈ Q x j
  ←R x j = subst (λ x′ → R₃ (σ← d e f x′) j ≈ Q x′ j) (combine-remQuot {d} (e +ₙ f) x)
    (←R′ (proj₁ (remQuot {d} (e +ₙ f) x)) (proj₂ (remQuot {d} (e +ₙ f) x)) j)

------------------------------------------------------------------------
-- Lifting to all legs

private
  PL : Zip _×ₙ_ ds es is → Zip _×ₙ_ ds gs hs → Zip _+ₙ_ es fs gs → Maps hs is
  PL z4 z1 z2 = product-maps z4 z1 (idMaps _) (left z2)

  PR : Zip _×ₙ_ ds fs js → Zip _×ₙ_ ds gs hs → Zip _+ₙ_ es fs gs → Maps hs js
  PR z5 z1 z2 = product-maps z5 z1 (idMaps _) (right z2)

-- The selection maps in both directions.
G→ : Zip _+ₙ_ es fs gs → Zip _×ₙ_ ds gs hs → Zip _×ₙ_ ds es is → Zip _×ₙ_ ds fs js → Zip _+ₙ_ is js ks → Maps ks hs
G→ end end end end end = []
G→ (leg {d = e} {e = f} z2) (leg z1) (leg {d = d} z4) (leg z5) (leg z3) = (λ y → I (σ→ d e f y)) ∷ G→ z2 z1 z4 z5 z3

G← : Zip _+ₙ_ es fs gs → Zip _×ₙ_ ds gs hs → Zip _×ₙ_ ds es is → Zip _×ₙ_ ds fs js → Zip _+ₙ_ is js ks → Maps hs ks
G← end end end end end = []
G← (leg {d = e} {e = f} z2) (leg z1) (leg {d = d} z4) (leg z5) (leg z3) = (λ x → I (σ← d e f x)) ∷ G← z2 z1 z4 z5 z3

→Lm : (z2 : Zip _+ₙ_ es fs gs) (z1 : Zip _×ₙ_ ds gs hs) (z4 : Zip _×ₙ_ ds es is) (z5 : Zip _×ₙ_ ds fs js) (z3 : Zip _+ₙ_ is js ks) →
  (G→ z2 z1 z4 z5 z3 ⊙ PL z4 z1 z2) ≋ᵐ left z3
→Lm end end end end end = []
→Lm (leg {d = e} {e = f} z2) (leg z1) (leg {d = d} z4) (leg z5) (leg z3) =
  (λ y i → trans (delta-left (σ→ d e f y) (λ x → Leg.P d e f x i)) (Facts.→L d e f y i)) ∷ →Lm z2 z1 z4 z5 z3

→Rm : (z2 : Zip _+ₙ_ es fs gs) (z1 : Zip _×ₙ_ ds gs hs) (z4 : Zip _×ₙ_ ds es is) (z5 : Zip _×ₙ_ ds fs js) (z3 : Zip _+ₙ_ is js ks) →
  (G→ z2 z1 z4 z5 z3 ⊙ PR z5 z1 z2) ≋ᵐ right z3
→Rm end end end end end = []
→Rm (leg {d = e} {e = f} z2) (leg z1) (leg {d = d} z4) (leg z5) (leg z3) =
  (λ y j → trans (delta-left (σ→ d e f y) (λ x → Leg.Q d e f x j)) (Facts.→R d e f y j)) ∷ →Rm z2 z1 z4 z5 z3

←Lm : (z2 : Zip _+ₙ_ es fs gs) (z1 : Zip _×ₙ_ ds gs hs) (z4 : Zip _×ₙ_ ds es is) (z5 : Zip _×ₙ_ ds fs js) (z3 : Zip _+ₙ_ is js ks) →
  (G← z2 z1 z4 z5 z3 ⊙ left z3) ≋ᵐ PL z4 z1 z2
←Lm end end end end end = []
←Lm (leg {d = e} {e = f} z2) (leg z1) (leg {d = d} z4) (leg z5) (leg z3) =
  (λ x i → trans (delta-left (σ← d e f x) (λ y → Leg.L₃ d e f y i)) (Facts.←L d e f x i)) ∷ ←Lm z2 z1 z4 z5 z3

←Rm : (z2 : Zip _+ₙ_ es fs gs) (z1 : Zip _×ₙ_ ds gs hs) (z4 : Zip _×ₙ_ ds es is) (z5 : Zip _×ₙ_ ds fs js) (z3 : Zip _+ₙ_ is js ks) →
  (G← z2 z1 z4 z5 z3 ⊙ right z3) ≋ᵐ PR z5 z1 z2
←Rm end end end end end = []
←Rm (leg {d = e} {e = f} z2) (leg z1) (leg {d = d} z4) (leg z5) (leg z3) =
  (λ x j → trans (delta-left (σ← d e f x) (λ y → Leg.R₃ d e f y j)) (Facts.←R d e f x j)) ∷ ←Rm z2 z1 z4 z5 z3

------------------------------------------------------------------------
-- The two restrictions

module _ (z2 : Zip _+ₙ_ es fs gs) (z1 : Zip _×ₙ_ ds gs hs) (z4 : Zip _×ₙ_ ds es is) (z5 : Zip _×ₙ_ ds fs js)
         (z3 : Zip _+ₙ_ is js ks) (X : Tensor ds) (Y : Tensor es) (Z : Tensor fs) where

  private
    K₁ = kron z4 X Y
    K₂ = kron z5 X Z
    S  = kron z1 X (direct z2 Y Z)
    T  = direct z3 K₁ K₂

    -- X ⊗ (Y ⊕ Z) is the sum of two mode products of X⊗Y and X⊗Z.
    expand : ∀ k → S k ≈ act (PL z4 z1 z2) K₁ k + act (PR z5 z1 z2) K₂ k
    expand k = trans (distribˡ _ _ _) (+-cong
      (sym (trans (act-product z4 z1 (idMaps _) (left z2) X Y k) (*-cong (act-id _ X _) refl)))
      (sym (trans (act-product z5 z1 (idMaps _) (right z2) X Z k) (*-cong (act-id _ X _) refl))))

    split : ∀ {ls} (G : Maps ls hs) k →
      act G (λ i → act (PL z4 z1 z2) K₁ i + act (PR z5 z1 z2) K₂ i) k ≈
      act (G ⊙ PL z4 z1 z2) K₁ k + act (G ⊙ PR z5 z1 z2) K₂ k
    split G k = trans (act-+ G (act (PL z4 z1 z2) K₁) (act (PR z5 z1 z2) K₂) k)
      (+-cong (sym (act-comp G (PL z4 z1 z2) K₁ k)) (sym (act-comp G (PR z5 z1 z2) K₂ k)))

  -- X ⊗ (Y ⊕ Z) ≥ X⊗Y ⊕ X⊗Z
  distribute : Restricts S T
  distribute = restricts (G→ z2 z1 z4 z5 z3) λ k → begin
    act (G→ z2 z1 z4 z5 z3) S k
      ≈⟨ act-cong {As = G→ z2 z1 z4 z5 z3} ≋ᵐ-refl expand k ⟩
    act (G→ z2 z1 z4 z5 z3) (λ i → act (PL z4 z1 z2) K₁ i + act (PR z5 z1 z2) K₂ i) k
      ≈⟨ split (G→ z2 z1 z4 z5 z3) k ⟩
    act (G→ z2 z1 z4 z5 z3 ⊙ PL z4 z1 z2) K₁ k + act (G→ z2 z1 z4 z5 z3 ⊙ PR z5 z1 z2) K₂ k
      ≈⟨ +-cong (act-cong (→Lm z2 z1 z4 z5 z3) (λ _ → refl) k) (act-cong (→Rm z2 z1 z4 z5 z3) (λ _ → refl) k) ⟩
    T k ∎

  -- X⊗Y ⊕ X⊗Z ≥ X ⊗ (Y ⊕ Z)
  factor : Restricts T S
  factor = restricts (G← z2 z1 z4 z5 z3) λ k → begin
    act (G← z2 z1 z4 z5 z3) T k
      ≈⟨ act-+ (G← z2 z1 z4 z5 z3) (act (left z3) K₁) (act (right z3) K₂) k ⟩
    act (G← z2 z1 z4 z5 z3) (act (left z3) K₁) k + act (G← z2 z1 z4 z5 z3) (act (right z3) K₂) k
      ≈⟨ +-cong (sym (act-comp (G← z2 z1 z4 z5 z3) (left z3) K₁ k)) (sym (act-comp (G← z2 z1 z4 z5 z3) (right z3) K₂ k)) ⟩
    act (G← z2 z1 z4 z5 z3 ⊙ left z3) K₁ k + act (G← z2 z1 z4 z5 z3 ⊙ right z3) K₂ k
      ≈⟨ +-cong (act-cong (←Lm z2 z1 z4 z5 z3) (λ _ → refl) k) (act-cong (←Rm z2 z1 z4 z5 z3) (λ _ → refl) k) ⟩
    act (PL z4 z1 z2) K₁ k + act (PR z5 z1 z2) K₂ k
      ≈⟨ sym (expand k) ⟩
    S k ∎

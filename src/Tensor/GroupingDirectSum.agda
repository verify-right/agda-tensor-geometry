{-# OPTIONS --safe --without-K #-}
-- Grouping the last two legs commutes with the direct sum, up to restriction both ways.
--
-- Setting.  γ merges the last two legs of a tensor (`Tensor.FreeWireGroupingConcrete.γ`), and ⊕ is the
-- block-diagonal direct sum (`Tensor.RestrictionAdditive`).  For S with legs (…, a, b) and T with
-- legs (…, a′, b′), γ(S ⊕ T) has a last leg of dimension (a+a′)(b+b′) and γS ⊕ γT one of dimension
-- ab + a′b′.  In the restriction preorder x ≲ y (x is a restriction of y), without any ⟨2⟩:
--   `γ-⊕ᵃ`   γ(S ⊕ T) ≲ γS ⊕ γT      by E = [L ⊗ L | R ⊗ R], the embedding of the pair blocks;
--   `γ-⊕ᵇ`   γS ⊕ γT ≲ γ(S ⊕ T)      by Eᵀ, the selection of the pair blocks;
-- identity matrices act on the first legs.  Here L, R : Matrix (a+a′) a, Matrix (a+a′) a′ are the
-- block embeddings of `left` and `right`, and L ⊗ L is the Kronecker product of the leg matrices.
-- Proof.
--   `grp-nat`  γ(act (A₁,…,A_k, A, B) T) = act (A₁,…,A_k, A ⊗ B) (γT): grouping is natural for
--              matrices, by `Matrix.Kronecker.sum-combine`.
--   Hence γ(S ⊕ T) = act (L ⊗ L) γS + act (R ⊗ R) γT (`gsum`).
--   The Gram identities (L⊗L)ᵀ(L⊗L) = I, (R⊗R)ᵀ(R⊗R) = I, (R⊗R)ᵀ(L⊗L) = 0, (L⊗L)ᵀ(R⊗R) = 0 follow
--   from LᵀL = I, RᵀR = I, RᵀL = 0 and the mixed-product rule `Matrix.Kronecker.mixed-product`.
--   With E = hcat (L⊗L) (R⊗R) these give E · left = L⊗L, E · right = R⊗R (block products of
--   `Matrix.BlockCat`) and Eᵀ · (L⊗L) = left, Eᵀ · (R⊗R) = right, which is `γ-⊕ᵃ` and `γ-⊕ᵇ`.
-- Consequence (`Transport.γ-additive`).  For an additive spectrum F on tensors with k+1 legs,
--   F(γ(S ⊕ T)) = F(γS) +ᵥ F(γT)
-- with no hypothesis on F⟨2⟩, by antisymmetry of ≤ᵥ.
-- Counterpart: `Tensor.AdditiveTransport` proves the same for φ, where F⟨2⟩ = 1 is needed.
-- Source: the additivity step of Lemma 3.8 in Chen–Yuan, arXiv:2611.28474v2 (statement numbers not
-- re-verified); direct sums and spectral points: Strassen, J. reine angew. Math. 384 (1988),
-- doi:10.1515/crll.1988.384.102.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.GroupingDirectSum (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; remQuot)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; toList; zipWith)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; cong₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Legwise using (leg; end)
open Tensor.Legwise.Ops R using (direct; left; right)
open import Tensor.Restriction R using (Restricts; restricts)
open import Arithmetic.LegZip using (zipV)
open import Matrix.Kronecker R using (_⊗_; pair; sum-↑; sum-combine; mixed-product; identity; transpose; ⊗-cong)
open import Matrix.Base semiring using (_ᵀ; O; ·-cong; ·-identityʳ; ·-zeroʳ; ·-identityˡ; ≋-refl; ≋-trans; ≋-sym)
open import Matrix.BlockCat semiring using (vcat; hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; vcat-·; hcat-vcat; vcat-cong)
open import Freyd.Presentation semiring using (_⊞_)
open import Tensor.RestrictionSpectrum using (OrderedMonoid)
open import Tensor.RestrictionAlgebraConcrete R using (Obj)
open import Tensor.RestrictionAdditive R using (_⊕_; AdditiveSpectrum; tensorAdditiveAlgebra)
open import Tensor.DirectSumRestriction R using (hd; act-+ᵗ; _+ᵗ_; left-ll; left-rl; right-ll; right-rl)
open import Tensor.FreeWireGroupingConcrete R using (grp; grpT; γ; I-sym; sum-II)

------------------------------------------------------------------------
-- Leg embeddings and their Gram matrices

private
  Lm : ∀ d e → Matrix (d +ₙ e) d
  Lm d e = hd (left (leg {d = d} {e = e} end))

  Rm : ∀ d e → Matrix (d +ₙ e) e
  Rm d e = hd (right (leg {d = d} {e = e} end))

  sum-zeros : ∀ n (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum {n} f ≈ 0#
  sum-zeros n f h = trans (sum-cong-≋ {n} h) (sum-zero n)

  -- Aᵀ B splits into the two blocks of rows.
  dot : ∀ {d e n p} (A : Matrix (d +ₙ e) n) (B : Matrix (d +ₙ e) p) i j →
    ((A ᵀ) · B) i j ≈ sum {d} (λ m → A (m ↑ˡ e) i * B (m ↑ˡ e) j) + sum {e} (λ m → A (d ↑ʳ m) i * B (d ↑ʳ m) j)
  dot {d} {e} A B i j = sum-↑ d (λ q → A q i * B q j)

  -- Σ_m δ(m,i) δ(m,j) = δ(i,j)
  sum-δδ : ∀ {n} (i j : Fin n) → sum {n} (λ m → I m i * I m j) ≈ I i j
  sum-δδ {n} i j = begin
    sum {n} (λ m → I m i * I m j)  ≈⟨ sum-cong-≋ {n} (λ m → reflexive (cong₂ _*_ (I-sym m i) (I-sym m j))) ⟩
    sum {n} (λ m → I i m * I j m)  ≈⟨ sum-II i j ⟩
    I j i                          ≈⟨ reflexive (I-sym j i) ⟩
    I i j                          ∎

  LL : ∀ d e → ((Lm d e ᵀ) · Lm d e) ≋ I {d}
  LL d e i j = begin
    ((Lm d e ᵀ) · Lm d e) i j  ≈⟨ dot {d} {e} (Lm d e) (Lm d e) i j ⟩
    sum {d} (λ m → Lm d e (m ↑ˡ e) i * Lm d e (m ↑ˡ e) j) +
    sum {e} (λ m → Lm d e (d ↑ʳ m) i * Lm d e (d ↑ʳ m) j)
      ≈⟨ +-cong (sum-cong-≋ {d} (λ m → *-cong (left-ll {d} {e} end m i) (left-ll {d} {e} end m j)))
                (sum-zeros e (λ m → Lm d e (d ↑ʳ m) i * Lm d e (d ↑ʳ m) j)
                  (λ m → trans (*-cong (left-rl {d} {e} end m i) (left-rl {d} {e} end m j)) (zeroˡ 0#))) ⟩
    sum {d} (λ m → I m i * I m j) + 0#  ≈⟨ +-identityʳ _ ⟩
    sum {d} (λ m → I m i * I m j)       ≈⟨ sum-δδ i j ⟩
    I i j                               ∎

  RR : ∀ d e → ((Rm d e ᵀ) · Rm d e) ≋ I {e}
  RR d e i j = begin
    ((Rm d e ᵀ) · Rm d e) i j  ≈⟨ dot {d} {e} (Rm d e) (Rm d e) i j ⟩
    sum {d} (λ m → Rm d e (m ↑ˡ e) i * Rm d e (m ↑ˡ e) j) +
    sum {e} (λ m → Rm d e (d ↑ʳ m) i * Rm d e (d ↑ʳ m) j)
      ≈⟨ +-cong (sum-zeros d (λ m → Rm d e (m ↑ˡ e) i * Rm d e (m ↑ˡ e) j)
                  (λ m → trans (*-cong (right-ll {d} {e} end m i) (right-ll {d} {e} end m j)) (zeroˡ 0#)))
                (sum-cong-≋ {e} (λ m → *-cong (right-rl {d} {e} end m i) (right-rl {d} {e} end m j))) ⟩
    0# + sum {e} (λ m → I m i * I m j)  ≈⟨ +-identityˡ _ ⟩
    sum {e} (λ m → I m i * I m j)       ≈⟨ sum-δδ i j ⟩
    I i j                               ∎

  LR : ∀ d e → ((Lm d e ᵀ) · Rm d e) ≋ O
  LR d e i j = begin
    ((Lm d e ᵀ) · Rm d e) i j  ≈⟨ dot {d} {e} (Lm d e) (Rm d e) i j ⟩
    sum {d} (λ m → Lm d e (m ↑ˡ e) i * Rm d e (m ↑ˡ e) j) +
    sum {e} (λ m → Lm d e (d ↑ʳ m) i * Rm d e (d ↑ʳ m) j)
      ≈⟨ +-cong (sum-zeros d (λ m → Lm d e (m ↑ˡ e) i * Rm d e (m ↑ˡ e) j)
                  (λ m → trans (*-cong refl (right-ll {d} {e} end m j)) (zeroʳ _)))
                (sum-zeros e (λ m → Lm d e (d ↑ʳ m) i * Rm d e (d ↑ʳ m) j)
                  (λ m → trans (*-cong (left-rl {d} {e} end m i) refl) (zeroˡ _))) ⟩
    0# + 0#  ≈⟨ +-identityˡ 0# ⟩
    0#       ∎

  RL : ∀ d e → ((Rm d e ᵀ) · Lm d e) ≋ O
  RL d e i j = begin
    ((Rm d e ᵀ) · Lm d e) i j  ≈⟨ dot {d} {e} (Rm d e) (Lm d e) i j ⟩
    sum {d} (λ m → Rm d e (m ↑ˡ e) i * Lm d e (m ↑ˡ e) j) +
    sum {e} (λ m → Rm d e (d ↑ʳ m) i * Lm d e (d ↑ʳ m) j)
      ≈⟨ +-cong (sum-zeros d (λ m → Rm d e (m ↑ˡ e) i * Lm d e (m ↑ˡ e) j)
                  (λ m → trans (*-cong (right-ll {d} {e} end m i) refl) (zeroˡ _)))
                (sum-zeros e (λ m → Rm d e (d ↑ʳ m) i * Lm d e (d ↑ʳ m) j)
                  (λ m → trans (*-cong refl (left-rl {d} {e} end m j)) (zeroʳ _))) ⟩
    0# + 0#  ≈⟨ +-identityˡ 0# ⟩
    0#       ∎

  -- The leg embeddings are stacked identity and zero blocks.
  Lm-vcat : ∀ d e → Lm d e ≋ vcat (I {d}) (O {e} {d})
  Lm-vcat d e i j = fin-cases d e (λ i → Lm d e i j ≈ vcat (I {d}) (O {e} {d}) i j)
    (λ m → trans (left-ll {d} {e} end m j) (reflexive (E.sym (vcat-↑ˡ (I {d}) (O {e} {d}) m j))))
    (λ m → trans (left-rl {d} {e} end m j) (reflexive (E.sym (vcat-↑ʳ (I {d}) (O {e} {d}) m j)))) i

  Rm-vcat : ∀ d e → Rm d e ≋ vcat (O {d} {e}) (I {e})
  Rm-vcat d e i j = fin-cases d e (λ i → Rm d e i j ≈ vcat (O {d} {e}) (I {e}) i j)
    (λ m → trans (right-ll {d} {e} end m j) (reflexive (E.sym (vcat-↑ˡ (O {d} {e}) (I {e}) m j))))
    (λ m → trans (right-rl {d} {e} end m j) (reflexive (E.sym (vcat-↑ʳ (O {d} {e}) (I {e}) m j)))) i

  O⊗O : ∀ {m n p q} → (O {m} {n} ⊗ O {p} {q}) ≋ O
  O⊗O x y = zeroˡ 0#

------------------------------------------------------------------------
-- Kronecker blocks on the grouped leg

private
  -- Gram matrices of the Kronecker blocks KL = L ⊗ L, KR = R ⊗ R.
  gram : ∀ {m n n′ p q q′} (A : Matrix m n) (B : Matrix p q) (C : Matrix m n′) (D : Matrix p q′)
         {X : Matrix n n′} {Y : Matrix q q′} →
         ((A ᵀ) · C) ≋ X → ((B ᵀ) · D) ≋ Y → (((A ⊗ B) ᵀ) · (C ⊗ D)) ≋ (X ⊗ Y)
  gram A B C D h k =
    ≋-trans (·-cong (transpose A B) ≋-refl)
      (≋-trans (mixed-product (A ᵀ) (B ᵀ) C D) (⊗-cong h k))

  KL : ∀ a a′ b b′ → Matrix ((a +ₙ a′) ×ₙ (b +ₙ b′)) (a ×ₙ b)
  KL a a′ b b′ = Lm a a′ ⊗ Lm b b′

  KR : ∀ a a′ b b′ → Matrix ((a +ₙ a′) ×ₙ (b +ₙ b′)) (a′ ×ₙ b′)
  KR a a′ b b′ = Rm a a′ ⊗ Rm b b′

  KLKL : ∀ a a′ b b′ → (((KL a a′ b b′) ᵀ) · KL a a′ b b′) ≋ I
  KLKL a a′ b b′ = ≋-trans (gram (Lm a a′) (Lm b b′) (Lm a a′) (Lm b b′) (LL a a′) (LL b b′)) (identity {a} {b})

  KRKR : ∀ a a′ b b′ → (((KR a a′ b b′) ᵀ) · KR a a′ b b′) ≋ I
  KRKR a a′ b b′ = ≋-trans (gram (Rm a a′) (Rm b b′) (Rm a a′) (Rm b b′) (RR a a′) (RR b b′)) (identity {a′} {b′})

  KRKL : ∀ a a′ b b′ → (((KR a a′ b b′) ᵀ) · KL a a′ b b′) ≋ O
  KRKL a a′ b b′ = ≋-trans (gram (Rm a a′) (Rm b b′) (Lm a a′) (Lm b b′) (RL a a′) (RL b b′)) (O⊗O {a′} {a} {b′} {b})

  KLKR : ∀ a a′ b b′ → (((KL a a′ b b′) ᵀ) · KR a a′ b b′) ≋ O
  KLKR a a′ b b′ = ≋-trans (gram (Lm a a′) (Lm b b′) (Rm a a′) (Rm b b′) (LR a a′) (LR b b′)) (O⊗O {a} {a′} {b} {b′})

  -- The embedding E = [KL | KR] and the selection Eᵀ = [KLᵀ ; KRᵀ].
  Em : ∀ a a′ b b′ → Matrix ((a +ₙ a′) ×ₙ (b +ₙ b′)) ((a ×ₙ b) +ₙ (a′ ×ₙ b′))
  Em a a′ b b′ = hcat (KL a a′ b b′) (KR a a′ b b′)

  Sl : ∀ a a′ b b′ → Matrix ((a ×ₙ b) +ₙ (a′ ×ₙ b′)) ((a +ₙ a′) ×ₙ (b +ₙ b′))
  Sl a a′ b b′ = vcat ((KL a a′ b b′) ᵀ) ((KR a a′ b b′) ᵀ)

  Em-left : ∀ a a′ b b′ → (Em a a′ b b′ · Lm (a ×ₙ b) (a′ ×ₙ b′)) ≋ KL a a′ b b′
  Em-left a a′ b b′ = ≋-trans (·-cong ≋-refl (Lm-vcat (a ×ₙ b) (a′ ×ₙ b′)))
    (≋-trans (hcat-vcat (KL a a′ b b′) (KR a a′ b b′) I O)
      (λ i j → trans (+-cong (·-identityʳ (KL a a′ b b′) i j) (·-zeroʳ (KR a a′ b b′) i j)) (+-identityʳ _)))

  Em-right : ∀ a a′ b b′ → (Em a a′ b b′ · Rm (a ×ₙ b) (a′ ×ₙ b′)) ≋ KR a a′ b b′
  Em-right a a′ b b′ = ≋-trans (·-cong ≋-refl (Rm-vcat (a ×ₙ b) (a′ ×ₙ b′)))
    (≋-trans (hcat-vcat (KL a a′ b b′) (KR a a′ b b′) O I)
      (λ i j → trans (+-cong (·-zeroʳ (KL a a′ b b′) i j) (·-identityʳ (KR a a′ b b′) i j)) (+-identityˡ _)))

  Sl-left : ∀ a a′ b b′ → (Sl a a′ b b′ · KL a a′ b b′) ≋ Lm (a ×ₙ b) (a′ ×ₙ b′)
  Sl-left a a′ b b′ = ≋-trans (vcat-· ((KL a a′ b b′) ᵀ) ((KR a a′ b b′) ᵀ) (KL a a′ b b′))
    (≋-trans (vcat-cong (KLKL a a′ b b′) (KRKL a a′ b b′)) (≋-sym (Lm-vcat (a ×ₙ b) (a′ ×ₙ b′))))

  Sl-right : ∀ a a′ b b′ → (Sl a a′ b b′ · KR a a′ b b′) ≋ Rm (a ×ₙ b) (a′ ×ₙ b′)
  Sl-right a a′ b b′ = ≋-trans (vcat-· ((KL a a′ b b′) ᵀ) ((KR a a′ b b′) ᵀ) (KR a a′ b b′))
    (≋-trans (vcat-cong (KLKR a a′ b b′) (KRKR a a′ b b′)) (≋-sym (Rm-vcat (a ×ₙ b) (a′ ×ₙ b′))))

------------------------------------------------------------------------
-- Grouping is natural for matrices

-- Matrices on the first legs, and A ⊗ B on the grouped leg.
grpM : ∀ k (v u : Vec ℕ (suc (suc k))) → Maps (toList u) (toList v) → Maps (toList (grp k u)) (toList (grp k v))
grpM zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) (A ∷ B ∷ []) = (A ⊗ B) ∷ []
grpM (suc k) (d ∷ v)      (e ∷ u)        (A ∷ As)     = A ∷ grpM k v u As

-- γ reindexes along ρ.
ρ : ∀ k (u : Vec ℕ (suc (suc k))) → Index (toList (grp k u)) → Index (toList u)
ρ zero    (a ∷ b ∷ []) (p , tt) = proj₁ (remQuot {a} b p) , proj₂ (remQuot {a} b p) , tt
ρ (suc k) (d ∷ u)      (i , is) = i , ρ k u is

grpT-ρ : ∀ k (u : Vec ℕ (suc (suc k))) (T : Tensor (toList u)) x → grpT k u T x ≡ T (ρ k u x)
grpT-ρ zero    (a ∷ b ∷ []) T (p , tt) = E.refl
grpT-ρ (suc k) (d ∷ u)      T (i , is) = grpT-ρ k u (tail-at T i) is

grp-nat : ∀ k (v u : Vec ℕ (suc (suc k))) (As : Maps (toList u) (toList v)) (T : Tensor (toList v)) x →
  act As T (ρ k u x) ≈ act (grpM k v u As) (grpT k v T) x
grp-nat zero (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) (A ∷ B ∷ []) T (p , tt) = sym
  (trans (sum-combine a {b} _)
    (sum-cong-≋ {a} (λ i → trans
      (sum-cong-≋ {b} (λ j → trans
        (reflexive (cong (λ r → pair A B (remQuot {a′} b′ p) r * T (proj₁ r , proj₂ r , tt)) (FP.remQuot-combine {a} {b} i j)))
        (*-assoc _ _ _)))
      (sym (*-distribˡ-sum {b} (A α i) (λ j → B β j * T (i , j , tt)))))))
  where
  α = proj₁ (remQuot {a′} b′ p)
  β = proj₂ (remQuot {a′} b′ p)
grp-nat (suc k) (d ∷ v) (e ∷ u) (A ∷ As) T (j , js) =
  sum-cong-≋ (λ i → *-cong refl (grp-nat k v u As (tail-at T i) js))

------------------------------------------------------------------------
-- γ(S ⊕ T) = act (L ⊗ L) γS + act (R ⊗ R) γT

gsum : ∀ k (v w : Vec ℕ (suc (suc k))) (S : Tensor (toList v)) (T : Tensor (toList w)) x →
  grpT k (zipWith _+ₙ_ v w) (direct (zipV _+ₙ_ v w) S T) x ≈
  act (grpM k v (zipWith _+ₙ_ v w) (left (zipV _+ₙ_ v w))) (grpT k v S) x +
  act (grpM k w (zipWith _+ₙ_ v w) (right (zipV _+ₙ_ v w))) (grpT k w T) x
gsum k v w S T x = trans (reflexive (grpT-ρ k (zipWith _+ₙ_ v w) (direct (zipV _+ₙ_ v w) S T) x))
  (+-cong (grp-nat k v _ (left (zipV _+ₙ_ v w)) S x) (grp-nat k w _ (right (zipV _+ₙ_ v w)) T x))

------------------------------------------------------------------------
-- The embedding E and the selection Eᵀ as families of matrices

Emb : ∀ k (v w : Vec ℕ (suc (suc k))) →
  Maps (toList (grp k (zipWith _+ₙ_ v w))) (toList (zipWith _+ₙ_ (grp k v) (grp k w)))
Emb zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) = Em a a′ b b′ ∷ []
Emb (suc k) (d ∷ v)      (e ∷ w)        = I ∷ Emb k v w

Sel : ∀ k (v w : Vec ℕ (suc (suc k))) →
  Maps (toList (zipWith _+ₙ_ (grp k v) (grp k w))) (toList (grp k (zipWith _+ₙ_ v w)))
Sel zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) = Sl a a′ b b′ ∷ []
Sel (suc k) (d ∷ v)      (e ∷ w)        = I ∷ Sel k v w

Emb-left : ∀ k (v w : Vec ℕ (suc (suc k))) →
  (Emb k v w ⊙ left (zipV _+ₙ_ (grp k v) (grp k w))) ≋ᵐ grpM k v (zipWith _+ₙ_ v w) (left (zipV _+ₙ_ v w))
Emb-left zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) = Em-left a a′ b b′ ∷ []
Emb-left (suc k) (d ∷ v)      (e ∷ w)        = ·-identityˡ _ ∷ Emb-left k v w

Emb-right : ∀ k (v w : Vec ℕ (suc (suc k))) →
  (Emb k v w ⊙ right (zipV _+ₙ_ (grp k v) (grp k w))) ≋ᵐ grpM k w (zipWith _+ₙ_ v w) (right (zipV _+ₙ_ v w))
Emb-right zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) = Em-right a a′ b b′ ∷ []
Emb-right (suc k) (d ∷ v)      (e ∷ w)        = ·-identityˡ _ ∷ Emb-right k v w

Sel-left : ∀ k (v w : Vec ℕ (suc (suc k))) →
  (Sel k v w ⊙ grpM k v (zipWith _+ₙ_ v w) (left (zipV _+ₙ_ v w))) ≋ᵐ left (zipV _+ₙ_ (grp k v) (grp k w))
Sel-left zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) = Sl-left a a′ b b′ ∷ []
Sel-left (suc k) (d ∷ v)      (e ∷ w)        = ·-identityˡ _ ∷ Sel-left k v w

Sel-right : ∀ k (v w : Vec ℕ (suc (suc k))) →
  (Sel k v w ⊙ grpM k w (zipWith _+ₙ_ v w) (right (zipV _+ₙ_ v w))) ≋ᵐ right (zipV _+ₙ_ (grp k v) (grp k w))
Sel-right zero    (a ∷ b ∷ []) (a′ ∷ b′ ∷ []) = Sl-right a a′ b b′ ∷ []
Sel-right (suc k) (d ∷ v)      (e ∷ w)        = ·-identityˡ _ ∷ Sel-right k v w

------------------------------------------------------------------------
-- The two restrictions

-- γ(S ⊕ T) ≲ γS ⊕ γT.
γ-⊕ᵃ : ∀ k (X Y : Obj (suc (suc k))) → Restricts (proj₂ (γ k X ⊕ γ k Y)) (proj₂ (γ k (X ⊕ Y)))
γ-⊕ᵃ k (v , S) (w , T) = restricts (Emb k v w) λ x → begin
  act E (direct zg G H) x
    ≈⟨ act-+ᵗ E (act (left zg) G) (act (right zg) H) x ⟩
  act E (act (left zg) G) x + act E (act (right zg) H) x
    ≈⟨ +-cong (sym (act-comp E (left zg) G x)) (sym (act-comp E (right zg) H x)) ⟩
  act (E ⊙ left zg) G x + act (E ⊙ right zg) H x
    ≈⟨ +-cong (act-cong {As = E ⊙ left zg} (Emb-left k v w) (λ _ → refl) x)
              (act-cong {As = E ⊙ right zg} (Emb-right k v w) (λ _ → refl) x) ⟩
  act (grpM k v u (left z)) G x + act (grpM k w u (right z)) H x
    ≈⟨ sym (gsum k v w S T x) ⟩
  grpT k u (direct z S T) x ∎
  where
  u = zipWith _+ₙ_ v w
  z = zipV _+ₙ_ v w
  zg = zipV _+ₙ_ (grp k v) (grp k w)
  E = Emb k v w
  G = grpT k v S
  H = grpT k w T

-- γS ⊕ γT ≲ γ(S ⊕ T).
γ-⊕ᵇ : ∀ k (X Y : Obj (suc (suc k))) → Restricts (proj₂ (γ k (X ⊕ Y))) (proj₂ (γ k X ⊕ γ k Y))
γ-⊕ᵇ k (v , S) (w , T) = restricts (Sel k v w) λ x → begin
  act Q (grpT k u (direct z S T)) x
    ≈⟨ act-cong {As = Q} ≋ᵐ-refl (gsum k v w S T) x ⟩
  act Q (act LG G +ᵗ act RG H) x
    ≈⟨ act-+ᵗ Q (act LG G) (act RG H) x ⟩
  act Q (act LG G) x + act Q (act RG H) x
    ≈⟨ +-cong (sym (act-comp Q LG G x)) (sym (act-comp Q RG H x)) ⟩
  act (Q ⊙ LG) G x + act (Q ⊙ RG) H x
    ≈⟨ +-cong (act-cong {As = Q ⊙ LG} (Sel-left k v w) (λ _ → refl) x)
              (act-cong {As = Q ⊙ RG} (Sel-right k v w) (λ _ → refl) x) ⟩
  direct zg G H x ∎
  where
  u = zipWith _+ₙ_ v w
  z = zipV _+ₙ_ v w
  zg = zipV _+ₙ_ (grp k v) (grp k w)
  Q = Sel k v w
  LG = grpM k v u (left z)
  RG = grpM k w u (right z)
  G = grpT k v S
  H = grpT k w T

------------------------------------------------------------------------
-- Additivity of F∘γ

module Transport (k : ℕ) (M : OrderedMonoid) (A : AdditiveSpectrum (tensorAdditiveAlgebra k) M) where
  open OrderedMonoid M
  open AdditiveSpectrum A

  -- F∘γ is additive; F⟨2⟩ = 1 is not needed.
  γ-additive : ∀ (X Y : Obj (suc (suc k))) → F (γ k (X ⊕ Y)) ≡ F (γ k X) +ᵥ F (γ k Y)
  γ-additive X Y = E.trans (F-cong (γ-⊕ᵃ k X Y) (γ-⊕ᵇ k X Y)) (F-⊕ (γ k X) (γ k Y))

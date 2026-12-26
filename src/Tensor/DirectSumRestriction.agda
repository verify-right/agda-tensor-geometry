{-# OPTIONS --safe --without-K #-}
-- Monotonicity of the direct sum of tensors under restriction.
--
-- For tensors S, T of equal order, `Tensor.Legwise.Ops.direct z S T` is the block-diagonal tensor on
-- the legwise sum of the shapes (`Zip _+_`): it is `act (left z) S + act (right z) T`, where `left`
-- and `right` embed each leg into the first or second block.  Its entry is S(i) if every
-- coordinate lies in the first block, T(i) if every coordinate lies in the second block, and 0
-- otherwise.
--
-- Results, for restriction `Restricts S S′` (S′ is obtained from S by one matrix per leg):
--   `act-+ᵗ`            `act` is additive in the tensor;
--   `blkMaps`           the block-diagonal family of matrices diag(A_ℓ, B_ℓ), leg by leg;
--   `left-nat`, `right-nat`
--                       diag(A,B) ∘ left = left ∘ A  and  diag(A,B) ∘ right = right ∘ B;
--   `act-direct`        act (blkMaps As Bs) (direct S T) ≈ direct (act As S) (act Bs T);
--   `restricts-direct`  Restricts S S′ → Restricts T T′ → Restricts (direct S T) (direct S′ T′).
-- The proof uses only the semiring axioms.  It is the legwise form of the identity
-- diag(A,B)·(S⊕T) = AS ⊕ BT for block-diagonal matrices (Horn–Johnson, Matrix Analysis, §0.7).
-- That ⊕ is monotone for Strassen's restriction preorder is stated in Strassen, "The asymptotic
-- spectrum of tensors", J. reine angew. Math. 384 (1988), doi:10.1515/crll.1988.384.102, §1.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.DirectSumRestriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (medial)
open import Data.List.Base as List using (List)
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (direct; left; right)
open import Tensor.Restriction R using (Restricts; restricts)
open import Matrix.Base semiring using (delta-right)
open import Matrix.BlockCat semiring using (fin-cases; vcat; hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ)
open import Freyd.Cokernel semiring using (sum-split)

------------------------------------------------------------------------
-- Additivity of `act`

infixl 6 _+ᵗ_
_+ᵗ_ : ∀ {ds} → Tensor ds → Tensor ds → Tensor ds
(X +ᵗ Y) i = X i + Y i

sum-+ : ∀ n (f g : Fin n → Carrier) → sum {n} (λ i → f i + g i) ≈ sum {n} f + sum {n} g
sum-+ zero    f g = sym (+-identityˡ _)
sum-+ (suc n) f g = trans (+-cong refl (sum-+ n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
                          (medial _ _ _ _)

act-+ᵗ : ∀ {es ds} (As : Maps es ds) (X Y : Tensor ds) → act As (X +ᵗ Y) ≈ᵗ (act As X +ᵗ act As Y)
act-+ᵗ []                 X Y tt       = refl
act-+ᵗ (_∷_ {d = d} A As) X Y (j , js) =
  trans (sum-cong-≋ {d} (λ i → trans (*-cong refl (act-+ᵗ As (tail-at X i) (tail-at Y i) js))
                                     (distribˡ _ _ _)))
        (sum-+ d _ _)

+ᵗ-cong : ∀ {ds} {X X′ Y Y′ : Tensor ds} → X ≈ᵗ X′ → Y ≈ᵗ Y′ → (X +ᵗ Y) ≈ᵗ (X′ +ᵗ Y′)
+ᵗ-cong e f i = +-cong (e i) (f i)

------------------------------------------------------------------------
-- Block-diagonal matrices

private
  Zm : ∀ {m n} → Fin m → Fin n → Carrier
  Zm _ _ = 0#

-- diag(A, B) = [[A, 0], [0, B]].
blk : ∀ {e′ e″ d′ d″} → (Fin e′ → Fin d′ → Carrier) → (Fin e″ → Fin d″ → Carrier) →
      Fin (e′ +ₙ e″) → Fin (d′ +ₙ d″) → Carrier
blk A B = vcat (hcat A Zm) (hcat Zm B)

sum-null : ∀ n (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum {n} f ≈ 0#
sum-null n f h = trans (sum-cong-≋ {n} h) (sum-zero n)

private
  blk-ll : ∀ {e′ e″ d′ d″} (A : Fin e′ → Fin d′ → Carrier) (B : Fin e″ → Fin d″ → Carrier) a i →
           blk A B (a ↑ˡ e″) (i ↑ˡ d″) ≡ A a i
  blk-ll {d″ = d″} A B a i = E.trans (vcat-↑ˡ (hcat A Zm) (hcat Zm B) a (i ↑ˡ d″)) (hcat-↑ˡ A Zm a i)

  blk-lr : ∀ {e′ e″ d′ d″} (A : Fin e′ → Fin d′ → Carrier) (B : Fin e″ → Fin d″ → Carrier) a k →
           blk A B (a ↑ˡ e″) (d′ ↑ʳ k) ≡ 0#
  blk-lr {e″ = e″} {d′ = d′} A B a k = E.trans (vcat-↑ˡ (hcat A Zm) (hcat Zm B) a (d′ ↑ʳ k)) (hcat-↑ʳ A Zm a k)

  blk-rl : ∀ {e′ e″ d′ d″} (A : Fin e′ → Fin d′ → Carrier) (B : Fin e″ → Fin d″ → Carrier) b i →
           blk A B (e′ ↑ʳ b) (i ↑ˡ d″) ≡ 0#
  blk-rl {d″ = d″} A B b i = E.trans (vcat-↑ʳ (hcat A Zm) (hcat Zm B) b (i ↑ˡ d″)) (hcat-↑ˡ Zm B b i)

  blk-rr : ∀ {e′ e″ d′ d″} (A : Fin e′ → Fin d′ → Carrier) (B : Fin e″ → Fin d″ → Carrier) b k →
           blk A B (e′ ↑ʳ b) (d′ ↑ʳ k) ≡ B b k
  blk-rr {e′ = e′} {e″ = e″} {d′ = d′} A B b k = E.trans (vcat-↑ʳ (hcat A Zm) (hcat Zm B) b (d′ ↑ʳ k)) (hcat-↑ʳ (Zm {e″} {d′}) B b k)


  -- diag(A,B) · P where P embeds the first block (resp. the second block).
  lhs-left : ∀ {e′ e″ d′ d″} (A : Matrix e′ d′) (B : Matrix e″ d″) (P : Matrix (d′ +ₙ d″) d′) →
    (∀ a i → P (a ↑ˡ d″) i ≈ I a i) → (∀ b i → P (d′ ↑ʳ b) i ≈ 0#) →
    ∀ j i → sum {d′ +ₙ d″} (λ l → blk A B j l * P l i) ≈ blk A B j (i ↑ˡ d″)
  lhs-left {d′ = d′} {d″ = d″} A B P hl hr j i =
    trans (sum-split d′ d″ (λ l → blk A B j l * P l i))
      (trans (+-cong S1 (sum-null d″ _ (λ k → trans (*-cong refl (hr k i)) (zeroʳ _))))
             (+-identityʳ _))
    where
    S1 : sum {d′} (λ k → blk A B j (k ↑ˡ d″) * P (k ↑ˡ d″) i) ≈ blk A B j (i ↑ˡ d″)
    S1 = trans (sum-cong-≋ {d′} (λ k → *-cong refl (hl k i)))
               (delta-right i (λ k → blk A B j (k ↑ˡ d″)))

  lhs-right : ∀ {e′ e″ d′ d″} (A : Matrix e′ d′) (B : Matrix e″ d″) (P : Matrix (d′ +ₙ d″) d″) →
    (∀ a i → P (a ↑ˡ d″) i ≈ 0#) → (∀ b i → P (d′ ↑ʳ b) i ≈ I b i) →
    ∀ j i → sum {d′ +ₙ d″} (λ l → blk A B j l * P l i) ≈ blk A B j (d′ ↑ʳ i)
  lhs-right {d′ = d′} {d″ = d″} A B P hl hr j i =
    trans (sum-split d′ d″ (λ l → blk A B j l * P l i))
      (trans (+-cong (sum-null d′ _ (λ k → trans (*-cong refl (hl k i)) (zeroʳ _))) S2)
             (+-identityˡ _))
    where
    S2 : sum {d″} (λ k → blk A B j (d′ ↑ʳ k) * P (d′ ↑ʳ k) i) ≈ blk A B j (d′ ↑ʳ i)
    S2 = trans (sum-cong-≋ {d″} (λ k → *-cong refl (hr k i)))
               (delta-right i (λ k → blk A B j (d′ ↑ʳ k)))

-- One leg: diag(A,B) · (embedding of block 1) = (embedding of block 1) · A, for any matrices
-- P, Q with the entries of an embedding.
left-leg : ∀ {e′ e″ d′ d″} (A : Matrix e′ d′) (B : Matrix e″ d″)
  (P : Matrix (d′ +ₙ d″) d′) (Q : Matrix (e′ +ₙ e″) e′) →
  (∀ a i → P (a ↑ˡ d″) i ≈ I a i) → (∀ b i → P (d′ ↑ʳ b) i ≈ 0#) →
  (∀ a i → Q (a ↑ˡ e″) i ≈ I a i) → (∀ b i → Q (e′ ↑ʳ b) i ≈ 0#) →
  (blk A B · P) ≋ (Q · A)
left-leg {e′} {e″} {d′} {d″} A B P Q hl hr ql qr j i =
  trans (lhs-left A B P hl hr j i)
    (fin-cases e′ e″ (λ j → blk A B j (i ↑ˡ d″) ≈ sum {e′} (λ l → Q j l * A l i))
      (λ a → trans (reflexive (blk-ll A B a i))
               (sym (trans (sum-cong-≋ {e′} (λ l → *-cong (ql a l) refl)) (delta-left a (λ l → A l i)))))
      (λ b → trans (reflexive (blk-rl A B b i))
               (sym (sum-null e′ _ (λ l → trans (*-cong (qr b l) refl) (zeroˡ _)))))
      j)

right-leg : ∀ {e′ e″ d′ d″} (A : Matrix e′ d′) (B : Matrix e″ d″)
  (P : Matrix (d′ +ₙ d″) d″) (Q : Matrix (e′ +ₙ e″) e″) →
  (∀ a i → P (a ↑ˡ d″) i ≈ 0#) → (∀ b i → P (d′ ↑ʳ b) i ≈ I b i) →
  (∀ a i → Q (a ↑ˡ e″) i ≈ 0#) → (∀ b i → Q (e′ ↑ʳ b) i ≈ I b i) →
  (blk A B · P) ≋ (Q · B)
right-leg {e′} {e″} {d′} {d″} A B P Q hl hr ql qr j i =
  trans (lhs-right A B P hl hr j i)
    (fin-cases e′ e″ (λ j → blk A B j (d′ ↑ʳ i) ≈ sum {e″} (λ l → Q j l * B l i))
      (λ a → trans (reflexive (blk-lr A B a i))
               (sym (sum-null e″ _ (λ l → trans (*-cong (ql a l) refl) (zeroˡ _)))))
      (λ b → trans (reflexive (blk-rr A B b i))
               (sym (trans (sum-cong-≋ {e″} (λ l → *-cong (qr b l) refl)) (delta-left b (λ l → B l i)))))
      j)

------------------------------------------------------------------------
-- Block-diagonal families of matrices

blkMaps : ∀ {es′ es″ es ds′ ds″ ds} → Zip _+ₙ_ es′ es″ es → Zip _+ₙ_ ds′ ds″ ds →
          Maps es′ ds′ → Maps es″ ds″ → Maps es ds
blkMaps end      end      []       []       = []
blkMaps (leg ze) (leg zd) (A ∷ As) (B ∷ Bs) = blk A B ∷ blkMaps ze zd As Bs

-- The head matrix of a family, and the entries of the leg embeddings `left` and `right`.
hd : ∀ {e d} {es ds : List ℕ} → Maps (e List.∷ es) (d List.∷ ds) → Matrix e d
hd (A ∷ _) = A

left-ll : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) a i →
          hd (left (leg {d = d} {e = e} z)) (a ↑ˡ e) i ≈ I a i
left-ll {d} {e} z a i rewrite FP.splitAt-↑ˡ d a e = refl

left-rl : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) b i →
          hd (left (leg {d = d} {e = e} z)) (d ↑ʳ b) i ≈ 0#
left-rl {d} {e} z b i rewrite FP.splitAt-↑ʳ d e b = refl

right-ll : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) a i →
           hd (right (leg {d = d} {e = e} z)) (a ↑ˡ e) i ≈ 0#
right-ll {d} {e} z a i rewrite FP.splitAt-↑ˡ d a e = refl

right-rl : ∀ {d e ds es fs} (z : Zip _+ₙ_ ds es fs) b i →
           hd (right (leg {d = d} {e = e} z)) (d ↑ʳ b) i ≈ I b i
right-rl {d} {e} z b i rewrite FP.splitAt-↑ʳ d e b = refl

left-nat : ∀ {es′ es″ es ds′ ds″ ds} (ze : Zip _+ₙ_ es′ es″ es) (zd : Zip _+ₙ_ ds′ ds″ ds)
  (As : Maps es′ ds′) (Bs : Maps es″ ds″) → (blkMaps ze zd As Bs ⊙ left zd) ≋ᵐ (left ze ⊙ As)
left-nat end      end      []       []       = []
left-nat (leg {d = d′} {e = e′} ze) (leg {d = d} {e = e} zd) (A ∷ As) (B ∷ Bs) =
  left-leg A B (hd (left (leg {d = d} {e = e} zd))) (hd (left (leg {d = d′} {e = e′} ze))) (left-ll {d} {e} zd) (left-rl {d} {e} zd) (left-ll {d′} {e′} ze) (left-rl {d′} {e′} ze) ∷ left-nat ze zd As Bs

right-nat : ∀ {es′ es″ es ds′ ds″ ds} (ze : Zip _+ₙ_ es′ es″ es) (zd : Zip _+ₙ_ ds′ ds″ ds)
  (As : Maps es′ ds′) (Bs : Maps es″ ds″) → (blkMaps ze zd As Bs ⊙ right zd) ≋ᵐ (right ze ⊙ Bs)
right-nat end      end      []       []       = []
right-nat (leg {d = d′} {e = e′} ze) (leg {d = d} {e = e} zd) (A ∷ As) (B ∷ Bs) =
  right-leg A B (hd (right (leg {d = d} {e = e} zd))) (hd (right (leg {d = d′} {e = e′} ze))) (right-ll {d} {e} zd) (right-rl {d} {e} zd) (right-ll {d′} {e′} ze) (right-rl {d′} {e′} ze) ∷ right-nat ze zd As Bs

-- diag(A,B) acts on a direct sum blockwise.
act-direct : ∀ {es′ es″ es ds′ ds″ ds} (ze : Zip _+ₙ_ es′ es″ es) (zd : Zip _+ₙ_ ds′ ds″ ds)
  (As : Maps es′ ds′) (Bs : Maps es″ ds″) (T : Tensor ds′) (U : Tensor ds″) →
  act (blkMaps ze zd As Bs) (direct zd T U) ≈ᵗ direct ze (act As T) (act Bs U)
act-direct ze zd As Bs T U x = begin
  act M (direct zd T U) x
    ≈⟨ act-+ᵗ M (act (left zd) T) (act (right zd) U) x ⟩
  act M (act (left zd) T) x + act M (act (right zd) U) x
    ≈⟨ +-cong (sym (act-comp M (left zd) T x)) (sym (act-comp M (right zd) U x)) ⟩
  act (M ⊙ left zd) T x + act (M ⊙ right zd) U x
    ≈⟨ +-cong (act-cong {As = M ⊙ left zd} {As′ = left ze ⊙ As} (left-nat ze zd As Bs) (λ _ → refl) x)
              (act-cong {As = M ⊙ right zd} {As′ = right ze ⊙ Bs} (right-nat ze zd As Bs) (λ _ → refl) x) ⟩
  act (left ze ⊙ As) T x + act (right ze ⊙ Bs) U x
    ≈⟨ +-cong (act-comp (left ze) As T x) (act-comp (right ze) Bs U x) ⟩
  direct ze (act As T) (act Bs U) x ∎
  where M = blkMaps ze zd As Bs

direct-cong : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) {T T′ : Tensor ds} {U U′ : Tensor es} →
  T ≈ᵗ T′ → U ≈ᵗ U′ → direct z T U ≈ᵗ direct z T′ U′
direct-cong z p q x = +-cong (act-cong {As = left z} ≋ᵐ-refl p x) (act-cong {As = right z} ≋ᵐ-refl q x)

-- The direct sum is monotone for restriction.
restricts-direct : ∀ {es′ es″ es ds′ ds″ ds} (ze : Zip _+ₙ_ es′ es″ es) (zd : Zip _+ₙ_ ds′ ds″ ds)
  {S : Tensor ds′} {S′ : Tensor es′} {T : Tensor ds″} {T′ : Tensor es″} →
  Restricts S S′ → Restricts T T′ → Restricts (direct zd S T) (direct ze S′ T′)
restricts-direct ze zd {S} {T = T} (restricts As p) (restricts Bs q) =
  restricts (blkMaps ze zd As Bs) (λ x → trans (act-direct ze zd As Bs S T x) (direct-cong ze p q x))

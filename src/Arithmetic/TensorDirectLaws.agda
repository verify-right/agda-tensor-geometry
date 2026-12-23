{-# OPTIONS --safe --without-K #-}
-- The legwise direct sum of tensors with n legs, up to restriction: monotonicity, commutativity,
-- associativity and the zero unit, each with an explicit witness.
--
-- D v w X Y is `direct` of Tensor.Legwise on the canonical zip, with shape (v₁+w₁, …, vₙ+wₙ).
-- Per leg the block inclusions are Lm d e : (d+e)×d and Rm d e : (d+e)×e.  A restriction between
-- iterated direct sums reduces to identities between products of these matrices
-- (`act-D`: act G (X ⊕ Y) = act (G·L) X + act (G·R) Y).  Reindexings are selection matrices,
-- with (sel f · M) j i = M (f j) i, and the monotone witness is the block-diagonal matrix.
-- Direct sums of tensors: Christandl, Vrana, Zuiddam, J. Amer. Math. Soc. 36 (2023), §2,
-- https://arxiv.org/abs/1709.07851.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorDirectLaws {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_; toList; zipWith; replicate)
open import Data.Fin.Base using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong)
import Data.List.Base as L
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops R using (left; right; direct)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Zero R using (act-zero)
open import Tensor.PartitionRankRestrict R using (act-+)
open import Matrix.Base semiring using (delta-right)
open import Freyd.Cokernel semiring using (sum-split)
open import Matrix.BlockCat semiring using (fin-cases)
open import Arithmetic.IndexSelection R
open import Arithmetic.LegZip
open import Relation.Binary.Reasoning.Setoid setoid

Sh+ : ∀ {n} → Vec ℕ n → Vec ℕ n → Vec ℕ n
Sh+ = zipWith _+ₙ_

D : ∀ {n} (v w : Vec ℕ n) → Tensor (toList v) → Tensor (toList w) → Tensor (toList (Sh+ v w))
D v w = direct (zipV _+ₙ_ v w)

Lᵛ : ∀ {n} (v w : Vec ℕ n) → Maps (toList (Sh+ v w)) (toList v)
Lᵛ v w = left (zipV _+ₙ_ v w)

Rᵛ : ∀ {n} (v w : Vec ℕ n) → Maps (toList (Sh+ v w)) (toList w)
Rᵛ v w = right (zipV _+ₙ_ v w)

------------------------------------------------------------------------
-- Block inclusions on one leg

private
  headM : ∀ {e d} {xs ys : Shape} → Maps (e L.∷ xs) (d L.∷ ys) → Matrix e d
  headM (A ∷ _) = A

Lm : ∀ d e → Matrix (d +ₙ e) d
Lm d e = headM (left (leg {d = d} {e = e} end))

Rm : ∀ d e → Matrix (d +ₙ e) e
Rm d e = headM (right (leg {d = d} {e = e} end))

Lm-inl : ∀ {d e} a i → Lm d e (a ↑ˡ e) i ≈ I a i
Lm-inl {d} {e} a i rewrite splitAt-↑ˡ d a e = refl

Lm-inr : ∀ {d e} b i → Lm d e (d ↑ʳ b) i ≈ 0#
Lm-inr {d} {e} b i rewrite splitAt-↑ʳ d e b = refl

Rm-inl : ∀ {d e} a i → Rm d e (a ↑ˡ e) i ≈ 0#
Rm-inl {d} {e} a i rewrite splitAt-↑ˡ d a e = refl

Rm-inr : ∀ {d e} b i → Rm d e (d ↑ʳ b) i ≈ I b i
Rm-inr {d} {e} b i rewrite splitAt-↑ʳ d e b = refl

private
  null : ∀ {n} (f : Fin n → Carrier) → (∀ k → f k ≈ 0#) → sum f ≈ 0#
  null {n} f h = trans (sum-cong-≋ {n} h) (sum-zero n)

-- Products with the inclusions on the left: (Lm · M) = [M ; 0], (Rm · N) = [0 ; N].
Lm·-l : ∀ {d e m} (M : Matrix d m) a i → (Lm d e · M) (a ↑ˡ e) i ≈ M a i
Lm·-l {d} {e} M a i = trans (sum-cong-≋ {d} (λ k → *-cong (Lm-inl {d} {e} a k) refl)) (delta-left a (λ k → M k i))

Lm·-r : ∀ {d e m} (M : Matrix d m) b i → (Lm d e · M) (d ↑ʳ b) i ≈ 0#
Lm·-r {d} {e} M b i = null {d} _ (λ k → trans (*-cong (Lm-inr {d} {e} b k) refl) (zeroˡ _))

Rm·-l : ∀ {d e m} (N : Matrix e m) a i → (Rm d e · N) (a ↑ˡ e) i ≈ 0#
Rm·-l {d} {e} N a i = null {e} _ (λ k → trans (*-cong (Rm-inl {d} {e} a k) refl) (zeroˡ _))

Rm·-r : ∀ {d e m} (N : Matrix e m) b i → (Rm d e · N) (d ↑ʳ b) i ≈ N b i
Rm·-r {d} {e} N b i = trans (sum-cong-≋ {e} (λ k → *-cong (Rm-inr {d} {e} b k) refl)) (delta-left b (λ k → N k i))

-- Products with the inclusions on the right pick columns.
·Lm : ∀ {d e m} (N : Matrix m (d +ₙ e)) j k → (N · Lm d e) j k ≈ N j (k ↑ˡ e)
·Lm {d} {e} N j k = trans (sum-split d e _)
  (trans (+-cong (trans (sum-cong-≋ {d} (λ i → *-cong refl (Lm-inl {d} {e} i k))) (delta-right k (λ i → N j (i ↑ˡ e))))
                 (null {e} _ (λ i → trans (*-cong refl (Lm-inr {d} {e} i k)) (zeroʳ _))))
         (+-identityʳ _))

·Rm : ∀ {d e m} (N : Matrix m (d +ₙ e)) j k → (N · Rm d e) j k ≈ N j (d ↑ʳ k)
·Rm {d} {e} N j k = trans (sum-split d e _)
  (trans (+-cong (null {d} _ (λ i → trans (*-cong refl (Rm-inl {d} {e} i k)) (zeroʳ _)))
                 (trans (sum-cong-≋ {e} (λ i → *-cong refl (Rm-inr {d} {e} i k))) (delta-right k (λ i → N j (d ↑ʳ i)))))
         (+-identityˡ _))

-- Selection matrices.
sel· : ∀ {d e m} (f : Fin e → Fin d) (M : Matrix d m) j i → ((λ j′ → I (f j′)) · M) j i ≈ M (f j) i
sel· {d} f M j i = delta-left (f j) (λ k → M k i)

------------------------------------------------------------------------
-- Action on a direct sum

act-D : ∀ {n} {v w : Vec ℕ n} {es} (G : Maps es (toList (Sh+ v w))) (X : Tensor (toList v)) (Y : Tensor (toList w)) j →
  act G (D v w X Y) j ≈ act (G ⊙ Lᵛ v w) X j + act (G ⊙ Rᵛ v w) Y j
act-D {v = v} {w} G X Y j = trans (act-+ G (act (Lᵛ v w) X) (act (Rᵛ v w) Y) j)
  (+-cong (sym (act-comp G (Lᵛ v w) X j)) (sym (act-comp G (Rᵛ v w) Y j)))

------------------------------------------------------------------------
-- Monotonicity: the block-diagonal witness

Cm : ∀ {d d′ e e′} → Matrix d′ d → Matrix e′ e → Matrix (d′ +ₙ e′) (d +ₙ e)
Cm {d} {d′} A B j i =
  [ (λ a → [ (λ k → A a k) , (λ _ → 0#) ] (splitAt d i)) , (λ b → [ (λ _ → 0#) , (λ k → B b k) ] (splitAt d i)) ] (splitAt d′ j)

private
  Cm-ll : ∀ {d d′ e e′} (A : Matrix d′ d) (B : Matrix e′ e) a k → Cm A B (a ↑ˡ e′) (k ↑ˡ e) ≈ A a k
  Cm-ll {d} {d′} {e} {e′} A B a k rewrite splitAt-↑ˡ d′ a e′ | splitAt-↑ˡ d k e = refl

  Cm-lr : ∀ {d d′ e e′} (A : Matrix d′ d) (B : Matrix e′ e) a k → Cm A B (a ↑ˡ e′) (d ↑ʳ k) ≈ 0#
  Cm-lr {d} {d′} {e} {e′} A B a k rewrite splitAt-↑ˡ d′ a e′ | splitAt-↑ʳ d e k = refl

  Cm-rl : ∀ {d d′ e e′} (A : Matrix d′ d) (B : Matrix e′ e) b k → Cm A B (d′ ↑ʳ b) (k ↑ˡ e) ≈ 0#
  Cm-rl {d} {d′} {e} {e′} A B b k rewrite splitAt-↑ʳ d′ e′ b | splitAt-↑ˡ d k e = refl

  Cm-rr : ∀ {d d′ e e′} (A : Matrix d′ d) (B : Matrix e′ e) b k → Cm A B (d′ ↑ʳ b) (d ↑ʳ k) ≈ B b k
  Cm-rr {d} {d′} {e} {e′} A B b k rewrite splitAt-↑ʳ d′ e′ b | splitAt-↑ʳ d e k = refl

Cm·Lm : ∀ {d d′ e e′} (A : Matrix d′ d) (B : Matrix e′ e) → (Cm A B · Lm d e) ≋ (Lm d′ e′ · A)
Cm·Lm {d} {d′} {e} {e′} A B j k = trans (·Lm (Cm A B) j k)
  (fin-cases d′ e′ (λ j′ → Cm A B j′ (k ↑ˡ e) ≈ (Lm d′ e′ · A) j′ k)
    (λ a → trans (Cm-ll A B a k) (sym (Lm·-l {d′} {e′} A a k)))
    (λ b → trans (Cm-rl A B b k) (sym (Lm·-r {d′} {e′} A b k))) j)

Cm·Rm : ∀ {d d′ e e′} (A : Matrix d′ d) (B : Matrix e′ e) → (Cm A B · Rm d e) ≋ (Rm d′ e′ · B)
Cm·Rm {d} {d′} {e} {e′} A B j k = trans (·Rm (Cm A B) j k)
  (fin-cases d′ e′ (λ j′ → Cm A B j′ (d ↑ʳ k) ≈ (Rm d′ e′ · B) j′ k)
    (λ a → trans (Cm-lr A B a k) (sym (Rm·-l {d′} {e′} B a k)))
    (λ b → trans (Cm-rr A B b k) (sym (Rm·-r {d′} {e′} B b k))) j)

Cmaps : ∀ {n} (v v′ w w′ : Vec ℕ n) → Maps (toList v′) (toList v) → Maps (toList w′) (toList w) →
  Maps (toList (Sh+ v′ w′)) (toList (Sh+ v w))
Cmaps [] [] [] [] [] [] = []
Cmaps (d ∷ v) (d′ ∷ v′) (e ∷ w) (e′ ∷ w′) (A ∷ As) (B ∷ Bs) = Cm A B ∷ Cmaps v v′ w w′ As Bs

Cmaps-L : ∀ {n} (v v′ w w′ : Vec ℕ n) (As : Maps (toList v′) (toList v)) (Bs : Maps (toList w′) (toList w)) →
  (Cmaps v v′ w w′ As Bs ⊙ Lᵛ v w) ≋ᵐ (Lᵛ v′ w′ ⊙ As)
Cmaps-L [] [] [] [] [] [] = []
Cmaps-L (d ∷ v) (d′ ∷ v′) (e ∷ w) (e′ ∷ w′) (A ∷ As) (B ∷ Bs) = Cm·Lm A B ∷ Cmaps-L v v′ w w′ As Bs

Cmaps-R : ∀ {n} (v v′ w w′ : Vec ℕ n) (As : Maps (toList v′) (toList v)) (Bs : Maps (toList w′) (toList w)) →
  (Cmaps v v′ w w′ As Bs ⊙ Rᵛ v w) ≋ᵐ (Rᵛ v′ w′ ⊙ Bs)
Cmaps-R [] [] [] [] [] [] = []
Cmaps-R (d ∷ v) (d′ ∷ v′) (e ∷ w) (e′ ∷ w′) (A ∷ As) (B ∷ Bs) = Cm·Rm A B ∷ Cmaps-R v v′ w w′ As Bs

-- X ≥ X′ and Y ≥ Y′ give X ⊕ Y ≥ X′ ⊕ Y′.
restricts-D : ∀ {n} {v v′ w w′ : Vec ℕ n} {X : Tensor (toList v)} {X′ : Tensor (toList v′)}
  {Y : Tensor (toList w)} {Y′ : Tensor (toList w′)} →
  Restricts X X′ → Restricts Y Y′ → Restricts (D v w X Y) (D v′ w′ X′ Y′)
restricts-D {v = v} {v′ = v′} {w = w} {w′ = w′} {X = X} {X′ = X′} {Y = Y} {Y′ = Y′} (restricts As p) (restricts Bs q) =
  restricts (Cmaps v v′ w w′ As Bs) λ j → begin
    act (Cmaps v v′ w w′ As Bs) (D v w X Y) j
      ≈⟨ act-D (Cmaps v v′ w w′ As Bs) X Y j ⟩
    act (Cmaps v v′ w w′ As Bs ⊙ Lᵛ v w) X j + act (Cmaps v v′ w w′ As Bs ⊙ Rᵛ v w) Y j
      ≈⟨ +-cong (act-cong (Cmaps-L v v′ w w′ As Bs) (λ _ → refl) j) (act-cong (Cmaps-R v v′ w w′ As Bs) (λ _ → refl) j) ⟩
    act (Lᵛ v′ w′ ⊙ As) X j + act (Rᵛ v′ w′ ⊙ Bs) Y j
      ≈⟨ +-cong (act-comp (Lᵛ v′ w′) As X j) (act-comp (Rᵛ v′ w′) Bs Y j) ⟩
    act (Lᵛ v′ w′) (act As X) j + act (Rᵛ v′ w′) (act Bs Y) j
      ≈⟨ +-cong (act-cong {As = Lᵛ v′ w′} ≋ᵐ-refl p j) (act-cong {As = Rᵛ v′ w′} ≋ᵐ-refl q j) ⟩
    D v′ w′ X′ Y′ j ∎

------------------------------------------------------------------------
-- Commutativity

private
  cong-≡ : ∀ {m n} (M : Matrix m n) {x y} → x ≡ y → ∀ i → M x i ≈ M y i
  cong-≡ M eq i = reflexive (cong (λ z → M z i) eq)

swσ : ∀ d e → Fin (e +ₙ d) → Fin (d +ₙ e)
swσ d e j = [ (λ b → d ↑ʳ b) , (λ a → a ↑ˡ e) ] (splitAt e j)

private
  swσ-inl : ∀ d e (b : Fin e) → swσ d e (b ↑ˡ d) ≡ d ↑ʳ b
  swσ-inl d e b rewrite splitAt-↑ˡ e b d = PE.refl

  swσ-inr : ∀ d e (a : Fin d) → swσ d e (e ↑ʳ a) ≡ a ↑ˡ e
  swσ-inr d e a rewrite splitAt-↑ʳ e d a = PE.refl

  sw-L : ∀ d e → ((λ j → I (swσ d e j)) · Lm d e) ≋ Rm e d
  sw-L d e j k = trans (sel· (swσ d e) (Lm d e) j k)
    (fin-cases e d (λ j′ → Lm d e (swσ d e j′) k ≈ Rm e d j′ k)
      (λ b → trans (cong-≡ (Lm d e) (swσ-inl d e b) k) (trans (Lm-inr {d} {e} b k) (sym (Rm-inl {e} {d} b k))))
      (λ a → trans (cong-≡ (Lm d e) (swσ-inr d e a) k) (trans (Lm-inl {d} {e} a k) (sym (Rm-inr {e} {d} a k)))) j)

  sw-R : ∀ d e → ((λ j → I (swσ d e j)) · Rm d e) ≋ Lm e d
  sw-R d e j k = trans (sel· (swσ d e) (Rm d e) j k)
    (fin-cases e d (λ j′ → Rm d e (swσ d e j′) k ≈ Lm e d j′ k)
      (λ b → trans (cong-≡ (Rm d e) (swσ-inl d e b) k) (trans (Rm-inr {d} {e} b k) (sym (Lm-inl {e} {d} b k))))
      (λ a → trans (cong-≡ (Rm d e) (swσ-inr d e a) k) (trans (Rm-inl {d} {e} a k) (sym (Lm-inr {e} {d} a k)))) j)

swap-maps : ∀ {n} (v w : Vec ℕ n) → IMaps (toList (Sh+ w v)) (toList (Sh+ v w))
swap-maps [] [] = ε
swap-maps (d ∷ v) (e ∷ w) = swσ d e ◂ swap-maps v w

private
  swap-L : ∀ {n} (v w : Vec ℕ n) → (sel (swap-maps v w) ⊙ Lᵛ v w) ≋ᵐ Rᵛ w v
  swap-L [] [] = []
  swap-L (d ∷ v) (e ∷ w) = sw-L d e ∷ swap-L v w

  swap-R : ∀ {n} (v w : Vec ℕ n) → (sel (swap-maps v w) ⊙ Rᵛ v w) ≋ᵐ Lᵛ w v
  swap-R [] [] = []
  swap-R (d ∷ v) (e ∷ w) = sw-R d e ∷ swap-R v w

-- X ⊕ Y ≥ Y ⊕ X
restricts-D-comm : ∀ {n} (v w : Vec ℕ n) (X : Tensor (toList v)) (Y : Tensor (toList w)) →
  Restricts (D v w X Y) (D w v Y X)
restricts-D-comm v w X Y = restricts (sel (swap-maps v w)) λ j → begin
  act (sel (swap-maps v w)) (D v w X Y) j
    ≈⟨ act-D (sel (swap-maps v w)) X Y j ⟩
  act (sel (swap-maps v w) ⊙ Lᵛ v w) X j + act (sel (swap-maps v w) ⊙ Rᵛ v w) Y j
    ≈⟨ +-cong (act-cong (swap-L v w) (λ _ → refl) j) (act-cong (swap-R v w) (λ _ → refl) j) ⟩
  act (Rᵛ w v) X j + act (Lᵛ w v) Y j
    ≈⟨ +-comm _ _ ⟩
  D w v Y X j ∎

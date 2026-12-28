{-# OPTIONS --safe --without-K #-}
-- The legwise direct sum of tensors with n legs, up to restriction: monotonicity, commutativity,
-- associativity and the zero unit, each with an explicit witness.
--
-- D v w X Y is `direct` of Tensor.Legwise on the canonical zip, with shape (v₁+w₁, …, vₙ+wₙ).
-- Per leg the block inclusions are Lm d e : (d+e)×d and Rm d e : (d+e)×e.  A restriction between
-- iterated direct sums reduces to identities between products of these matrices
-- (`act-D`: act G (X ⊕ Y) = act (G·L) X + act (G·R) Y).  Reindexings are selection matrices,
-- with (graph f · M) j i = M (f j) i, and the monotone witness is the block-diagonal matrix.
-- Direct sums of tensors: Christandl, Vrana, Zuiddam, J. Amer. Math. Soc. 36 (2023), §2,
-- https://arxiv.org/abs/1709.07851.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorDirectLaws {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ; suc) renaming (_+_ to _+ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_; toList; zipWith; replicate)
open import Data.Fin.Base using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_])
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong)
import Data.List.Base as L
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops R using (left; right; direct)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
open import Tensor.Zero R using (act-zero)
open import Tensor.PartitionRankRestrict R using (act-+)
open import Matrix.Base semiring using (delta-right; ·-assoc)
open import Freyd.Cokernel semiring using (sum-split)
open import Matrix.BlockCat semiring using (fin-cases)
open import Tensor.Reindex R using (Legs; []; _∷_; at; graph; act-graph)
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

swap-maps : ∀ {n} (v w : Vec ℕ n) → Legs (toList (Sh+ w v)) (toList (Sh+ v w))
swap-maps [] [] = []
swap-maps (d ∷ v) (e ∷ w) = swσ d e ∷ swap-maps v w

private
  swap-L : ∀ {n} (v w : Vec ℕ n) → (graph (swap-maps v w) ⊙ Lᵛ v w) ≋ᵐ Rᵛ w v
  swap-L [] [] = []
  swap-L (d ∷ v) (e ∷ w) = sw-L d e ∷ swap-L v w

  swap-R : ∀ {n} (v w : Vec ℕ n) → (graph (swap-maps v w) ⊙ Rᵛ v w) ≋ᵐ Lᵛ w v
  swap-R [] [] = []
  swap-R (d ∷ v) (e ∷ w) = sw-R d e ∷ swap-R v w

-- X ⊕ Y ≥ Y ⊕ X
restricts-D-comm : ∀ {n} (v w : Vec ℕ n) (X : Tensor (toList v)) (Y : Tensor (toList w)) →
  Restricts (D v w X Y) (D w v Y X)
restricts-D-comm v w X Y = restricts (graph (swap-maps v w)) λ j → begin
  act (graph (swap-maps v w)) (D v w X Y) j
    ≈⟨ act-D (graph (swap-maps v w)) X Y j ⟩
  act (graph (swap-maps v w) ⊙ Lᵛ v w) X j + act (graph (swap-maps v w) ⊙ Rᵛ v w) Y j
    ≈⟨ +-cong (act-cong (swap-L v w) (λ _ → refl) j) (act-cong (swap-R v w) (λ _ → refl) j) ⟩
  act (Rᵛ w v) X j + act (Lᵛ w v) Y j
    ≈⟨ +-comm _ _ ⟩
  D w v Y X j ∎

------------------------------------------------------------------------
-- Associativity.  Coordinates of Fin (d+(e+f)) (type y) and Fin ((d+e)+f) (type x), by block:
--   y₁ a = a ↑ˡ (e+f), y₂ b = d ↑ʳ (b ↑ˡ f), y₃ c = d ↑ʳ (e ↑ʳ c)
--   x₁ a = (a ↑ˡ e) ↑ˡ f, x₂ b = (d ↑ʳ b) ↑ˡ f, x₃ c = (d+e) ↑ʳ c.

module _ (d e f : ℕ) where
  y₁ : Fin d → Fin (d +ₙ (e +ₙ f))
  y₁ a = a ↑ˡ (e +ₙ f)
  y₂ : Fin e → Fin (d +ₙ (e +ₙ f))
  y₂ b = d ↑ʳ (b ↑ˡ f)
  y₃ : Fin f → Fin (d +ₙ (e +ₙ f))
  y₃ c = d ↑ʳ (e ↑ʳ c)
  x₁ : Fin d → Fin ((d +ₙ e) +ₙ f)
  x₁ a = (a ↑ˡ e) ↑ˡ f
  x₂ : Fin e → Fin ((d +ₙ e) +ₙ f)
  x₂ b = (d ↑ʳ b) ↑ˡ f
  x₃ : Fin f → Fin ((d +ₙ e) +ₙ f)
  x₃ c = (d +ₙ e) ↑ʳ c

  asσF : Fin (d +ₙ (e +ₙ f)) → Fin ((d +ₙ e) +ₙ f)
  asσF j = [ x₁ , (λ w → [ x₂ , x₃ ] (splitAt e w)) ] (splitAt d j)

  asσB : Fin ((d +ₙ e) +ₙ f) → Fin (d +ₙ (e +ₙ f))
  asσB j = [ (λ u → [ y₁ , y₂ ] (splitAt d u)) , y₃ ] (splitAt (d +ₙ e) j)

  caseY : ∀ {a} (P : Fin (d +ₙ (e +ₙ f)) → Set a) → (∀ a → P (y₁ a)) → (∀ b → P (y₂ b)) → (∀ c → P (y₃ c)) → ∀ j → P j
  caseY P p₁ p₂ p₃ = fin-cases d (e +ₙ f) P p₁ (λ w → fin-cases e f (λ w′ → P (d ↑ʳ w′)) p₂ p₃ w)

  caseX : ∀ {a} (P : Fin ((d +ₙ e) +ₙ f) → Set a) → (∀ a → P (x₁ a)) → (∀ b → P (x₂ b)) → (∀ c → P (x₃ c)) → ∀ j → P j
  caseX P p₁ p₂ p₃ = fin-cases (d +ₙ e) f P (λ u → fin-cases d e (λ u′ → P (u′ ↑ˡ f)) p₁ p₂ u) p₃

  asσF-y₁ : ∀ a → asσF (y₁ a) ≡ x₁ a
  asσF-y₁ a rewrite splitAt-↑ˡ d a (e +ₙ f) = PE.refl
  asσF-y₂ : ∀ b → asσF (y₂ b) ≡ x₂ b
  asσF-y₂ b rewrite splitAt-↑ʳ d (e +ₙ f) (b ↑ˡ f) | splitAt-↑ˡ e b f = PE.refl
  asσF-y₃ : ∀ c → asσF (y₃ c) ≡ x₃ c
  asσF-y₃ c rewrite splitAt-↑ʳ d (e +ₙ f) (e ↑ʳ c) | splitAt-↑ʳ e f c = PE.refl
  asσB-x₁ : ∀ a → asσB (x₁ a) ≡ y₁ a
  asσB-x₁ a rewrite splitAt-↑ˡ (d +ₙ e) (a ↑ˡ e) f | splitAt-↑ˡ d a e = PE.refl
  asσB-x₂ : ∀ b → asσB (x₂ b) ≡ y₂ b
  asσB-x₂ b rewrite splitAt-↑ˡ (d +ₙ e) (d ↑ʳ b) f | splitAt-↑ʳ d e b = PE.refl
  asσB-x₃ : ∀ c → asσB (x₃ c) ≡ y₃ c
  asσB-x₃ c rewrite splitAt-↑ʳ (d +ₙ e) f c = PE.refl

  -- The six composite block matrices: x-side (nested left) and y-side (nested right).
  M₁ : Matrix ((d +ₙ e) +ₙ f) d
  M₁ = Lm (d +ₙ e) f · Lm d e
  M₂ : Matrix ((d +ₙ e) +ₙ f) e
  M₂ = Lm (d +ₙ e) f · Rm d e
  M₃ : Matrix ((d +ₙ e) +ₙ f) f
  M₃ = Rm (d +ₙ e) f
  N₁ : Matrix (d +ₙ (e +ₙ f)) d
  N₁ = Lm d (e +ₙ f)
  N₂ : Matrix (d +ₙ (e +ₙ f)) e
  N₂ = Rm d (e +ₙ f) · Lm e f
  N₃ : Matrix (d +ₙ (e +ₙ f)) f
  N₃ = Rm d (e +ₙ f) · Rm e f

  -- Entries at the block coordinates: Mₖ at xₜ and Nₖ at yₜ are I for k = t and 0 otherwise.
  M₁x₁ : ∀ a i → M₁ (x₁ a) i ≈ I a i
  M₁x₁ a i = trans (Lm·-l {d +ₙ e} {f} (Lm d e) (a ↑ˡ e) i) (Lm-inl {d} {e} a i)
  M₁x₂ : ∀ b i → M₁ (x₂ b) i ≈ 0#
  M₁x₂ b i = trans (Lm·-l {d +ₙ e} {f} (Lm d e) (d ↑ʳ b) i) (Lm-inr {d} {e} b i)
  M₁x₃ : ∀ c i → M₁ (x₃ c) i ≈ 0#
  M₁x₃ c i = Lm·-r {d +ₙ e} {f} (Lm d e) c i
  M₂x₁ : ∀ a i → M₂ (x₁ a) i ≈ 0#
  M₂x₁ a i = trans (Lm·-l {d +ₙ e} {f} (Rm d e) (a ↑ˡ e) i) (Rm-inl {d} {e} a i)
  M₂x₂ : ∀ b i → M₂ (x₂ b) i ≈ I b i
  M₂x₂ b i = trans (Lm·-l {d +ₙ e} {f} (Rm d e) (d ↑ʳ b) i) (Rm-inr {d} {e} b i)
  M₂x₃ : ∀ c i → M₂ (x₃ c) i ≈ 0#
  M₂x₃ c i = Lm·-r {d +ₙ e} {f} (Rm d e) c i
  M₃x₁ : ∀ a i → M₃ (x₁ a) i ≈ 0#
  M₃x₁ a i = Rm-inl {d +ₙ e} {f} (a ↑ˡ e) i
  M₃x₂ : ∀ b i → M₃ (x₂ b) i ≈ 0#
  M₃x₂ b i = Rm-inl {d +ₙ e} {f} (d ↑ʳ b) i
  M₃x₃ : ∀ c i → M₃ (x₃ c) i ≈ I c i
  M₃x₃ c i = Rm-inr {d +ₙ e} {f} c i
  N₁y₁ : ∀ a i → N₁ (y₁ a) i ≈ I a i
  N₁y₁ a i = Lm-inl {d} {e +ₙ f} a i
  N₁y₂ : ∀ b i → N₁ (y₂ b) i ≈ 0#
  N₁y₂ b i = Lm-inr {d} {e +ₙ f} (b ↑ˡ f) i
  N₁y₃ : ∀ c i → N₁ (y₃ c) i ≈ 0#
  N₁y₃ c i = Lm-inr {d} {e +ₙ f} (e ↑ʳ c) i
  N₂y₁ : ∀ a i → N₂ (y₁ a) i ≈ 0#
  N₂y₁ a i = Rm·-l {d} {e +ₙ f} (Lm e f) a i
  N₂y₂ : ∀ b i → N₂ (y₂ b) i ≈ I b i
  N₂y₂ b i = trans (Rm·-r {d} {e +ₙ f} (Lm e f) (b ↑ˡ f) i) (Lm-inl {e} {f} b i)
  N₂y₃ : ∀ c i → N₂ (y₃ c) i ≈ 0#
  N₂y₃ c i = trans (Rm·-r {d} {e +ₙ f} (Lm e f) (e ↑ʳ c) i) (Lm-inr {e} {f} c i)
  N₃y₁ : ∀ a i → N₃ (y₁ a) i ≈ 0#
  N₃y₁ a i = Rm·-l {d} {e +ₙ f} (Rm e f) a i
  N₃y₂ : ∀ b i → N₃ (y₂ b) i ≈ 0#
  N₃y₂ b i = trans (Rm·-r {d} {e +ₙ f} (Rm e f) (b ↑ˡ f) i) (Rm-inl {e} {f} b i)
  N₃y₃ : ∀ c i → N₃ (y₃ c) i ≈ I c i
  N₃y₃ c i = trans (Rm·-r {d} {e +ₙ f} (Rm e f) (e ↑ʳ c) i) (Rm-inr {e} {f} c i)

  -- Selection by asσF / asσB turns agreement at the block coordinates into agreement everywhere.
  fwd : ∀ {m} (M : Matrix ((d +ₙ e) +ₙ f) m) (N : Matrix (d +ₙ (e +ₙ f)) m) →
    (∀ a i → M (x₁ a) i ≈ N (y₁ a) i) → (∀ b i → M (x₂ b) i ≈ N (y₂ b) i) → (∀ c i → M (x₃ c) i ≈ N (y₃ c) i) →
    ∀ j i → ((λ j′ → I (asσF j′)) · M) j i ≈ N j i
  fwd M N p₁ p₂ p₃ j i = trans (sel· asσF M j i)
    (caseY (λ j′ → M (asσF j′) i ≈ N j′ i)
      (λ a → trans (cong-≡ M (asσF-y₁ a) i) (p₁ a i))
      (λ b → trans (cong-≡ M (asσF-y₂ b) i) (p₂ b i))
      (λ c → trans (cong-≡ M (asσF-y₃ c) i) (p₃ c i)) j)

  bwd : ∀ {m} (M : Matrix ((d +ₙ e) +ₙ f) m) (N : Matrix (d +ₙ (e +ₙ f)) m) →
    (∀ a i → M (x₁ a) i ≈ N (y₁ a) i) → (∀ b i → M (x₂ b) i ≈ N (y₂ b) i) → (∀ c i → M (x₃ c) i ≈ N (y₃ c) i) →
    ∀ j i → ((λ j′ → I (asσB j′)) · N) j i ≈ M j i
  bwd M N p₁ p₂ p₃ j i = trans (sel· asσB N j i)
    (caseX (λ j′ → N (asσB j′) i ≈ M j′ i)
      (λ a → trans (cong-≡ N (asσB-x₁ a) i) (sym (p₁ a i)))
      (λ b → trans (cong-≡ N (asσB-x₂ b) i) (sym (p₂ b i)))
      (λ c → trans (cong-≡ N (asσB-x₃ c) i) (sym (p₃ c i))) j)

  agree₁ : (∀ a i → M₁ (x₁ a) i ≈ N₁ (y₁ a) i) × (∀ b i → M₁ (x₂ b) i ≈ N₁ (y₂ b) i) × (∀ c i → M₁ (x₃ c) i ≈ N₁ (y₃ c) i)
  agree₁ = (λ a i → trans (M₁x₁ a i) (sym (N₁y₁ a i))) , (λ b i → trans (M₁x₂ b i) (sym (N₁y₂ b i))) , (λ c i → trans (M₁x₃ c i) (sym (N₁y₃ c i)))
  agree₂ : (∀ a i → M₂ (x₁ a) i ≈ N₂ (y₁ a) i) × (∀ b i → M₂ (x₂ b) i ≈ N₂ (y₂ b) i) × (∀ c i → M₂ (x₃ c) i ≈ N₂ (y₃ c) i)
  agree₂ = (λ a i → trans (M₂x₁ a i) (sym (N₂y₁ a i))) , (λ b i → trans (M₂x₂ b i) (sym (N₂y₂ b i))) , (λ c i → trans (M₂x₃ c i) (sym (N₂y₃ c i)))
  agree₃ : (∀ a i → M₃ (x₁ a) i ≈ N₃ (y₁ a) i) × (∀ b i → M₃ (x₂ b) i ≈ N₃ (y₂ b) i) × (∀ c i → M₃ (x₃ c) i ≈ N₃ (y₃ c) i)
  agree₃ = (λ a i → trans (M₃x₁ a i) (sym (N₃y₁ a i))) , (λ b i → trans (M₃x₂ b i) (sym (N₃y₂ b i))) , (λ c i → trans (M₃x₃ c i) (sym (N₃y₃ c i)))

  -- (G · L₁) · L₂ ≋ N₁ etc. for G = selection by asσF, and the reverse for asσB.
  AA₁ : ((((λ j → I (asσF j)) · Lm (d +ₙ e) f) · Lm d e)) ≋ N₁
  AA₁ j i = trans (·-assoc (λ j′ → I (asσF j′)) (Lm (d +ₙ e) f) (Lm d e) j i)
    (fwd M₁ N₁ (proj₁ agree₁) (proj₁ (proj₂ agree₁)) (proj₂ (proj₂ agree₁)) j i)
  AA₂ : ((((λ j → I (asσF j)) · Lm (d +ₙ e) f) · Rm d e)) ≋ N₂
  AA₂ j i = trans (·-assoc (λ j′ → I (asσF j′)) (Lm (d +ₙ e) f) (Rm d e) j i)
    (fwd M₂ N₂ (proj₁ agree₂) (proj₁ (proj₂ agree₂)) (proj₂ (proj₂ agree₂)) j i)
  AA₃ : ((λ j → I (asσF j)) · Rm (d +ₙ e) f) ≋ N₃
  AA₃ = fwd M₃ N₃ (proj₁ agree₃) (proj₁ (proj₂ agree₃)) (proj₂ (proj₂ agree₃))
  BB₁ : ((λ j → I (asσB j)) · Lm d (e +ₙ f)) ≋ M₁
  BB₁ = bwd M₁ N₁ (proj₁ agree₁) (proj₁ (proj₂ agree₁)) (proj₂ (proj₂ agree₁))
  BB₂ : (((λ j → I (asσB j)) · Rm d (e +ₙ f)) · Lm e f) ≋ M₂
  BB₂ j i = trans (·-assoc (λ j′ → I (asσB j′)) (Rm d (e +ₙ f)) (Lm e f) j i)
    (bwd M₂ N₂ (proj₁ agree₂) (proj₁ (proj₂ agree₂)) (proj₂ (proj₂ agree₂)) j i)
  BB₃ : (((λ j → I (asσB j)) · Rm d (e +ₙ f)) · Rm e f) ≋ M₃
  BB₃ j i = trans (·-assoc (λ j′ → I (asσB j′)) (Rm d (e +ₙ f)) (Rm e f) j i)
    (bwd M₃ N₃ (proj₁ agree₃) (proj₁ (proj₂ agree₃)) (proj₂ (proj₂ agree₃)) j i)

as-maps : ∀ {n} (u v w : Vec ℕ n) → Legs (toList (Sh+ u (Sh+ v w))) (toList (Sh+ (Sh+ u v) w))
as-maps [] [] [] = []
as-maps (d ∷ u) (e ∷ v) (f ∷ w) = asσF d e f ∷ as-maps u v w

as-maps′ : ∀ {n} (u v w : Vec ℕ n) → Legs (toList (Sh+ (Sh+ u v) w)) (toList (Sh+ u (Sh+ v w)))
as-maps′ [] [] [] = []
as-maps′ (d ∷ u) (e ∷ v) (f ∷ w) = asσB d e f ∷ as-maps′ u v w

private
  AAL₁ : ∀ {n} (u v w : Vec ℕ n) →
    ((graph (as-maps u v w) ⊙ Lᵛ (Sh+ u v) w) ⊙ Lᵛ u v) ≋ᵐ Lᵛ u (Sh+ v w)
  AAL₁ [] [] [] = []
  AAL₁ (d ∷ u) (e ∷ v) (f ∷ w) = AA₁ d e f ∷ AAL₁ u v w

  AAL₂ : ∀ {n} (u v w : Vec ℕ n) →
    ((graph (as-maps u v w) ⊙ Lᵛ (Sh+ u v) w) ⊙ Rᵛ u v) ≋ᵐ (Rᵛ u (Sh+ v w) ⊙ Lᵛ v w)
  AAL₂ [] [] [] = []
  AAL₂ (d ∷ u) (e ∷ v) (f ∷ w) = AA₂ d e f ∷ AAL₂ u v w

  AAL₃ : ∀ {n} (u v w : Vec ℕ n) →
    (graph (as-maps u v w) ⊙ Rᵛ (Sh+ u v) w) ≋ᵐ (Rᵛ u (Sh+ v w) ⊙ Rᵛ v w)
  AAL₃ [] [] [] = []
  AAL₃ (d ∷ u) (e ∷ v) (f ∷ w) = AA₃ d e f ∷ AAL₃ u v w

  BBL₁ : ∀ {n} (u v w : Vec ℕ n) →
    (graph (as-maps′ u v w) ⊙ Lᵛ u (Sh+ v w)) ≋ᵐ (Lᵛ (Sh+ u v) w ⊙ Lᵛ u v)
  BBL₁ [] [] [] = []
  BBL₁ (d ∷ u) (e ∷ v) (f ∷ w) = BB₁ d e f ∷ BBL₁ u v w

  BBL₂ : ∀ {n} (u v w : Vec ℕ n) →
    ((graph (as-maps′ u v w) ⊙ Rᵛ u (Sh+ v w)) ⊙ Lᵛ v w) ≋ᵐ (Lᵛ (Sh+ u v) w ⊙ Rᵛ u v)
  BBL₂ [] [] [] = []
  BBL₂ (d ∷ u) (e ∷ v) (f ∷ w) = BB₂ d e f ∷ BBL₂ u v w

  BBL₃ : ∀ {n} (u v w : Vec ℕ n) →
    ((graph (as-maps′ u v w) ⊙ Rᵛ u (Sh+ v w)) ⊙ Rᵛ v w) ≋ᵐ Rᵛ (Sh+ u v) w
  BBL₃ [] [] [] = []
  BBL₃ (d ∷ u) (e ∷ v) (f ∷ w) = BB₃ d e f ∷ BBL₃ u v w

-- (X ⊕ Y) ⊕ Z ≥ X ⊕ (Y ⊕ Z)
restricts-D-assoc : ∀ {n} (u v w : Vec ℕ n) (X : Tensor (toList u)) (Y : Tensor (toList v)) (Z : Tensor (toList w)) →
  Restricts (D (Sh+ u v) w (D u v X Y) Z) (D u (Sh+ v w) X (D v w Y Z))
restricts-D-assoc u v w X Y Z = restricts (graph (as-maps u v w)) λ j → begin
  act G (D (Sh+ u v) w (D u v X Y) Z) j
    ≈⟨ act-D G (D u v X Y) Z j ⟩
  act (G ⊙ Lᵛ (Sh+ u v) w) (D u v X Y) j + act (G ⊙ Rᵛ (Sh+ u v) w) Z j
    ≈⟨ +-cong (act-D (G ⊙ Lᵛ (Sh+ u v) w) X Y j) refl ⟩
  (act ((G ⊙ Lᵛ (Sh+ u v) w) ⊙ Lᵛ u v) X j + act ((G ⊙ Lᵛ (Sh+ u v) w) ⊙ Rᵛ u v) Y j) + act (G ⊙ Rᵛ (Sh+ u v) w) Z j
    ≈⟨ +-cong (+-cong (act-cong (AAL₁ u v w) (λ _ → refl) j) (act-cong (AAL₂ u v w) (λ _ → refl) j))
              (act-cong (AAL₃ u v w) (λ _ → refl) j) ⟩
  (act (Lᵛ u (Sh+ v w)) X j + act (Rᵛ u (Sh+ v w) ⊙ Lᵛ v w) Y j) + act (Rᵛ u (Sh+ v w) ⊙ Rᵛ v w) Z j
    ≈⟨ +-assoc _ _ _ ⟩
  act (Lᵛ u (Sh+ v w)) X j + (act (Rᵛ u (Sh+ v w) ⊙ Lᵛ v w) Y j + act (Rᵛ u (Sh+ v w) ⊙ Rᵛ v w) Z j)
    ≈⟨ +-cong refl (sym (act-D (Rᵛ u (Sh+ v w)) Y Z j)) ⟩
  D u (Sh+ v w) X (D v w Y Z) j ∎
  where G = graph (as-maps u v w)

-- X ⊕ (Y ⊕ Z) ≥ (X ⊕ Y) ⊕ Z
restricts-D-assoc′ : ∀ {n} (u v w : Vec ℕ n) (X : Tensor (toList u)) (Y : Tensor (toList v)) (Z : Tensor (toList w)) →
  Restricts (D u (Sh+ v w) X (D v w Y Z)) (D (Sh+ u v) w (D u v X Y) Z)
restricts-D-assoc′ u v w X Y Z = restricts (graph (as-maps′ u v w)) λ j → begin
  act G (D u (Sh+ v w) X (D v w Y Z)) j
    ≈⟨ act-D G X (D v w Y Z) j ⟩
  act (G ⊙ Lᵛ u (Sh+ v w)) X j + act (G ⊙ Rᵛ u (Sh+ v w)) (D v w Y Z) j
    ≈⟨ +-cong refl (act-D (G ⊙ Rᵛ u (Sh+ v w)) Y Z j) ⟩
  act (G ⊙ Lᵛ u (Sh+ v w)) X j + (act ((G ⊙ Rᵛ u (Sh+ v w)) ⊙ Lᵛ v w) Y j + act ((G ⊙ Rᵛ u (Sh+ v w)) ⊙ Rᵛ v w) Z j)
    ≈⟨ +-cong (act-cong (BBL₁ u v w) (λ _ → refl) j)
              (+-cong (act-cong (BBL₂ u v w) (λ _ → refl) j) (act-cong (BBL₃ u v w) (λ _ → refl) j)) ⟩
  act (Lᵛ (Sh+ u v) w ⊙ Lᵛ u v) X j + (act (Lᵛ (Sh+ u v) w ⊙ Rᵛ u v) Y j + act (Rᵛ (Sh+ u v) w) Z j)
    ≈⟨ sym (+-assoc _ _ _) ⟩
  (act (Lᵛ (Sh+ u v) w ⊙ Lᵛ u v) X j + act (Lᵛ (Sh+ u v) w ⊙ Rᵛ u v) Y j) + act (Rᵛ (Sh+ u v) w) Z j
    ≈⟨ +-cong (sym (act-D (Lᵛ (Sh+ u v) w) X Y j)) refl ⟩
  D (Sh+ u v) w (D u v X Y) Z j ∎
  where G = graph (as-maps′ u v w)

------------------------------------------------------------------------
-- Unit: the zero tensor on the shape (0, …, 0)

𝟎 : ∀ n → Tensor (toList (replicate n 0))
𝟎 n _ = 0#

-- X ≥ X ⊕ 𝟎
restricts-D-zero′ : ∀ {n} (v : Vec ℕ n) (X : Tensor (toList v)) → Restricts X (D v (replicate n 0) X (𝟎 n))
restricts-D-zero′ {n} v X = restricts (Lᵛ v (replicate n 0)) λ j →
  trans (sym (+-identityʳ _)) (+-cong refl (sym (act-zero (Rᵛ v (replicate n 0)) j)))

private
  ul-maps : ∀ {n} (v : Vec ℕ n) → Legs (toList v) (toList (Sh+ v (replicate n 0)))
  ul-maps [] = []
  ul-maps (d ∷ v) = (λ a → a ↑ˡ 0) ∷ ul-maps v

  ul-L : ∀ {n} (v : Vec ℕ n) → (graph (ul-maps v) ⊙ Lᵛ v (replicate n 0)) ≋ᵐ idMaps (toList v)
  ul-L [] = []
  ul-L (d ∷ v) = (λ j i → trans (sel· (λ a → a ↑ˡ 0) (Lm d 0) j i) (Lm-inl {d} {0} j i)) ∷ ul-L v

-- X ⊕ 𝟎 ≥ X
restricts-D-zero : ∀ {n} (v : Vec ℕ n) (X : Tensor (toList v)) → Restricts (D v (replicate n 0) X (𝟎 n)) X
restricts-D-zero {n} v X = restricts (graph (ul-maps v)) λ j → begin
  act (graph (ul-maps v)) (D v (replicate n 0) X (𝟎 n)) j
    ≈⟨ act-D (graph (ul-maps v)) X (𝟎 n) j ⟩
  act (graph (ul-maps v) ⊙ Lᵛ v (replicate n 0)) X j + act (graph (ul-maps v) ⊙ Rᵛ v (replicate n 0)) (𝟎 n) j
    ≈⟨ +-cong (act-cong (ul-L v) (λ _ → refl) j) (act-zero (graph (ul-maps v) ⊙ Rᵛ v (replicate n 0)) j) ⟩
  act (idMaps (toList v)) X j + 0#
    ≈⟨ trans (+-identityʳ _) (act-id _ X j) ⟩
  X j ∎

------------------------------------------------------------------------
-- Projection X ⊕ Y ≥ X.  It needs a leg: with no legs the direct sum is X + Y.

Pm : ∀ d e → Matrix d (d +ₙ e)
Pm d e j i = [ (λ k → I j k) , (λ _ → 0#) ] (splitAt d i)

private
  Pm-inl : ∀ d e j k → Pm d e j (k ↑ˡ e) ≈ I j k
  Pm-inl d e j k rewrite splitAt-↑ˡ d k e = refl

  Pm-inr : ∀ d e j k → Pm d e j (d ↑ʳ k) ≈ 0#
  Pm-inr d e j k rewrite splitAt-↑ʳ d e k = refl

  Pm·Lm : ∀ d e → (Pm d e · Lm d e) ≋ I
  Pm·Lm d e j k = trans (·Lm (Pm d e) j k) (Pm-inl d e j k)

  Pm·Rm : ∀ d e → (Pm d e · Rm d e) ≋ (λ _ _ → 0#)
  Pm·Rm d e j k = trans (·Rm (Pm d e) j k) (Pm-inr d e j k)

Pmaps : ∀ {n} (v w : Vec ℕ n) → Maps (toList v) (toList (Sh+ v w))
Pmaps [] [] = []
Pmaps (d ∷ v) (e ∷ w) = Pm d e ∷ Pmaps v w

private
  Pmaps-L : ∀ {n} (v w : Vec ℕ n) → (Pmaps v w ⊙ Lᵛ v w) ≋ᵐ idMaps (toList v)
  Pmaps-L [] [] = []
  Pmaps-L (d ∷ v) (e ∷ w) = Pm·Lm d e ∷ Pmaps-L v w

  Pmaps-R : ∀ {m} (v w : Vec ℕ (suc m)) (Y : Tensor (toList w)) → ∀ j → act (Pmaps v w ⊙ Rᵛ v w) Y j ≈ 0#
  Pmaps-R (d ∷ v) (e ∷ w) Y (j , js) = null {e} _ (λ k → trans (*-cong (Pm·Rm d e j k) refl) (zeroˡ _))

-- X ⊕ Y ≥ X, for at least one leg.
restricts-D-proj : ∀ {m} (v w : Vec ℕ (suc m)) (X : Tensor (toList v)) (Y : Tensor (toList w)) → Restricts (D v w X Y) X
restricts-D-proj v w X Y = restricts (Pmaps v w) λ j → begin
  act (Pmaps v w) (D v w X Y) j
    ≈⟨ act-D (Pmaps v w) X Y j ⟩
  act (Pmaps v w ⊙ Lᵛ v w) X j + act (Pmaps v w ⊙ Rᵛ v w) Y j
    ≈⟨ +-cong (act-cong (Pmaps-L v w) (λ _ → refl) j) (Pmaps-R v w Y j) ⟩
  act (idMaps (toList v)) X j + 0#
    ≈⟨ trans (+-identityʳ _) (act-id _ X j) ⟩
  X j ∎

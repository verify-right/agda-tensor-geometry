{-# OPTIONS --safe --without-K #-}
-- Moving the last leg of a tensor to the front, for any number of legs.
--
-- `Snoc fs ds b` says that the leg list fs is ds followed by one leg of dimension b.  Stating the rotation over this
-- witness, instead of over `ds ++ [ b ]`, lets it apply to shapes that are only propositionally of that form
-- (for example the shapes of the EPR tensors of `Tensor.EPRMask`) without transport.
--   * `rotT s S`  the tensor on b ∷ ds with entry S(x, k) at (k, x);
--   * `act-snoc`  the legwise action commutes with the rotation: acting by the matrices (L ∷ As) on `rotT S` gives
--                 `rotT` of the action by `snocM As L` on S;
--   * `restricts-rot`, `restricts-unrot`  restriction is invariant under rotating both tensors.
-- This is the n-leg version of `rot` in `Tensor.LegPermutation` (three legs).  The proof of `act-snoc` exchanges two
-- sums (`∑-comm`) at each leg.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.LegRotation {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; subst) renaming (refl to rfl)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)

data Snoc : Shape → Shape → ℕ → Set where
  here  : ∀ {b} → Snoc (b ∷ []) [] b
  there : ∀ {d fs ds b} → Snoc fs ds b → Snoc (d ∷ fs) (d ∷ ds) b

snocOf : ∀ ds b → Snoc (ds ++ (b ∷ [])) ds b
snocOf []       b = here
snocOf (d ∷ ds) b = there (snocOf ds b)

------------------------------------------------------------------------
-- Indices

snocIx : ∀ {fs ds b} → Snoc fs ds b → Index ds → Fin b → Index fs
snocIx here      tt      k = k , tt
snocIx (there s) (i , x) k = i , snocIx s x k

initIx : ∀ {fs ds b} → Snoc fs ds b → Index fs → Index ds
initIx here      _       = tt
initIx (there s) (i , y) = i , initIx s y

lastIx : ∀ {fs ds b} → Snoc fs ds b → Index fs → Fin b
lastIx here      (k , _) = k
lastIx (there s) (_ , y) = lastIx s y

initIx-snocIx : ∀ {fs ds b} (s : Snoc fs ds b) x k → initIx s (snocIx s x k) ≡ x
initIx-snocIx here      tt      k = rfl
initIx-snocIx (there s) (i , x) k = cong (i ,_) (initIx-snocIx s x k)

lastIx-snocIx : ∀ {fs ds b} (s : Snoc fs ds b) x k → lastIx s (snocIx s x k) ≡ k
lastIx-snocIx here      tt      k = rfl
lastIx-snocIx (there s) (i , x) k = lastIx-snocIx s x k

snocIx-split : ∀ {fs ds b} (s : Snoc fs ds b) y → snocIx s (initIx s y) (lastIx s y) ≡ y
snocIx-split here      (k , tt) = rfl
snocIx-split (there s) (i , y)  = cong (i ,_) (snocIx-split s y)

------------------------------------------------------------------------
-- Tensors

rotT : ∀ {fs ds b} → Snoc fs ds b → Tensor fs → Tensor (b ∷ ds)
rotT s S (k , x) = S (snocIx s x k)

unrotT : ∀ {fs ds b} → Snoc fs ds b → Tensor (b ∷ ds) → Tensor fs
unrotT s T y = T (lastIx s y , initIx s y)

rot-unrot : ∀ {fs ds b} (s : Snoc fs ds b) (T : Tensor (b ∷ ds)) → rotT s (unrotT s T) ≈ᵗ T
rot-unrot s T (k , x) = reflexive (cong₂ (λ k′ x′ → T (k′ , x′)) (lastIx-snocIx s x k) (initIx-snocIx s x k))

unrot-rot : ∀ {fs ds b} (s : Snoc fs ds b) (S : Tensor fs) → unrotT s (rotT s S) ≈ᵗ S
unrot-rot s S y = reflexive (cong S (snocIx-split s y))

------------------------------------------------------------------------
-- Matrices

initM : ∀ {es es′ e fs fs′ b} → Snoc es es′ e → Snoc fs fs′ b → Maps es fs → Maps es′ fs′
initM here      here      (_ ∷ [])  = []
initM (there s) (there t) (A ∷ As)  = A ∷ initM s t As
initM here      (there here)      (_ ∷ ())
initM here      (there (there t)) (_ ∷ ())
initM (there here)      here (_ ∷ ())
initM (there (there s)) here (_ ∷ ())

lastM : ∀ {es es′ e fs fs′ b} → Snoc es es′ e → Snoc fs fs′ b → Maps es fs → Matrix e b
lastM here      here      (A ∷ [])  = A
lastM (there s) (there t) (_ ∷ As)  = lastM s t As
lastM here      (there here)      (_ ∷ ())
lastM here      (there (there t)) (_ ∷ ())
lastM (there here)      here (_ ∷ ())
lastM (there (there s)) here (_ ∷ ())

snocM : ∀ {es es′ e fs fs′ b} → Snoc es es′ e → Snoc fs fs′ b → Maps es′ fs′ → Matrix e b → Maps es fs
snocM here      here      []        L = L ∷ []
snocM (there s) (there t) (A ∷ As)  L = A ∷ snocM s t As L
snocM here      (there here)      () L
snocM here      (there (there t)) () L
snocM (there here)      here () L
snocM (there (there s)) here () L

snocM-split : ∀ {es es′ e fs fs′ b} (s : Snoc es es′ e) (t : Snoc fs fs′ b) (As : Maps es fs) →
  snocM s t (initM s t As) (lastM s t As) ≡ As
snocM-split here      here      (_ ∷ [])  = rfl
snocM-split (there s) (there t) (A ∷ As)  = cong (λ M → A ∷ M) (snocM-split s t As)
snocM-split here      (there here)      (_ ∷ ())
snocM-split here      (there (there t)) (_ ∷ ())
snocM-split (there here)      here (_ ∷ ())
snocM-split (there (there s)) here (_ ∷ ())

------------------------------------------------------------------------
-- Naturality

private
  swap-fac : ∀ x y z → x * (y * z) ≈ y * (x * z)
  swap-fac x y z = trans (sym (*-assoc x y z)) (trans (*-congʳ (*-comm x y)) (*-assoc y x z))

act-snoc : ∀ {es es′ e fs fs′ b} (s : Snoc es es′ e) (t : Snoc fs fs′ b) (As : Maps es′ fs′) (L : Matrix e b)
  (S : Tensor fs) → act (L ∷ As) (rotT t S) ≈ᵗ rotT s (act (snocM s t As L) S)
act-snoc here      here      []        L S (k , tt) = refl
act-snoc {e = e} {b = b} (there {d = e′} s) (there {d = f′} t) (A ∷ As) L S (k , j , y) = begin
  sum {b} (λ c → L k c * sum {f′} (λ i → A j i * act As (λ z → S (i , snocIx t z c)) y))
    ≈⟨ sum-cong-≋ {b} (λ c → *-distribˡ-sum {f′} (L k c) _) ⟩
  sum {b} (λ c → sum {f′} (λ i → L k c * (A j i * act As (λ z → S (i , snocIx t z c)) y)))
    ≈⟨ ∑-comm {b} {f′} (λ c i → L k c * (A j i * act As (λ z → S (i , snocIx t z c)) y)) ⟩
  sum {f′} (λ i → sum {b} (λ c → L k c * (A j i * act As (λ z → S (i , snocIx t z c)) y)))
    ≈⟨ sum-cong-≋ {f′} (λ i → sum-cong-≋ {b} (λ c → swap-fac (L k c) (A j i) _)) ⟩
  sum {f′} (λ i → sum {b} (λ c → A j i * (L k c * act As (λ z → S (i , snocIx t z c)) y)))
    ≈⟨ sum-cong-≋ {f′} (λ i → sym (*-distribˡ-sum {b} (A j i) _)) ⟩
  sum {f′} (λ i → A j i * sum {b} (λ c → L k c * act As (λ z → S (i , snocIx t z c)) y))
    ≈⟨ sum-cong-≋ {f′} (λ i → *-congˡ (act-snoc s t As L (tail-at S i) (k , y))) ⟩
  sum {f′} (λ i → A j i * act (snocM s t As L) (tail-at S i) (snocIx s y k)) ∎
act-snoc here      (there here)      () L S
act-snoc here      (there (there t)) () L S
act-snoc (there here)      here () L S
act-snoc (there (there s)) here () L S

------------------------------------------------------------------------
-- Restriction

private
  restricts-rot′ : ∀ {es es′ e fs fs′ b} (s : Snoc es es′ e) (t : Snoc fs fs′ b) {S : Tensor fs} {T : Tensor es}
    (As : Maps es′ fs′) (L : Matrix e b) → act (snocM s t As L) S ≈ᵗ T → Restricts (rotT t S) (rotT s T)
  restricts-rot′ s t {S} As L w = restricts (L ∷ As) λ where
    (k , x) → trans (act-snoc s t As L S (k , x)) (w (snocIx s x k))

restricts-rot : ∀ {es es′ e fs fs′ b} (s : Snoc es es′ e) (t : Snoc fs fs′ b) {S : Tensor fs} {T : Tensor es} →
  Restricts S T → Restricts (rotT t S) (rotT s T)
restricts-rot s t {S} {T} (restricts As w) =
  restricts-rot′ s t (initM s t As) (lastM s t As)
    (subst (λ A → act A S ≈ᵗ T) (≡.sym (snocM-split s t As)) w)

restricts-unrot : ∀ {es es′ e fs fs′ b} (s : Snoc es es′ e) (t : Snoc fs fs′ b) {S : Tensor fs} {T : Tensor es} →
  Restricts (rotT t S) (rotT s T) → Restricts S T
restricts-unrot s t {S} {T} (restricts (L ∷ As) w) = restricts (snocM s t As L) λ y →
  subst (λ z → act (snocM s t As L) S z ≈ T z) (snocIx-split s y)
    (trans (sym (act-snoc s t As L S (lastIx s y , initIx s y))) (w (lastIx s y , initIx s y)))

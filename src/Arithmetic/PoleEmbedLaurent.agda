{-# OPTIONS --safe --without-K #-}
-- Laurent embeddings of finite series and their multiplicativity.
--
-- For a finite series P with bound b (`Arithmetic.PoleEmbed.FinSeries`) put
--
--   fwdL k P = Σ_{n<b} P n · T^n,
--   revL k P = (−1)^k T^(−k) Σ_{n<b} P n · T^(−n).
--
-- Their coefficients are the Laurent coefficient functions `fwdEmbed` and `revEmbed k`
-- of `Arithmetic.PoleApprox` (`coef-fwdL`, `coef-revL`), and the embeddings are
-- multiplicative, the pole order adding:
--
--   `fwdL-mul`:  fwdL (k + l) (P · Q) ≈ fwdL k P ⊛ fwdL l Q
--   `revL-mul`:  revL (k + l) (P · Q) ≈ revL k P ⊛ revL l Q
--
-- Proof. `spk P p b` lists the terms P n · T^(p+n), n < b. The key lemma `cvl-spk`
-- says that convolving it against the coefficients of a series Q gives the Cauchy
-- product, cvl (spk P p b) (natAt Q) w = natAt (conv P Q) (w − p), by induction on b
-- following the recursion of `conv`. The reverse embedding is the forward one composed
-- with the reflection T^a ↦ ± T^(−a−k) (`refl`), which is multiplicative up to the
-- sum of the shifts (`refl-⊛`).
--
-- Source: Lean `poleEmbed_mul` (private, WickApproximation.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickApproximation.lean
-- Differences from the Lean: the Lean `Polynomial ℤ` is a `FinSeries` with an explicit bound;
-- `fwdL` ignores its pole order k, which is carried for uniformity with `revL`; the
-- reflection `invert` is the term map `refl`.
module Arithmetic.PoleEmbedLaurent where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; -_; _*_; _^_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Laurent
import Data.Nat.Properties as ℕP
import Relation.Nullary.Decidable.Core
open import Data.Empty using (⊥-elim)
open import Arithmetic.KernelConvolution
open import Arithmetic.PoleApprox using (natAt; fwdEmbed; revEmbed)
open import Arithmetic.PoleEmbed
open import Arithmetic.PoleApprox using (Sig)
open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:*_; _:=_)

------------------------------------------------------------------------
-- Terms of a series

spk : Series → ℤ → ℕ → Laurent
spk P p zero    = []
spk P p (suc b) = (p , P 0) ∷ spk (λ n → P (suc n)) (p + 1ℤ) b

natAt-vanish : ∀ P → Vanishes P 0 → ∀ t → natAt P t ≡ 0ℤ
natAt-vanish P v (+ n)    = v n ℕ.z≤n
natAt-vanish P v -[1+ n ] = refl

-- Reading δ at the offset t = w − p.
δ-offset : ∀ p c w → δ p c w ≡ δ 0ℤ c (w - p)
δ-offset p c w = trans (cong (λ q → δ q c w) (sym (ℤP.+-identityʳ p))) (δ-shift p 0ℤ c w)

private
  -- one step of the series: P = P 0 + X · P'.
  step-at : ∀ (P : Series) t → δ 0ℤ (P 0) t + natAt (λ n → P (suc n)) (t - 1ℤ) ≡ natAt P t
  step-at P (+ zero)       = ℤP.+-identityʳ (P 0)
  step-at P (+ suc n)      = ℤP.+-identityˡ _
  step-at P -[1+ n ]       = refl

  conv-step-at : ∀ (P Q : Series) t →
    P 0 * natAt Q t + natAt (conv (λ n → P (suc n)) Q) (t - 1ℤ) ≡ natAt (conv P Q) t
  conv-step-at P Q (+ zero)  = ℤP.+-identityʳ (P 0 * Q 0)
  conv-step-at P Q (+ suc n) = refl
  conv-step-at P Q -[1+ n ]  = trans (cong (_+ _) (ℤP.*-zeroʳ (P 0))) refl

  sub-shift : ∀ w p → w - (p + 1ℤ) ≡ (w - p) - 1ℤ
  sub-shift w p = solve 2 (λ w p → w :- (p :+ con 1ℤ) := (w :- p) :- con 1ℤ) refl w p

coef-spk : ∀ b P p w → Vanishes P b → coef (spk P p b) w ≡ natAt P (w - p)
coef-spk zero    P p w v = sym (natAt-vanish P v (w - p))
coef-spk (suc b) P p w v =
  trans (cong₂ _+_ (δ-offset p (P 0) w)
                   (trans (coef-spk b (λ n → P (suc n)) (p + 1ℤ) w (λ n le → v (suc n) (ℕ.s≤s le)))
                          (cong (natAt (λ n → P (suc n))) (sub-shift w p))))
        (step-at P (w - p))

cvl-spk : ∀ b P Q p w → Vanishes P b → cvl (spk P p b) (natAt Q) w ≡ natAt (conv P Q) (w - p)
cvl-spk zero    P Q p w v =
  sym (natAt-vanish (conv P Q) (λ n _ → conv-vanish-zero P Q v n) (w - p))
cvl-spk (suc b) P Q p w v =
  trans (cong₂ _+_ (refl {x = P 0 * natAt Q (w - p)})
                   (trans (cvl-spk b (λ n → P (suc n)) Q (p + 1ℤ) w (λ n le → v (suc n) (ℕ.s≤s le)))
                          (cong (natAt (conv (λ n → P (suc n)) Q)) (sub-shift w p))))
        (conv-step-at P Q (w - p))

------------------------------------------------------------------------
-- Forward embedding

fwdL : ℕ → FinSeries → Laurent
fwdL k (fin P b v) = spk P 0ℤ b

coef-fwdL : ∀ k F w → coef (fwdL k F) w ≡ fwdEmbed (FinSeries.series F) w
coef-fwdL k (fin P b v) w = trans (coef-spk b P 0ℤ w v) (cong (natAt P) (ℤP.+-identityʳ w))

coef-spk₀ : ∀ b P w → Vanishes P b → coef (spk P 0ℤ b) w ≡ natAt P w
coef-spk₀ b P w v = trans (coef-spk b P 0ℤ w v) (cong (natAt P) (ℤP.+-identityʳ w))

fwdL-mul : ∀ k l F G → fwdL (k ℕ.+ l) (Sig.mul FinSig F G) ≈ fwdL k F ⊛ fwdL l G
fwdL-mul k l (fin P a p) (fin Q b q) w =
  trans (coef-spk₀ (a ℕ.+ b) (conv P Q) w (conv-vanish a b P Q p q))
    (trans (cong (natAt (conv P Q)) (sym (ℤP.+-identityʳ w)))
      (trans (sym (cvl-spk a P Q 0ℤ w p))
        (trans (cvl-cong (spk P 0ℤ a) (λ u → sym (coef-spk₀ b Q u q)) w)
               (sym (coef-⊛ (spk P 0ℤ a) (spk Q 0ℤ b) w)))))

------------------------------------------------------------------------
-- Reflection T^a ↦ s·T^(−a−k)

reflL : ℕ → ℤ → Laurent → Laurent
reflL k s = map (λ { (a , c) → (- a - + k , s * c) })

private
  refl-eq : ∀ a k w → (- a - + k ≡ w) → a ≡ - w - + k
  refl-eq a k w p = trans (solve 2 (λ a k → a := :- ((:- a) :- k) :- k) refl a (+ k))
                      (cong (λ z → - z - + k) p)

  refl-eq′ : ∀ a k w → (a ≡ - w - + k) → - a - + k ≡ w
  refl-eq′ a k w p = trans (cong (λ z → - z - + k) p) (solve 2 (λ w k → (:- ((:- w) :- k)) :- k := w) refl w (+ k))

δ-refl : ∀ a k s c w → δ (- a - + k) (s * c) w ≡ s * δ a c (- w - + k)
δ-refl a k s c w with - a - + k ℤP.≟ w | a ℤP.≟ - w - + k
... | Relation.Nullary.Decidable.Core.yes _ | Relation.Nullary.Decidable.Core.yes _ = refl
... | Relation.Nullary.Decidable.Core.yes p | Relation.Nullary.Decidable.Core.no q = ⊥-elim (q (refl-eq a k w p))
... | Relation.Nullary.Decidable.Core.no p | Relation.Nullary.Decidable.Core.yes q = ⊥-elim (p (refl-eq′ a k w q))
... | Relation.Nullary.Decidable.Core.no _ | Relation.Nullary.Decidable.Core.no _ = sym (ℤP.*-zeroʳ s)

coef-reflL : ∀ k s xs w → coef (reflL k s xs) w ≡ s * coef xs (- w - + k)
coef-reflL k s []             w = sym (ℤP.*-zeroʳ s)
coef-reflL k s ((a , c) ∷ xs) w =
  trans (cong₂ _+_ (δ-refl a k s c w) (coef-reflL k s xs w)) (sym (ℤP.*-distribˡ-+ s (δ a c (- w - + k)) (coef xs (- w - + k))))

cvl-reflL : ∀ k s xs (g : ℤ → ℤ) w → cvl (reflL k s xs) g w ≡ s * cvl xs (λ u → g (- u)) (- w - + k)
cvl-reflL k s []             g w = sym (ℤP.*-zeroʳ s)
cvl-reflL k s ((a , c) ∷ xs) g w =
  trans (cong₂ _+_ (trans (cong (s * c *_) (cong g (solve 3 (λ w a k → w :- ((:- a) :- k) := :- (((:- w) :- k) :- a)) refl w a (+ k))))
                          (solve 3 (λ s c x → s :* c :* x := s :* (c :* x)) refl s c (g (- ((- w - + k) - a)))))
                   (cvl-reflL k s xs g w))
        (sym (ℤP.*-distribˡ-+ s (c * g (- ((- w - + k) - a))) (cvl xs (λ u → g (- u)) (- w - + k))))

cvl-shift : ∀ xs (g : ℤ → ℤ) l w → cvl xs (λ u → g (u - l)) w ≡ cvl xs g (w - l)
cvl-shift []             g l w = refl
cvl-shift ((a , c) ∷ xs) g l w =
  cong₂ _+_ (cong (c *_) (cong g (solve 3 (λ w a l → (w :- a) :- l := (w :- l) :- a) refl w a l))) (cvl-shift xs g l w)

reflL-⊛ : ∀ k l s t xs ys → reflL k s xs ⊛ reflL l t ys ≈ reflL (k ℕ.+ l) (s * t) (xs ⊛ ys)
reflL-⊛ k l s t xs ys w =
  trans (coef-⊛ (reflL k s xs) (reflL l t ys) w)
   (trans (cvl-reflL k s xs (coef (reflL l t ys)) w)
    (trans (cong (s *_)
      (trans (cvl-cong xs {λ u → coef (reflL l t ys) (- u)} {λ u → t * coef ys (u - + l)}
                 (λ u → trans (coef-reflL l t ys (- u)) (cong (t *_) (cong (coef ys) (solve 2 (λ u l → (:- (:- u)) :- l := u :- l) refl u (+ l))))) (- w - + k))
        (trans (cvl-scale xs t (λ u → coef ys (u - + l)) (- w - + k))
               (cong (t *_) (cvl-shift xs (coef ys) (+ l) (- w - + k))))))
    (trans (solve 3 (λ s t x → s :* (t :* x) := s :* t :* x) refl s t (cvl xs (coef ys) ((- w - + k) - + l)))
      (trans (cong (λ z → s * t * cvl xs (coef ys) z) (solve 3 (λ w k l → ((:- w) :- k) :- l := (:- w) :- (k :+ l)) refl w (+ k) (+ l)))
        (trans (cong (s * t *_) (sym (coef-⊛ xs ys (- w - + (k ℕ.+ l)))))
          (sym (coef-reflL (k ℕ.+ l) (s * t) (xs ⊛ ys) w)))))))

------------------------------------------------------------------------
-- Reverse embedding

revL : ℕ → FinSeries → Laurent
revL k F = reflL k (-1ℤ ^ k) (fwdL k F)

coef-revL : ∀ k F w → coef (revL k F) w ≡ revEmbed k (FinSeries.series F) w
coef-revL k F w = trans (coef-reflL k (-1ℤ ^ k) (fwdL k F) w) (cong (-1ℤ ^ k *_) (coef-fwdL k F (- w - + k)))

pow-add : ∀ k l → -1ℤ ^ (k ℕ.+ l) ≡ -1ℤ ^ k * -1ℤ ^ l
pow-add zero    l = sym (ℤP.*-identityˡ (-1ℤ ^ l))
pow-add (suc k) l = trans (cong (-1ℤ *_) (pow-add k l))
  (solve 3 (λ a b c → a :* (b :* c) := a :* b :* c) refl -1ℤ (-1ℤ ^ k) (-1ℤ ^ l))

revL-mul : ∀ k l F G → revL (k ℕ.+ l) (Sig.mul FinSig F G) ≈ revL k F ⊛ revL l G
revL-mul k l F G w =
  trans (coef-reflL (k ℕ.+ l) (-1ℤ ^ (k ℕ.+ l)) (fwdL (k ℕ.+ l) (Sig.mul FinSig F G)) w)
   (trans (cong₂ _*_ (pow-add k l) (fwdL-mul k l F G (- w - + (k ℕ.+ l))))
     (trans (sym (coef-reflL (k ℕ.+ l) (-1ℤ ^ k * -1ℤ ^ l) (fwdL k F ⊛ fwdL l G) w))
            (sym (reflL-⊛ k l (-1ℤ ^ k) (-1ℤ ^ l) (fwdL k F) (fwdL l G) w))))

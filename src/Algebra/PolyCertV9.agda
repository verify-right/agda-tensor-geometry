{-# OPTIONS --safe --without-K #-}
-- Explicit root certificate for V = 9.
--
-- For X, Y ≳ 1 and S = X + Y ≳ 5, with U = (X + 1)(Y + 1), moving the negative
-- summands of
--     6S(U − 9) = (10S + 2XY)(S − 5) + (4X² + X + 3)(Y − 1) + (4Y² + Y + 3)(X − 1) + 6
-- across the equality gives an identity of the shape required by `Algebra.PolyCertRoot`:
-- three premises (S ≳ 5, Y ≳ 1, X ≳ 1), multiplier polynomials on the large sides,
-- H = 6S, constant suc w = 6 so w = 5, and V = 9.  A bound z ≥ 1 on the weighted
-- right-hand side produces the catalyst (9z)·H + z.  Both sides of the displayed
-- equation expand to 6SXY + 6S² − 48S; the proof below is the rearranged form, so
-- the carrier is never asked to subtract.
--
-- Replacing 9 by 10 fails at (X, Y) = (1, 4): U = 10 there
-- (`examples/agda/Algebra/PolyCertLeafRegression`).  That case is not claimed.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, implementation round, §3.
module Algebra.PolyCertV9 where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Algebra.PolyCertRoot using (Premise; prem; sumLhs; sumRhs; root-catalyst; root-catalyst-works; root-catalyst-lower)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; _∷_; []; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong) renaming (refl to ≡-refl)


module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_)
         (zero-least : ∀ a → CommutativeSemiring.0# R ≲ a) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
  open import Relation.Binary.Reasoning.Setoid setoid

  ≡⇒≈ : ∀ {a b} → a ≡ b → a ≈ b
  ≡⇒≈ ≡-refl = refl

  -- nat 1 = 1# + 0#.
  nat1≈1 : nat 1 ≈ 1#
  nat1≈1 = +-identityʳ 1#

  nat1≲ : ∀ {a} → 1# ≲ a → nat 1 ≲ a
  nat1≲ h = ≲-trans (≲-reflexive nat1≈1) h

  *nat1 : ∀ a → a * nat 1 ≈ a
  *nat1 a = trans (*-congˡ nat1≈1) (*-identityʳ a)

  -- Eight monomials, in the order X²Y, XY², X², Y², XY, X, Y, 1.
  -- Adding into a slot slides the new term to the front of the sum.
  module Basis (X Y : Carrier) where
    xx  = X * X
    yy  = Y * Y
    xy  = X * Y
    xxy = xx * Y
    xyy = xy * Y
    C8  = ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

    ev : C8 → Carrier
    ev (a , b , c , d , e , f , g , h) =
      nat a * xxy + (nat b * xyy + (nat c * xx + (nat d * yy
        + (nat e * xy + (nat f * X + (nat g * Y + nat h))))))

    shift : ∀ P t Q → P + (t + Q) ≈ t + (P + Q)
    shift P t Q = begin
      P + (t + Q)    ≈⟨ sym (+-assoc P t Q) ⟩
      (P + t) + Q    ≈⟨ +-congʳ (+-comm P t) ⟩
      (t + P) + Q    ≈⟨ +-assoc t P Q ⟩
      t + (P + Q)    ∎

    coef+ : ∀ k n t → nat (k ℕ.+ n) * t ≈ nat k * t + nat n * t
    coef+ k n t = begin
      nat (k ℕ.+ n) * t     ≈⟨ *-congʳ (natCast-+ R k n) ⟩
      (nat k + nat n) * t   ≈⟨ distribʳ t (nat k) (nat n) ⟩
      nat k * t + nat n * t ∎

    -- The new coefficient sits in the first summand.
    slot0 : ∀ k a b c d e f g h →
      ev (k ℕ.+ a , b , c , d , e , f , g , h) ≈ nat k * xxy + ev (a , b , c , d , e , f , g , h)
    slot0 k a b c d e f g h = begin
      nat (k ℕ.+ a) * xxy + rest    ≈⟨ +-congʳ (coef+ k a xxy) ⟩
      (nat k * xxy + nat a * xxy) + rest ≈⟨ +-assoc (nat k * xxy) (nat a * xxy) rest ⟩
      nat k * xxy + (nat a * xxy + rest) ∎
      where rest = nat b * xyy + (nat c * xx + (nat d * yy + (nat e * xy + (nat f * X + (nat g * Y + nat h)))))

    slot1 : ∀ k a b c d e f g h →
      ev (a , k ℕ.+ b , c , d , e , f , g , h) ≈ nat k * xyy + ev (a , b , c , d , e , f , g , h)
    slot1 k a b c d e f g h =
      let P = nat a * xxy
          Q = nat c * xx + (nat d * yy + (nat e * xy + (nat f * X + (nat g * Y + nat h))))
      in begin
        P + (nat (k ℕ.+ b) * xyy + Q) ≈⟨ +-congˡ (+-congʳ (coef+ k b xyy)) ⟩
        P + ((nat k * xyy + nat b * xyy) + Q) ≈⟨ +-congˡ (+-assoc (nat k * xyy) (nat b * xyy) Q) ⟩
        P + (nat k * xyy + (nat b * xyy + Q)) ≈⟨ shift P (nat k * xyy) (nat b * xyy + Q) ⟩
        nat k * xyy + (P + (nat b * xyy + Q)) ∎

    slot2 : ∀ k a b c d e f g h →
      ev (a , b , k ℕ.+ c , d , e , f , g , h) ≈ nat k * xx + ev (a , b , c , d , e , f , g , h)
    slot2 k a b c d e f g h =
      let A = nat a * xxy ; B = nat b * xyy
          Q = nat d * yy + (nat e * xy + (nat f * X + (nat g * Y + nat h)))
          t = nat k * xx
      in begin
        A + (B + (nat (k ℕ.+ c) * xx + Q)) ≈⟨ +-congˡ (+-congˡ (+-congʳ (coef+ k c xx))) ⟩
        A + (B + ((t + nat c * xx) + Q)) ≈⟨ +-congˡ (+-congˡ (+-assoc t (nat c * xx) Q)) ⟩
        A + (B + (t + (nat c * xx + Q))) ≈⟨ +-congˡ (shift B t (nat c * xx + Q)) ⟩
        A + (t + (B + (nat c * xx + Q))) ≈⟨ shift A t _ ⟩
        t + (A + (B + (nat c * xx + Q))) ∎

    slot3 : ∀ k a b c d e f g h →
      ev (a , b , c , k ℕ.+ d , e , f , g , h) ≈ nat k * yy + ev (a , b , c , d , e , f , g , h)
    slot3 k a b c d e f g h =
      let A = nat a * xxy ; B = nat b * xyy ; C = nat c * xx
          Q = nat e * xy + (nat f * X + (nat g * Y + nat h))
          t = nat k * yy
      in begin
        A + (B + (C + (nat (k ℕ.+ d) * yy + Q))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congʳ (coef+ k d yy)))) ⟩
        A + (B + (C + ((t + nat d * yy) + Q))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-assoc t (nat d * yy) Q))) ⟩
        A + (B + (C + (t + (nat d * yy + Q)))) ≈⟨ +-congˡ (+-congˡ (shift C t _)) ⟩
        A + (B + (t + (C + (nat d * yy + Q)))) ≈⟨ +-congˡ (shift B t _) ⟩
        A + (t + (B + (C + (nat d * yy + Q)))) ≈⟨ shift A t _ ⟩
        t + (A + (B + (C + (nat d * yy + Q)))) ∎

    slot4 : ∀ k a b c d e f g h →
      ev (a , b , c , d , k ℕ.+ e , f , g , h) ≈ nat k * xy + ev (a , b , c , d , e , f , g , h)
    slot4 k a b c d e f g h =
      let A = nat a * xxy ; B = nat b * xyy ; C = nat c * xx ; D = nat d * yy
          Q = nat f * X + (nat g * Y + nat h)
          t = nat k * xy
      in begin
        A + (B + (C + (D + (nat (k ℕ.+ e) * xy + Q)))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congʳ (coef+ k e xy))))) ⟩
        A + (B + (C + (D + ((t + nat e * xy) + Q)))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-assoc t (nat e * xy) Q)))) ⟩
        A + (B + (C + (D + (t + (nat e * xy + Q))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (shift D t _))) ⟩
        A + (B + (C + (t + (D + (nat e * xy + Q))))) ≈⟨ +-congˡ (+-congˡ (shift C t _)) ⟩
        A + (B + (t + (C + (D + (nat e * xy + Q))))) ≈⟨ +-congˡ (shift B t _) ⟩
        A + (t + (B + (C + (D + (nat e * xy + Q))))) ≈⟨ shift A t _ ⟩
        t + (A + (B + (C + (D + (nat e * xy + Q))))) ∎

    slot5 : ∀ k a b c d e f g h →
      ev (a , b , c , d , e , k ℕ.+ f , g , h) ≈ nat k * X + ev (a , b , c , d , e , f , g , h)
    slot5 k a b c d e f g h =
      let A = nat a * xxy ; B = nat b * xyy ; C = nat c * xx ; D = nat d * yy ; E = nat e * xy
          Q = nat g * Y + nat h
          t = nat k * X
      in begin
        A + (B + (C + (D + (E + (nat (k ℕ.+ f) * X + Q))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congʳ (coef+ k f X)))))) ⟩
        A + (B + (C + (D + (E + ((t + nat f * X) + Q))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-assoc t (nat f * X) Q))))) ⟩
        A + (B + (C + (D + (E + (t + (nat f * X + Q)))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (shift E t _)))) ⟩
        A + (B + (C + (D + (t + (E + (nat f * X + Q)))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (shift D t _))) ⟩
        A + (B + (C + (t + (D + (E + (nat f * X + Q)))))) ≈⟨ +-congˡ (+-congˡ (shift C t _)) ⟩
        A + (B + (t + (C + (D + (E + (nat f * X + Q)))))) ≈⟨ +-congˡ (shift B t _) ⟩
        A + (t + (B + (C + (D + (E + (nat f * X + Q)))))) ≈⟨ shift A t _ ⟩
        t + (A + (B + (C + (D + (E + (nat f * X + Q)))))) ∎

    slot6 : ∀ k a b c d e f g h →
      ev (a , b , c , d , e , f , k ℕ.+ g , h) ≈ nat k * Y + ev (a , b , c , d , e , f , g , h)
    slot6 k a b c d e f g h =
      let A = nat a * xxy ; B = nat b * xyy ; C = nat c * xx ; D = nat d * yy ; E = nat e * xy ; F = nat f * X
          Q = nat h
          t = nat k * Y
      in begin
        A + (B + (C + (D + (E + (F + (nat (k ℕ.+ g) * Y + Q)))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congʳ (coef+ k g Y))))))) ⟩
        A + (B + (C + (D + (E + (F + ((t + nat g * Y) + Q)))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-assoc t (nat g * Y) Q)))))) ⟩
        A + (B + (C + (D + (E + (F + (t + (nat g * Y + Q))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (shift F t _))))) ⟩
        A + (B + (C + (D + (E + (t + (F + (nat g * Y + Q))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (shift E t _)))) ⟩
        A + (B + (C + (D + (t + (E + (F + (nat g * Y + Q))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (shift D t _))) ⟩
        A + (B + (C + (t + (D + (E + (F + (nat g * Y + Q))))))) ≈⟨ +-congˡ (+-congˡ (shift C t _)) ⟩
        A + (B + (t + (C + (D + (E + (F + (nat g * Y + Q))))))) ≈⟨ +-congˡ (shift B t _) ⟩
        A + (t + (B + (C + (D + (E + (F + (nat g * Y + Q))))))) ≈⟨ shift A t _ ⟩
        t + (A + (B + (C + (D + (E + (F + (nat g * Y + Q))))))) ∎

    slot7 : ∀ k a b c d e f g h →
      ev (a , b , c , d , e , f , g , k ℕ.+ h) ≈ nat k + ev (a , b , c , d , e , f , g , h)
    slot7 k a b c d e f g h =
      let A = nat a * xxy ; B = nat b * xyy ; C = nat c * xx ; D = nat d * yy ; E = nat e * xy ; F = nat f * X ; G = nat g * Y
          t = nat k
      in begin
        A + (B + (C + (D + (E + (F + (G + nat (k ℕ.+ h))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (natCast-+ R k h))))))) ⟩
        A + (B + (C + (D + (E + (F + (G + (t + nat h))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (shift G t (nat h))))))) ⟩
        A + (B + (C + (D + (E + (F + (t + (G + nat h))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (+-congˡ (shift F t _))))) ⟩
        A + (B + (C + (D + (E + (t + (F + (G + nat h))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (+-congˡ (shift E t _)))) ⟩
        A + (B + (C + (D + (t + (E + (F + (G + nat h))))))) ≈⟨ +-congˡ (+-congˡ (+-congˡ (shift D t _))) ⟩
        A + (B + (C + (t + (D + (E + (F + (G + nat h))))))) ≈⟨ +-congˡ (+-congˡ (shift C t _)) ⟩
        A + (B + (t + (C + (D + (E + (F + (G + nat h))))))) ≈⟨ +-congˡ (shift B t _) ⟩
        A + (t + (B + (C + (D + (E + (F + (G + nat h))))))) ≈⟨ shift A t _ ⟩
        t + (A + (B + (C + (D + (E + (F + (G + nat h))))))) ∎

    z8 : C8
    z8 = 0 , 0 , 0 , 0 , 0 , 0 , 0 , 0

    ev-0 : ev z8 ≈ 0#
    ev-0 = begin
      0# * xxy + (0# * xyy + (0# * xx + (0# * yy + (0# * xy + (0# * X + (0# * Y + 0#))))))
        ≈⟨ +-cong (zeroˡ xxy) (+-cong (zeroˡ xyy) (+-cong (zeroˡ xx) (+-cong (zeroˡ yy)
             (+-cong (zeroˡ xy) (+-cong (zeroˡ X) (+-cong (zeroˡ Y) refl)))))) ⟩
      0# + (0# + (0# + (0# + (0# + (0# + (0# + 0#))))))
        ≈⟨ +-identityˡ _ ⟩
      0# + (0# + (0# + (0# + (0# + (0# + 0#)))))   ≈⟨ +-identityˡ _ ⟩
      0# + (0# + (0# + (0# + (0# + 0#))))         ≈⟨ +-identityˡ _ ⟩
      0# + (0# + (0# + (0# + 0#)))               ≈⟨ +-identityˡ _ ⟩
      0# + (0# + (0# + 0#))                       ≈⟨ +-identityˡ _ ⟩
      0# + (0# + 0#)                             ≈⟨ +-identityˡ _ ⟩
      0# + 0#                                    ≈⟨ +-identityˡ 0# ⟩
      0# ∎

    add0 add1 add2 add3 add4 add5 add6 add7 : ℕ → C8 → C8
    add0 k (a , b , c , d , e , f , g , h) = k ℕ.+ a , b , c , d , e , f , g , h
    add1 k (a , b , c , d , e , f , g , h) = a , k ℕ.+ b , c , d , e , f , g , h
    add2 k (a , b , c , d , e , f , g , h) = a , b , k ℕ.+ c , d , e , f , g , h
    add3 k (a , b , c , d , e , f , g , h) = a , b , c , k ℕ.+ d , e , f , g , h
    add4 k (a , b , c , d , e , f , g , h) = a , b , c , d , k ℕ.+ e , f , g , h
    add5 k (a , b , c , d , e , f , g , h) = a , b , c , d , e , k ℕ.+ f , g , h
    add6 k (a , b , c , d , e , f , g , h) = a , b , c , d , e , f , k ℕ.+ g , h
    add7 k (a , b , c , d , e , f , g , h) = a , b , c , d , e , f , g , k ℕ.+ h

    data Tok : Set where
      k0 k1 k2 k3 k4 k5 k6 k7 : ℕ → Tok

    sumT : List Tok → Carrier
    sumT [] = 0#
    sumT (k0 n ∷ ts) = nat n * xxy + sumT ts
    sumT (k1 n ∷ ts) = nat n * xyy + sumT ts
    sumT (k2 n ∷ ts) = nat n * xx + sumT ts
    sumT (k3 n ∷ ts) = nat n * yy + sumT ts
    sumT (k4 n ∷ ts) = nat n * xy + sumT ts
    sumT (k5 n ∷ ts) = nat n * X + sumT ts
    sumT (k6 n ∷ ts) = nat n * Y + sumT ts
    sumT (k7 n ∷ ts) = nat n + sumT ts

    norm : List Tok → C8
    norm [] = z8
    norm (k0 n ∷ ts) = add0 n (norm ts)
    norm (k1 n ∷ ts) = add1 n (norm ts)
    norm (k2 n ∷ ts) = add2 n (norm ts)
    norm (k3 n ∷ ts) = add3 n (norm ts)
    norm (k4 n ∷ ts) = add4 n (norm ts)
    norm (k5 n ∷ ts) = add5 n (norm ts)
    norm (k6 n ∷ ts) = add6 n (norm ts)
    norm (k7 n ∷ ts) = add7 n (norm ts)

    slot0′ : ∀ n t → ev (add0 n t) ≈ nat n * xxy + ev t
    slot0′ n (a , b , c , d , e , f , g , h) = slot0 n a b c d e f g h
    slot1′ : ∀ n t → ev (add1 n t) ≈ nat n * xyy + ev t
    slot1′ n (a , b , c , d , e , f , g , h) = slot1 n a b c d e f g h
    slot2′ : ∀ n t → ev (add2 n t) ≈ nat n * xx + ev t
    slot2′ n (a , b , c , d , e , f , g , h) = slot2 n a b c d e f g h
    slot3′ : ∀ n t → ev (add3 n t) ≈ nat n * yy + ev t
    slot3′ n (a , b , c , d , e , f , g , h) = slot3 n a b c d e f g h
    slot4′ : ∀ n t → ev (add4 n t) ≈ nat n * xy + ev t
    slot4′ n (a , b , c , d , e , f , g , h) = slot4 n a b c d e f g h
    slot5′ : ∀ n t → ev (add5 n t) ≈ nat n * X + ev t
    slot5′ n (a , b , c , d , e , f , g , h) = slot5 n a b c d e f g h
    slot6′ : ∀ n t → ev (add6 n t) ≈ nat n * Y + ev t
    slot6′ n (a , b , c , d , e , f , g , h) = slot6 n a b c d e f g h
    slot7′ : ∀ n t → ev (add7 n t) ≈ nat n + ev t
    slot7′ n (a , b , c , d , e , f , g , h) = slot7 n a b c d e f g h

    sumT≈ : ∀ ts → sumT ts ≈ ev (norm ts)
    sumT≈ [] = sym ev-0
    sumT≈ (k0 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot0′ n (norm ts)))
    sumT≈ (k1 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot1′ n (norm ts)))
    sumT≈ (k2 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot2′ n (norm ts)))
    sumT≈ (k3 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot3′ n (norm ts)))
    sumT≈ (k4 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot4′ n (norm ts)))
    sumT≈ (k5 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot5′ n (norm ts)))
    sumT≈ (k6 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot6′ n (norm ts)))
    sumT≈ (k7 n ∷ ts) = trans (+-congˡ (sumT≈ ts)) (sym (slot7′ n (norm ts)))

  -- The rearranged identity.  Both sides reduce to
  -- 6·X²Y + 6·XY² + 10·X² + 10·Y² + 22·XY + 57·X + 57·Y + 6.
  v9-moved : ∀ X Y →
    let Sv = X + Y
        U  = (X + 1#) * (Y + 1#)
        m1 = nat 10 * Sv + nat 2 * (X * Y)
        m2 = nat 4 * (X * X) + X + nat 3
        m3 = nat 4 * (Y * Y) + Y + nat 3
        H  = nat 6 * Sv
    in (H * U + (m1 * nat 5 + (m2 * nat 1 + (m3 * nat 1 + 0#))))
       ≈ ((H * nat 9 + nat 6) + (m1 * Sv + (m2 * Y + (m3 * X + 0#))))
  v9-moved X Y =
    let open Basis X Y
        lhsE = ((NN 6 :* (VX :+ VY)) :* ((VX :+ ONE) :* (VY :+ ONE)))
             :+ (((NN 10 :* (VX :+ VY) :+ NN 2 :* (VX :* VY)) :* NN 5)
                :+ (((NN 4 :* (VX :* VX) :+ VX :+ NN 3) :* NN 1)
                   :+ (((NN 4 :* (VY :* VY) :+ VY :+ NN 3) :* NN 1) :+ ZERO)))
        rhsE = ((NN 6 :* (VX :+ VY) :* NN 9) :+ NN 6)
             :+ (((NN 10 :* (VX :+ VY) :+ NN 2 :* (VX :* VY)) :* (VX :+ VY))
                :+ (((NN 4 :* (VX :* VX) :+ VX :+ NN 3) :* VY)
                   :+ (((NN 4 :* (VY :* VY) :+ VY :+ NN 3) :* VX) :+ ZERO)))
    in begin
      ⟦ lhsE ⟧ ≈⟨ hom lhsE ⟩
      sumM (sem lhsE) ≈⟨ tally≈ (sem lhsE) ⟩
      evalS (foldS (sem lhsE) empty) ≈⟨ refl ⟩
      evalS (foldS (sem rhsE) empty) ≈⟨ sym (tally≈ (sem rhsE)) ⟩
      sumM (sem rhsE) ≈⟨ sym (hom rhsE) ⟩
      ⟦ rhsE ⟧ ∎
    where
      open Basis X Y

      data Ex : Set where
        VX VY ONE ZERO : Ex
        NN : ℕ → Ex
        _:+_ : Ex → Ex → Ex
        _:*_ : Ex → Ex → Ex

      infixl 6 _:+_
      infixl 7 _:*_

      ⟦_⟧ : Ex → Carrier
      ⟦ VX ⟧ = X
      ⟦ VY ⟧ = Y
      ⟦ ONE ⟧ = 1#
      ⟦ ZERO ⟧ = 0#
      ⟦ NN n ⟧ = nat n
      ⟦ e :+ f ⟧ = ⟦ e ⟧ + ⟦ f ⟧
      ⟦ e :* f ⟧ = ⟦ e ⟧ * ⟦ f ⟧

      Mono : Set
      Mono = ℕ × ℕ × ℕ

      Ms : Set
      Ms = List Mono

      pow : Carrier → ℕ → Carrier
      pow t zero = 1#
      pow t (suc n) = t * pow t n

      term : Mono → Carrier
      term (c , a , b) = nat c * (pow X a * pow Y b)

      sumM : Ms → Carrier
      sumM [] = 0#
      sumM (m ∷ ms) = term m + sumM ms

      scale : Mono → Ms → Ms
      scale _ [] = []
      scale (c , a , b) ((d , a′ , b′) ∷ ys) =
        (c ℕ.* d , a ℕ.+ a′ , b ℕ.+ b′) ∷ scale (c , a , b) ys

      mulₘ : Ms → Ms → Ms
      mulₘ [] _ = []
      mulₘ (m ∷ xs) ys = scale m ys ++ mulₘ xs ys

      sem : Ex → Ms
      sem VX = (1 , 1 , 0) ∷ []
      sem VY = (1 , 0 , 1) ∷ []
      sem ONE = (1 , 0 , 0) ∷ []
      sem ZERO = []
      sem (NN n) = (n , 0 , 0) ∷ []
      sem (e :+ f) = sem e ++ sem f
      sem (e :* f) = mulₘ (sem e) (sem f)

      ++≈ : ∀ xs ys → sumM (xs ++ ys) ≈ sumM xs + sumM ys
      ++≈ [] ys = sym (+-identityˡ (sumM ys))
      ++≈ (m ∷ xs) ys = begin
        term m + sumM (xs ++ ys) ≈⟨ +-congˡ (++≈ xs ys) ⟩
        term m + (sumM xs + sumM ys) ≈⟨ sym (+-assoc (term m) (sumM xs) (sumM ys)) ⟩
        (term m + sumM xs) + sumM ys ∎

      swap4 : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
      swap4 a b c d = begin
        (a * b) * (c * d) ≈⟨ *-assoc a b (c * d) ⟩
        a * (b * (c * d)) ≈⟨ *-congˡ (sym (*-assoc b c d)) ⟩
        a * ((b * c) * d) ≈⟨ *-congˡ (*-congʳ (*-comm b c)) ⟩
        a * ((c * b) * d) ≈⟨ *-congˡ (*-assoc c b d) ⟩
        a * (c * (b * d)) ≈⟨ sym (*-assoc a c (b * d)) ⟩
        (a * c) * (b * d) ∎

      pow-+ : ∀ t m n → pow t (m ℕ.+ n) ≈ pow t m * pow t n
      pow-+ t zero n = sym (*-identityˡ (pow t n))
      pow-+ t (suc m) n = begin
        t * pow t (m ℕ.+ n) ≈⟨ *-congˡ (pow-+ t m n) ⟩
        t * (pow t m * pow t n) ≈⟨ sym (*-assoc t (pow t m) (pow t n)) ⟩
        (t * pow t m) * pow t n ∎

      term* : ∀ m n → term m * term n ≈ term (let (c , a , b) = m ; (d , a′ , b′) = n in (c ℕ.* d , a ℕ.+ a′ , b ℕ.+ b′))
      term* (c , a , b) (d , a′ , b′) = begin
        (nat c * (pow X a * pow Y b)) * (nat d * (pow X a′ * pow Y b′))
          ≈⟨ swap4 (nat c) (pow X a * pow Y b) (nat d) (pow X a′ * pow Y b′) ⟩
        (nat c * nat d) * ((pow X a * pow Y b) * (pow X a′ * pow Y b′))
          ≈⟨ *-cong (sym (natCast-* R c d)) (swap4 (pow X a) (pow Y b) (pow X a′) (pow Y b′)) ⟩
        nat (c ℕ.* d) * ((pow X a * pow X a′) * (pow Y b * pow Y b′))
          ≈⟨ *-congˡ (*-cong (sym (pow-+ X a a′)) (sym (pow-+ Y b b′))) ⟩
        nat (c ℕ.* d) * (pow X (a ℕ.+ a′) * pow Y (b ℕ.+ b′)) ∎

      scale≈ : ∀ m ys → sumM (scale m ys) ≈ term m * sumM ys
      scale≈ _ [] = sym (zeroʳ _)
      scale≈ m (n ∷ ys) = begin
        term (let (c , a , b) = m ; (d , a′ , b′) = n in (c ℕ.* d , a ℕ.+ a′ , b ℕ.+ b′)) + sumM (scale m ys)
          ≈⟨ +-cong (sym (term* m n)) (scale≈ m ys) ⟩
        term m * term n + term m * sumM ys
          ≈⟨ sym (distribˡ (term m) (term n) (sumM ys)) ⟩
        term m * (term n + sumM ys) ∎

      mul≈ : ∀ xs ys → sumM (mulₘ xs ys) ≈ sumM xs * sumM ys
      mul≈ [] ys = sym (zeroˡ (sumM ys))
      mul≈ (m ∷ xs) ys = begin
        sumM (scale m ys ++ mulₘ xs ys) ≈⟨ ++≈ (scale m ys) (mulₘ xs ys) ⟩
        sumM (scale m ys) + sumM (mulₘ xs ys) ≈⟨ +-cong (scale≈ m ys) (mul≈ xs ys) ⟩
        term m * sumM ys + sumM xs * sumM ys
          ≈⟨ sym (distribʳ (sumM ys) (term m) (sumM xs)) ⟩
        (term m + sumM xs) * sumM ys ∎

      hom : ∀ e → ⟦ e ⟧ ≈ sumM (sem e)
      hom VX = begin
        X ≈⟨ sym (trans (*-congʳ nat1≈1) (*-identityˡ X)) ⟩
        nat 1 * X ≈⟨ *-congˡ (sym (*-identityʳ X)) ⟩
        nat 1 * (X * 1#) ≈⟨ *-congˡ (sym (*-identityʳ (X * 1#))) ⟩
        nat 1 * ((X * 1#) * 1#) ≈⟨ sym (+-identityʳ _) ⟩
        nat 1 * ((X * 1#) * 1#) + 0# ∎
      hom VY = begin
        Y ≈⟨ sym (trans (*-congʳ nat1≈1) (*-identityˡ Y)) ⟩
        nat 1 * Y ≈⟨ *-congˡ (sym (*-identityʳ Y)) ⟩
        nat 1 * (Y * 1#) ≈⟨ *-congˡ (sym (*-identityˡ (Y * 1#))) ⟩
        nat 1 * (1# * (Y * 1#)) ≈⟨ sym (+-identityʳ _) ⟩
        nat 1 * (1# * (Y * 1#)) + 0# ∎
      hom ONE = begin
        1# ≈⟨ sym nat1≈1 ⟩
        nat 1 ≈⟨ sym (*-identityʳ (nat 1)) ⟩
        nat 1 * 1# ≈⟨ *-congˡ (sym (*-identityˡ 1#)) ⟩
        nat 1 * (1# * 1#) ≈⟨ sym (+-identityʳ _) ⟩
        nat 1 * (1# * 1#) + 0# ∎
      hom ZERO = refl
      hom (NN n) = begin
        nat n ≈⟨ sym (*-identityʳ (nat n)) ⟩
        nat n * 1# ≈⟨ *-congˡ (sym (*-identityˡ 1#)) ⟩
        nat n * (1# * 1#) ≈⟨ sym (+-identityʳ _) ⟩
        nat n * (1# * 1#) + 0# ∎
      hom (e :+ f) = trans (+-cong (hom e) (hom f)) (sym (++≈ (sem e) (sem f)))
      hom (e :* f) = trans (*-cong (hom e) (hom f)) (sym (mul≈ (sem e) (sem f)))

      St : Set
      St = C8 × Ms

      empty : St
      empty = z8 , []

      evalS : St → Carrier
      evalS (t , rest) = ev t + sumM rest

      addS : Mono → St → St
      addS (c , suc (suc ℕ.zero) , suc ℕ.zero) (t , rest) = add0 c t , rest
      addS (c , suc ℕ.zero , suc (suc ℕ.zero)) (t , rest) = add1 c t , rest
      addS (c , suc (suc ℕ.zero) , ℕ.zero) (t , rest) = add2 c t , rest
      addS (c , ℕ.zero , suc (suc ℕ.zero)) (t , rest) = add3 c t , rest
      addS (c , suc ℕ.zero , suc ℕ.zero) (t , rest) = add4 c t , rest
      addS (c , suc ℕ.zero , ℕ.zero) (t , rest) = add5 c t , rest
      addS (c , ℕ.zero , suc ℕ.zero) (t , rest) = add6 c t , rest
      addS (c , ℕ.zero , ℕ.zero) (t , rest) = add7 c t , rest
      addS (c , suc (suc ℕ.zero) , suc (suc b)) (t , rest) = t , (c , suc (suc ℕ.zero) , suc (suc b)) ∷ rest
      addS (c , suc ℕ.zero , suc (suc (suc b))) (t , rest) = t , (c , suc ℕ.zero , suc (suc (suc b))) ∷ rest
      addS (c , ℕ.zero , suc (suc (suc b))) (t , rest) = t , (c , ℕ.zero , suc (suc (suc b))) ∷ rest
      addS (c , suc (suc (suc a)) , b) (t , rest) = t , (c , suc (suc (suc a)) , b) ∷ rest

      via : ∀ {m t rest} slot → ev slot ≈ m + ev t → ev slot + sumM rest ≈ m + (ev t + sumM rest)
      via {m} {t} {rest} slot eq = trans (+-congʳ eq) (+-assoc m (ev t) (sumM rest))

      -- nat c · (pow X a · pow Y b) against the basis monomial of that bidegree.
      face : ∀ c a b mono → pow X a * pow Y b ≈ mono → term (c , a , b) ≈ nat c * mono
      face c a b mono eq = *-congˡ eq

      xxy≈ : pow X 2 * pow Y 1 ≈ xxy
      xxy≈ = begin
        (X * (X * 1#)) * (Y * 1#) ≈⟨ *-cong (*-congˡ (*-identityʳ X)) (*-identityʳ Y) ⟩
        (X * X) * Y ∎

      xyy≈ : pow X 1 * pow Y 2 ≈ xyy
      xyy≈ = begin
        (X * 1#) * (Y * (Y * 1#)) ≈⟨ *-cong (*-identityʳ X) (*-congˡ (*-identityʳ Y)) ⟩
        X * (Y * Y) ≈⟨ sym (*-assoc X Y Y) ⟩
        (X * Y) * Y ∎

      xx≈ : pow X 2 * pow Y 0 ≈ xx
      xx≈ = begin
        (X * (X * 1#)) * 1# ≈⟨ *-identityʳ _ ⟩
        X * (X * 1#) ≈⟨ *-congˡ (*-identityʳ X) ⟩
        X * X ∎

      yy≈ : pow X 0 * pow Y 2 ≈ yy
      yy≈ = begin
        1# * (Y * (Y * 1#)) ≈⟨ *-identityˡ _ ⟩
        Y * (Y * 1#) ≈⟨ *-congˡ (*-identityʳ Y) ⟩
        Y * Y ∎

      xy≈ : pow X 1 * pow Y 1 ≈ xy
      xy≈ = begin
        (X * 1#) * (Y * 1#) ≈⟨ *-cong (*-identityʳ X) (*-identityʳ Y) ⟩
        X * Y ∎

      x≈ : pow X 1 * pow Y 0 ≈ X
      x≈ = begin
        (X * 1#) * 1# ≈⟨ *-identityʳ _ ⟩
        X * 1# ≈⟨ *-identityʳ X ⟩
        X ∎

      y≈ : pow X 0 * pow Y 1 ≈ Y
      y≈ = begin
        1# * (Y * 1#) ≈⟨ *-identityˡ _ ⟩
        Y * 1# ≈⟨ *-identityʳ Y ⟩
        Y ∎

      c≈ : pow X 0 * pow Y 0 ≈ 1#
      c≈ = *-identityˡ 1#

      slide : ∀ t m rest → ev t + (m + sumM rest) ≈ m + (ev t + sumM rest)
      slide t m rest = begin
        ev t + (m + sumM rest) ≈⟨ sym (+-assoc (ev t) m (sumM rest)) ⟩
        (ev t + m) + sumM rest ≈⟨ +-congʳ (+-comm (ev t) m) ⟩
        (m + ev t) + sumM rest ≈⟨ +-assoc m (ev t) (sumM rest) ⟩
        m + (ev t + sumM rest) ∎

      add≈ : ∀ m s → evalS (addS m s) ≈ term m + evalS s
      add≈ (c , suc (suc ℕ.zero) , suc ℕ.zero) (t , rest) =
            via {m = term (c , 2 , 1)} {t = t} {rest = rest} (add0 c t)
              (trans (slot0′ c t) (sym (+-congʳ (face c 2 1 xxy xxy≈))))
      add≈ (c , suc ℕ.zero , suc (suc ℕ.zero)) (t , rest) =
            via {m = term (c , 1 , 2)} {t = t} {rest = rest} (add1 c t)
              (trans (slot1′ c t) (sym (+-congʳ (face c 1 2 xyy xyy≈))))
      add≈ (c , suc (suc ℕ.zero) , ℕ.zero) (t , rest) =
            via {m = term (c , 2 , 0)} {t = t} {rest = rest} (add2 c t)
              (trans (slot2′ c t) (sym (+-congʳ (face c 2 0 xx xx≈))))
      add≈ (c , ℕ.zero , suc (suc ℕ.zero)) (t , rest) =
            via {m = term (c , 0 , 2)} {t = t} {rest = rest} (add3 c t)
              (trans (slot3′ c t) (sym (+-congʳ (face c 0 2 yy yy≈))))
      add≈ (c , suc ℕ.zero , suc ℕ.zero) (t , rest) =
            via {m = term (c , 1 , 1)} {t = t} {rest = rest} (add4 c t)
              (trans (slot4′ c t) (sym (+-congʳ (face c 1 1 xy xy≈))))
      add≈ (c , suc ℕ.zero , ℕ.zero) (t , rest) =
            via {m = term (c , 1 , 0)} {t = t} {rest = rest} (add5 c t)
              (trans (slot5′ c t) (sym (+-congʳ (face c 1 0 X x≈))))
      add≈ (c , ℕ.zero , suc ℕ.zero) (t , rest) =
            via {m = term (c , 0 , 1)} {t = t} {rest = rest} (add6 c t)
              (trans (slot6′ c t) (sym (+-congʳ (face c 0 1 Y y≈))))
      add≈ (c , ℕ.zero , ℕ.zero) (t , rest) =
            via {m = term (c , 0 , 0)} {t = t} {rest = rest} (add7 c t)
              (trans (slot7′ c t) (sym (+-congʳ (begin
                nat c * (1# * 1#) ≈⟨ *-congˡ (*-identityˡ 1#) ⟩
                nat c * 1# ≈⟨ *-identityʳ (nat c) ⟩
                nat c ∎))))
      add≈ (c , suc (suc ℕ.zero) , suc (suc b)) (t , rest) =
            slide t (term (c , suc (suc ℕ.zero) , suc (suc b))) rest
      add≈ (c , suc ℕ.zero , suc (suc (suc b))) (t , rest) =
            slide t (term (c , suc ℕ.zero , suc (suc (suc b)))) rest
      add≈ (c , ℕ.zero , suc (suc (suc b))) (t , rest) =
            slide t (term (c , ℕ.zero , suc (suc (suc b)))) rest
      add≈ (c , suc (suc (suc a)) , b) (t , rest) =
            slide t (term (c , suc (suc (suc a)) , b)) rest

      foldS : Ms → St → St
      foldS [] s = s
      foldS (m ∷ ms) s = addS m (foldS ms s)

      tally≈ : ∀ ms → sumM ms ≈ evalS (foldS ms empty)
      tally≈ [] = sym (begin
        ev z8 + 0# ≈⟨ +-congʳ ev-0 ⟩
        0# + 0# ≈⟨ +-identityˡ 0# ⟩
        0# ∎)
      tally≈ (m ∷ ms) = begin
        term m + sumM ms ≈⟨ +-congˡ (tally≈ ms) ⟩
        term m + evalS (foldS ms empty) ≈⟨ sym (add≈ m (foldS ms empty)) ⟩
        evalS (addS m (foldS ms empty)) ∎


  module _ (X Y : Carrier) (X≥1 : 1# ≲ X) (Y≥1 : 1# ≲ Y) (S≥5 : nat 5 ≲ (X + Y)) where
    Sv : Carrier
    Sv = X + Y

    Uv : Carrier
    Uv = (X + 1#) * (Y + 1#)

    m1 m2 m3 H₉ V₉ : Carrier
    m1 = nat 10 * Sv + nat 2 * (X * Y)
    m2 = nat 4 * (X * X) + X + nat 3
    m3 = nat 4 * (Y * Y) + Y + nat 3
    H₉ = nat 6 * Sv
    V₉ = nat 9

    private
      one≲+ : ∀ {a} → 1# ≲ a → 1# ≲ (a + 1#)
      one≲+ {a} h = ≲-trans (≲-reflexive (sym (+-identityˡ 1#))) (add-mono (zero-least a) ≲-refl)

    U≥1 : 1# ≲ Uv
    U≥1 = ≲-trans (≲-reflexive (sym (*-identityˡ 1#))) (mul-mono (one≲+ X≥1) (one≲+ Y≥1))

    -- Premises: S ≳ 5, Y ≳ 1, X ≳ 1, with the positive coefficient polynomials.
    v9-premises : List (Premise R S zero-least)
    v9-premises =
      prem m1 Sv (nat 5) S≥5 ∷
      prem m2 Y (nat 1) (nat1≲ Y≥1) ∷
      prem m3 X (nat 1) (nat1≲ X≥1) ∷ []

    v9-identity : (H₉ * Uv + sumRhs R S zero-least v9-premises)
                  ≈ ((H₉ * V₉ + nat 6) + sumLhs R S zero-least v9-premises)
    v9-identity = v9-moved X Y

    -- w = 5, v = 9.  z bounds the weighted right-hand side Σ hⱼ·bⱼ.
    module _ (z : ℕ) (Z≤z : sumRhs R S zero-least v9-premises ≲ nat z) where

      v9-catalyst : Carrier
      v9-catalyst = root-catalyst R S zero-least H₉ Uv V₉ 5 z 9 v9-premises U≥1 Z≤z ≲-refl v9-identity

      v9-works : (V₉ * v9-catalyst) ≲ (Uv * v9-catalyst)
      v9-works = root-catalyst-works R S zero-least H₉ Uv V₉ 5 z 9 v9-premises U≥1 Z≤z ≲-refl v9-identity

      v9-lower : 1 ℕ.≤ z → 1# ≲ v9-catalyst
      v9-lower = root-catalyst-lower R S zero-least H₉ Uv V₉ 5 z 9 v9-premises U≥1 Z≤z ≲-refl v9-identity

      -- root-catalyst builds nat (z · 9) · H + nat z.  That is 9z·H + z.
      v9-catalyst-form : v9-catalyst ≈ (nat (9 ℕ.* z) * H₉ + nat z)
      v9-catalyst-form = +-congʳ (*-congʳ (≡⇒≈ (cong nat (ℕP.*-comm z 9))))

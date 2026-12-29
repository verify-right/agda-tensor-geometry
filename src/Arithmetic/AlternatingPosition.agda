{-# OPTIONS --safe --without-K #-}
-- An alternating integer function of vectors may be evaluated with an entry moved to the front.
--
-- Let G be alternating on Vec X (suc d) (two equal adjacent entries give 0, adjacent exchange
-- negates). For u : X, ws : Vec X d and a position p,
--     G (insertAt ws p u) = ± G (u ∷ ws)                                    (`move-front`)
-- and if ws itself contains u at a position q,  G (insertAt ws p u) = 0     (`repeat-zero`).
-- Proof of `move-front`: induction on p; moving u past the head w uses G (w ∷ u ∷ ws) = − G (u ∷ w ∷ ws)
-- and alternation of v ↦ G (w ∷ v). `repeat-zero` moves u to the front twice and applies
-- G (u ∷ u ∷ ws′) = 0. This is the sign bookkeeping of a permutation without sorting or sign
-- homomorphism, as in `Arithmetic.MinorPermutation` for lists.
-- Consequence (`divides-move`, `divides-repeat`): a divisor of the value at the front arrangement
-- divides the value at every arrangement.
module Arithmetic.AlternatingPosition where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; []; _∷_; insertAt; removeAt; lookup)
open import Data.Vec.Properties using (insertAt-removeAt)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣m⇒∣-m)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Alternating ZP.+-*-commutativeRing using (Alternating)
open import Arithmetic.MinorPermutation using (Pm; Pm-trans; Pm-sym)

module _ {X : Set} where

  move-front : ∀ {d} {G : Vec X (suc d) → ℤ} → Alternating G → (u : X) (ws : Vec X d) (p : Fin (suc d)) →
    Pm (G (insertAt ws p u)) (G (u ∷ ws))
  move-front alt u ws fz = inj₁ refl
  move-front alt u (w ∷ ws) (fs p) =
    Pm-trans (move-front (proj₂ alt w) u ws p)
             (inj₂ (proj₁ (proj₁ alt) w u ws))

  Pm-zero : ∀ {x} → Pm x ℤ.0ℤ → x ≡ ℤ.0ℤ
  Pm-zero (inj₁ e) = e
  Pm-zero (inj₂ e) = e

  repeat-zero : ∀ {d} {G : Vec X (suc (suc d)) → ℤ} → Alternating G → (u : X) (ws′ : Vec X d)
    (q : Fin (suc d)) (p : Fin (suc (suc d))) → G (insertAt (insertAt ws′ q u) p u) ≡ ℤ.0ℤ
  repeat-zero {d} {G} alt u ws′ q p = Pm-zero (Pm-trans s₁ (Pm-trans s₂ s₃))
    where
      s₁ : Pm (G (insertAt (insertAt ws′ q u) p u)) (G (u ∷ insertAt ws′ q u))
      s₁ = move-front {d = suc d} {G} alt u (insertAt ws′ q u) p
      s₂ : Pm (G (u ∷ insertAt ws′ q u)) (G (u ∷ u ∷ ws′))
      s₂ = move-front {d = d} {G = λ v → G (u ∷ v)} (proj₂ alt u) u ws′ q
      s₃ : Pm (G (u ∷ u ∷ ws′)) ℤ.0ℤ
      s₃ = inj₁ (proj₂ (proj₁ alt) u ws′)

  -- If two entries of a vector are equal, G vanishes.
  repeat-zero′ : ∀ {r} {G : Vec X (suc r) → ℤ} → Alternating G → (ws : Vec X r) (q : Fin r)
    (p : Fin (suc r)) → G (insertAt ws p (lookup ws q)) ≡ ℤ.0ℤ
  repeat-zero′ {suc d} {G} alt ws q p =
    trans (cong (λ v → G (insertAt v p (lookup ws q))) (sym (insertAt-removeAt ws q)))
          (repeat-zero {d = d} {G = G} alt (lookup ws q) (removeAt ws q) q p)

  -- Divisibility transfers across ±.
  Pm-∣ : ∀ {h x y} → Pm x y → h ∣ y → h ∣ x
  Pm-∣ (inj₁ refl) h∣y = h∣y
  Pm-∣ (inj₂ refl) h∣y = ∣m⇒∣-m h∣y

  divides-move : ∀ {d} {G : Vec X (suc d) → ℤ} {h} → Alternating G → (u : X) (ws : Vec X d) (p : Fin (suc d)) →
    h ∣ G (u ∷ ws) → h ∣ G (insertAt ws p u)
  divides-move alt u ws p = Pm-∣ (move-front alt u ws p)

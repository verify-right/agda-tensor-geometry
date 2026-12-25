{-# OPTIONS --safe --without-K #-}
-- The cleared tilted partition function  ZZ x B N = Π_{i<N} (x^(2i+1) + B^(2i+1))
-- (Arithmetic.TiltModes, over ℤ) at natural tilts x = p, B = r is the natural number
-- `numer p r (oddWeights 0 N)` of the Chernoff bound (Arithmetic.EnergyCounting), and
-- the denominator is  denom p r (oddWeights 0 N) = r^(N·N).
module Arithmetic.TiltNumer where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_)
import Data.Integer.Properties as ℤ
open import Data.List.Base using (_∷_; []; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Arithmetic.EnergyCounting using (numer; denom)
open import Arithmetic.FermionAsymptoticUpper using (oddWeights)
open import Arithmetic.SubsetSums using (numer-++; denom-++)
open import Arithmetic.TiltModes using (pw; ZZ; mv)

private
  pw-pos : ∀ q n → pw (+ q) n ≡ + (q ℕ.^ n)
  pw-pos q zero    = refl
  pw-pos q (suc n) = trans (cong (+ q *_) (pw-pos q n)) (ℤ.pos-distrib-* q (q ℕ.^ n))

  -- x·(x²)^N = x^(2N+1)
  odd-pow : ∀ q N → q ℕ.* (q ℕ.* q) ℕ.^ N ≡ q ℕ.^ (2 ℕ.* N ℕ.+ 1)
  odd-pow q N =
    trans (cong (q ℕ.*_) (trans (cong (ℕ._^ N) (sq q)) (ℕ.^-*-assoc q 2 N)))
      (trans (ℕ.*-comm q (q ℕ.^ (2 ℕ.* N)))
        (trans (cong (q ℕ.^ (2 ℕ.* N) ℕ.*_) (sym (ℕ.^-identityʳ q)))
               (sym (ℕ.^-distribˡ-+-* q (2 ℕ.* N) 1))))
    where sq : ∀ q → q ℕ.* q ≡ q ℕ.^ 2
          sq q = cong (q ℕ.*_) (sym (ℕ.*-identityʳ q))

  mv-pos : ∀ q N → pw (+ q * + q) N ≡ + ((q ℕ.* q) ℕ.^ N)
  mv-pos q N = trans (cong (λ z → pw z N) (ℤ.pos-distrib-* q q)) (pw-pos (q ℕ.* q) N)

  odd-snoc : ∀ p n → oddWeights p (suc n) ≡ oddWeights p n ++ (2 ℕ.* (p ℕ.+ n) ℕ.+ 1 ∷ [])
  odd-snoc p zero    = cong (λ z → 2 ℕ.* z ℕ.+ 1 ∷ []) (sym (ℕ.+-identityʳ p))
  odd-snoc p (suc n) = trans (cong (2 ℕ.* p ℕ.+ 1 ∷_) (odd-snoc (suc p) n))
                         (cong (λ z → 2 ℕ.* p ℕ.+ 1 ∷ oddWeights (suc p) n ++ (2 ℕ.* z ℕ.+ 1 ∷ [])) (sym (ℕ.+-suc p n)))

-- mode N of ZZ has weight 2N+1
mode-pos : ∀ q N → + q * pw (+ q * + q) N ≡ + (q ℕ.^ (2 ℕ.* N ℕ.+ 1))
mode-pos q N = trans (cong (+ q *_) (mv-pos q N)) (trans (ℤ.pos-distrib-* q _) (cong +_ (odd-pow q N)))

private
  w′ : ℕ → ℕ
  w′ N = 2 ℕ.* N ℕ.+ 1

  numer-suc : ∀ p r N → numer p r (oddWeights 0 (suc N)) ≡ numer p r (oddWeights 0 N) ℕ.* ((r ℕ.^ w′ N ℕ.+ p ℕ.^ w′ N) ℕ.* 1)
  numer-suc p r N = trans (cong (numer p r) (odd-snoc 0 N)) (numer-++ p r (oddWeights 0 N) (w′ N ∷ []))

  eqn : ∀ a b n → (a ℕ.+ b) ℕ.* n ≡ n ℕ.* ((b ℕ.+ a) ℕ.* 1)
  eqn = solve-∀

ZZ-numer : ∀ p r N → ZZ (+ p) (+ r) N ≡ + numer p r (oddWeights 0 N)
ZZ-numer p r zero    = refl
ZZ-numer p r (suc N) =
  trans (cong₂ (λ u v → (u + v) * ZZ (+ p) (+ r) N) (mode-pos p N) (mode-pos r N))
    (trans (cong ((+ (p ℕ.^ w′ N) + + (r ℕ.^ w′ N)) *_) (ZZ-numer p r N))
      (trans (cong (_* + numer p r (oddWeights 0 N)) (sym (ℤ.pos-+ (p ℕ.^ w′ N) (r ℕ.^ w′ N))))
        (trans (ℤ.pos-distrib-* (p ℕ.^ w′ N ℕ.+ r ℕ.^ w′ N) (numer p r (oddWeights 0 N)))
          (trans (cong +_ (eqn (p ℕ.^ w′ N) (r ℕ.^ w′ N) (numer p r (oddWeights 0 N))))
                 (cong +_ (sym (numer-suc p r N)))))))

denom-odd : ∀ p r N → denom p r (oddWeights 0 N) ≡ r ℕ.^ (N ℕ.* N)
denom-odd p r zero    = refl
denom-odd p r (suc N) =
  trans (cong (denom p r) (odd-snoc 0 N))
    (trans (denom-++ p r (oddWeights 0 N) (w′ N ∷ []))
      (trans (cong₂ ℕ._*_ (denom-odd p r N) (ℕ.*-identityʳ (r ℕ.^ w′ N)))
        (trans (sym (ℕ.^-distribˡ-+-* r (N ℕ.* N) (w′ N)))
               (cong (r ℕ.^_) (sq N)))))
  where sq : ∀ N → N ℕ.* N ℕ.+ (2 ℕ.* N ℕ.+ 1) ≡ suc N ℕ.* suc N
        sq = solve-∀

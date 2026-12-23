{-# OPTIONS --safe --without-K #-}
-- No length of (N , 1) in a prime radical tower.
--
-- Let ps be distinct primes, K(ps) = ℚ[√p₁]…[√pₖ] the radical tower
-- (Arithmetic.PrimeRadicands.good-primes) and N = 2 · ∏ ps. Then
--
--   * s = sf (N² + 1) is squarefree, s ≠ 0, s ≠ 1, and no p ∈ ps divides s;
--   * hence `Indep (map ℕ→ℚ ps) (ℕ→ℚ s)`
--     (Arithmetic.PrimeRadicands.indep-primes);
--   * `no-length`: there is no a ∈ K(ps) with 0 ≤ a and a² = ι (N² + 1),
--     i.e. no a with `IsLenK (N , 1) a`.
--
-- Proof of the last point: N² + 1 = r² s (Arithmetic.Squarefree.sf-factor),
-- so a² = ι s · (ι r)²; independence gives ι r = 0, so r = 0 and N² + 1 = 0.
--
-- This is the arithmetic core of the statement that no finite prime tower
-- contains all lengths of planar integer vectors; see Arithmetic.NoUniversalTower
-- for the divisibility facts.
module Arithmetic.NoLengthInTower where

open import Arithmetic.NoUniversalTower using (N; outside; not-square)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PrimeRadicands using (Distinct; good-primes; indep-primes; prime≢0; ℕ→ℚ-pos)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-+; ℕ→ℚ-*)
open import Arithmetic.RadicalTowerOrder using (Good; Indep; Level; tower)
open import Arithmetic.Squarefree using (SqFree; sf; sf-factor; sf-squarefree; decompose; module Decomp)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate; lookup)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-trans)
open import Data.Nat.ListAction using (product)
import Data.Nat.Properties as P
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

private
  prod≥1 : ∀ {ps} → All Prime ps → 1 ≤ product ps
  prod≥1 [] = s≤s z≤n
  prod≥1 {p ∷ ps} (pp ∷ pps) = P.*-mono-≤ {1} {p} {1} {product ps} (P.n≢0⇒n>0 (prime≢0 pp)) (prod≥1 pps)

  N≥1 : ∀ {ps} → All Prime ps → 1 ≤ N ps
  N≥1 {ps} pps = P.*-mono-≤ {1} {2} {1} {product ps} (s≤s z≤n) (prod≥1 pps)

module Squarefree-part (ps : List ℕ) (pps : All Prime ps) where
  n : ℕ
  n = N ps * N ps + 1

  n≢0 : n ≢ 0
  n≢0 e = P.1+n≢0 (trans (sym (P.+-comm (N ps * N ps) 1)) e)

  D = decompose n n≢0
  r s : ℕ
  r = Decomp.root D
  s = sf n n≢0

  n≡ : n ≡ r * r * s
  n≡ = sf-factor n n≢0

  r≢0 : r ≢ 0
  r≢0 r0 = n≢0 (trans n≡ (cong (λ z → z * z * s) r0))

  s≢0 : s ≢ 0
  s≢0 s0 = n≢0 (trans n≡ (trans (cong (r * r *_) s0) (P.*-zeroʳ (r * r))))

  s≢1 : s ≢ 1
  s≢1 s1 = not-square (N ps) r (N≥1 pps) (trans (sym (P.*-identityʳ (r * r)))
    (trans (cong (r * r *_) (sym s1)) (sym n≡)))

  s∣n : s ∣ n
  s∣n = divides (r * r) n≡

  -- no p ∈ ps divides the squarefree part
  coprime-s : All (λ p → ¬ p ∣ s) ps
  coprime-s = tabulate (λ {p} p∈ → λ p∣s → outside (lookupPrime p∈) p∈ (∣-trans p∣s s∣n))
    where
    lookupPrime : ∀ {p} → p ∈ ps → Prime p
    lookupPrime = lookup pps

  indep : Distinct ps → Indep (map ℕ→ℚ ps) (ℕ→ℚ s)
  indep dps = indep-primes ps s dps pps coprime-s (sf-squarefree n n≢0) s≢0 s≢1

-- √(sf (N²+1)) is not in K(ps); consequently no length of (N , 1) exists.
no-length : ∀ ps (dps : Distinct ps) (pps : All Prime ps) →
  let L = tower (map ℕ→ℚ ps) (good-primes ps dps pps) in
  ∀ a → ¬ Lengths.IsLenK (Level.K L) (Level.embedding L) (ℕ→ℚ (N ps) , 1ℚ) a
no-length ps dps pps a len = prime≢0-contra
  where
  open Squarefree-part ps pps
  L = tower (map ℕ→ℚ ps) (good-primes ps dps pps)
  open Level L using (K; embedding; irr)
  open Embedding embedding
  open OrderedDomain K using () renaming (_*_ to _*K_)
  ρ : ℚ
  ρ = ℕ→ℚ r
  q-eq : ℕ→ℚ (N ps) *ℚ ℕ→ℚ (N ps) +ℚ 1ℚ *ℚ 1ℚ ≡ ℕ→ℚ s *ℚ (ρ *ℚ ρ)
  q-eq = trans (cong₂ _+ℚ_ (sym (ℕ→ℚ-* (N ps) (N ps))) (trans (Q.*-identityˡ 1ℚ) (sym (Q.+-identityʳ 1ℚ))))
    (trans (sym (ℕ→ℚ-+ (N ps * N ps) 1))
      (trans (cong ℕ→ℚ n≡)
        (trans (ℕ→ℚ-* (r * r) s)
          (trans (cong (_*ℚ ℕ→ℚ s) (ℕ→ℚ-* r r)) (Q.*-comm (ρ *ℚ ρ) (ℕ→ℚ s))))))
  sq : a *K a ≡ ι (ℕ→ℚ s) *K (ι ρ *K ι ρ)
  sq = trans (Lengths.IsLenK.square len) (trans (cong ι q-eq) (trans (ι-* (ℕ→ℚ s) (ρ *ℚ ρ)) (cong (ι (ℕ→ℚ s) *K_) (ι-* ρ ρ))))
  prime≢0-contra : ⊥
  prime≢0-contra = proj₂ (ℕ→ℚ-pos r≢0) (sym (ι-inj0 (proj₂ (irr (ℕ→ℚ s) (indep dps) a (ι ρ) sq))))

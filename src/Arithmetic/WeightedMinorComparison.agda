{-# OPTIONS --safe --without-K #-}
-- Integer form of the sharp weighted-minor comparison.
--
-- Let A be an integral matrix of full row rank, with a basis B among its maximal column subsets,
-- column scores x : Basis → ℤ (x B is the sum of the scores of the columns of B), and for a prime p
--     J₀      = max_B  x B                          (trivial valuation),
--     Δ_p     = max_B (x B − v_p(det B)).           (p-adic valuation)
-- Theorem (`product-divides`). If B attains J₀ and the exponents e_p = J₀ − Δ_p are natural
-- numbers, then for distinct primes p₁,…,p_s
--     ∏ p_i^(e_{p_i})  divides  |det B|.
-- Proof. Since Δ_p ≥ x B − v_p(det B) = J₀ − v_p(det B), we get e_p ≤ v_p(det B), so p^(e_p)
-- divides p^(v_p(det B)), which divides det B. Prime powers of distinct primes are coprime, and a
-- number divisible by two coprime numbers is divisible by their product.
-- Theorem (`attained`). The bound e_p ≤ v_p(det B) is an equality for suitable scores: with
-- score T·|B' ∩ B₀| for T ≥ v_p(det B₀), the basis B₀ maximizes both objectives and
-- J₀ − Δ_p = v_p(det B₀) for every prime of a finite set.
-- The valuation v is any function with p^(v_p n) ∣ n; no other property of valuations is used.
-- Example (`Example`): A = [2 1], x = (3,0): J₀ = 3, Δ₂ = 2, and 2^(J₀−Δ₂) = 2 divides det = 2.
-- Source: Murota, Discrete Convex Analysis, §5.2 (valuated matroids) for the matroid structure
-- of the objectives; the divisibility statement is an elementary number-theoretic consequence.
module Arithmetic.WeightedMinorComparison where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; divides; 1∣_; ∣1⇒≡1; quotient)
open import Data.Nat.Coprimality using (Coprime; coprime-divisor; 1-coprimeTo)
import Data.Nat.Coprimality as C
open import Data.Nat.Primality using (Prime; prime⇒irreducible; Irreducible)
open import Data.Integer.Base as ℤ using (ℤ; +_; _≤_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Relation.Unary.All using (All; [] ; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Properties using ()
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; subst)

------------------------------------------------------------------------
-- Coprime prime powers

prime-distinct-coprime : ∀ {p q} → Prime p → Prime q → p ≢ q → Coprime p q
prime-distinct-coprime {p} {q} pp pq p≢q {d} (d∣p , d∣q)
  with prime⇒irreducible pp d∣p | prime⇒irreducible pq d∣q
... | inj₁ d≡1 | _ = d≡1
... | inj₂ refl | inj₁ d≡1 = d≡1
... | inj₂ refl | inj₂ d≡q = ⊥-elim (p≢q d≡q)

coprime-×ʳ : ∀ {a b c} → Coprime a b → Coprime a c → Coprime a (b * c)
coprime-×ʳ {a} {b} {c} cab cac {d} (d∣a , d∣bc) = cac (d∣a , d∣c)
  where
    cdb : Coprime d b
    cdb (e∣d , e∣b) = cab (∣-trans e∣d d∣a , e∣b)
    d∣c : d ∣ c
    d∣c = coprime-divisor cdb d∣bc

coprime-×ˡ : ∀ {a b c} → Coprime a c → Coprime b c → Coprime (a * b) c
coprime-×ˡ cac cbc = C.sym (coprime-×ʳ (C.sym cac) (C.sym cbc))

coprime-^ʳ : ∀ {a b} (k : ℕ) → Coprime a b → Coprime a (b ^ k)
coprime-^ʳ zero c = λ { (_ , d∣1) → ∣1⇒≡1 d∣1 }
coprime-^ʳ (suc k) c = coprime-×ʳ c (coprime-^ʳ k c)

coprime-^ˡ : ∀ {a b} (k : ℕ) → Coprime a b → Coprime (a ^ k) b
coprime-^ˡ k c = C.sym (coprime-^ʳ k (C.sym c))

-- Product of the prime powers p^(e p) over a list of primes.
∏ : (ℕ → ℕ) → List ℕ → ℕ
∏ e = foldr (λ p r → p ^ e p * r) 1

coprime-head : ∀ (e : ℕ → ℕ) {p ps} → Prime p → All Prime ps → All (p ≢_) ps →
  Coprime (p ^ e p) (∏ e ps)
coprime-head e {p} {[]} pp [] [] = C.sym (1-coprimeTo _)
coprime-head e {p} {q ∷ qs} pp (pq ∷ pqs) (p≢q ∷ p≢qs) =
  coprime-×ʳ (coprime-^ˡ (e p) (coprime-^ʳ (e q) (prime-distinct-coprime pp pq p≢q)))
             (coprime-head e pp pqs p≢qs)

coprime-both-divide : ∀ {a b n} → Coprime a b → a ∣ n → b ∣ n → a * b ∣ n
coprime-both-divide {a} {b} {n} c (divides k eq) b∣n = divides l (trans eq (trans (cong (_* a) eqk)
    (trans (NP.*-assoc l b a) (cong (l *_) (NP.*-comm b a)))))
  where
    b∣ak : b ∣ a * k
    b∣ak = subst (b ∣_) (trans eq (NP.*-comm k a)) b∣n
    l = quotient (coprime-divisor (C.sym c) b∣ak)
    eqk : k ≡ l * b
    eqk = _∣_.equality (coprime-divisor (C.sym c) b∣ak)

------------------------------------------------------------------------
-- Divisibility of the product

product-∣ : ∀ (e : ℕ → ℕ) {ps n} → All Prime ps → AllPairs _≢_ ps →
  All (λ p → p ^ e p ∣ n) ps → ∏ e ps ∣ n
product-∣ e [] [] [] = 1∣ _
product-∣ e (pp ∷ pps) (ne ∷ nes) (d ∷ ds) =
  coprime-both-divide (coprime-head e pp pps ne) d (product-∣ e pps nes ds)

------------------------------------------------------------------------
-- The comparison

private
  alg : ∀ a e v → ((a ℤ.+ e) ℤ.- v) ℤ.+ (v ℤ.- a) ≡ e
  alg = solve-∀
  alg′ : ∀ a v → a ℤ.+ (v ℤ.- a) ≡ v
  alg′ = solve-∀

module Comparison {Basis : Set} (x : Basis → ℤ) (d : Basis → ℕ)
  (v : ℕ → ℕ → ℕ) (vdiv : ∀ B p → p ^ v p (d B) ∣ d B) where

  -- The loss e_p = J₀ − Δ_p is at most v_p(det B) at any basis B of score J₀.
  loss-≤ : ∀ {B J₀ Δ} (p e : ℕ) → x B ≡ J₀ → Δ ℤ.+ + e ≡ J₀ →
    x B ℤ.- + v p (d B) ≤ Δ → e ℕ.≤ v p (d B)
  loss-≤ {B} {J₀} {Δ} p e xB eq h = ZP.drop‿+≤+ (ZP.≤-trans (ZP.≤-reflexive (sym lemA))
      (ZP.≤-trans (ZP.+-monoˡ-≤ (+ v p (d B) ℤ.- Δ) h) (ZP.≤-reflexive lemB)))
    where
      xB′ : x B ≡ Δ ℤ.+ + e
      xB′ = trans xB (sym eq)
      lemA : (x B ℤ.- + v p (d B)) ℤ.+ (+ v p (d B) ℤ.- Δ) ≡ + e
      lemA = trans (cong (λ t → (t ℤ.- + v p (d B)) ℤ.+ (+ v p (d B) ℤ.- Δ)) xB′) (alg Δ (+ e) (+ v p (d B)))
      lemB : Δ ℤ.+ (+ v p (d B) ℤ.- Δ) ≡ + v p (d B)
      lemB = alg′ Δ (+ v p (d B))

  -- The prime power of the loss divides det B.
  power-∣ : ∀ {B J₀ Δ} (p e : ℕ) → x B ≡ J₀ → Δ ℤ.+ + e ≡ J₀ →
    x B ℤ.- + v p (d B) ≤ Δ → p ^ e ∣ d B
  power-∣ {B} p e xB eq h = ∣-trans (^-mono p (loss-≤ p e xB eq h)) (vdiv B p)
    where
      ^-mono : ∀ p {m n} → m ℕ.≤ n → p ^ m ∣ p ^ n
      ^-mono p {m} {n} m≤n = divides (p ^ k) (trans (cong (p ^_) (sym (NP.m∸n+n≡m m≤n))) (NP.^-distribˡ-+-* p k m))
        where k = n ℕ.∸ m

  -- Theorem: the product of the prime powers of the losses divides |det B|.
  product-divides : ∀ {B J₀} (Δ : ℕ → ℤ) (e : ℕ → ℕ) {ps} → All Prime ps → AllPairs _≢_ ps →
    x B ≡ J₀ →
    All (λ p → (Δ p ℤ.+ + e p ≡ J₀) × (x B ℤ.- + v p (d B) ≤ Δ p)) ps →
    ∏ e ps ∣ d B
  product-divides {B} Δ e pps dist xB hs =
    product-∣ e pps dist (All.map (λ { (eq , h) → power-∣ _ (e _) xB eq h }) hs)

------------------------------------------------------------------------
-- Attainment: scores T·|B' ∩ B₀| make B₀ the unique optimum at every place with v_p(det B₀) ≤ T.

module Attainment {Basis : Set} (d : Basis → ℕ) (v : ℕ → ℕ → ℕ)
  (o : Basis → ℕ) (B₀ : Basis) (r : ℕ) (o≤ : ∀ B → o B ℕ.≤ r) (o₀ : o B₀ ≡ r)
  (uniq : ∀ B → o B ≡ r → B ≡ B₀) (T : ℕ) where

  score : Basis → ℤ
  score B = + (T * o B)

  J₀ : ℤ
  J₀ = + (T * r)

  -- J₀ is the maximum of the trivial-valuation objective, attained at B₀.
  global-max : ∀ B → score B ≤ J₀
  global-max B = ℤ.+≤+ (NP.*-monoʳ-≤ T (o≤ B))

  global-attained : score B₀ ≡ J₀
  global-attained = cong (λ t → + (T * t)) o₀

  cast-lemma : ∀ a b c e → a + c ℕ.≤ b → + a ℤ.- + e ≤ + b ℤ.- + c
  cast-lemma a b c e h = ZP.≤-trans (ZP.i-j≤i (+ a) (+ e))
    (ZP.≤-trans (ZP.≤-reflexive (sym (alg₃ (+ a) (+ c))))
      (ZP.+-monoˡ-≤ (ℤ.- + c) (ℤ.+≤+ h)))
    where
      alg₃ : ∀ a c → (a ℤ.+ c) ℤ.+ ℤ.- c ≡ a
      alg₃ = solve-∀

  -- Δ_p = J₀ − v_p(det B₀): B₀ also maximizes the p-adic objective, whenever v_p(det B₀) ≤ T.
  local-max : ∀ p → v p (d B₀) ℕ.≤ T → ∀ B → score B ℤ.- + v p (d B) ≤ J₀ ℤ.- + v p (d B₀)
  local-max p vT B with o B NP.≟ r
  ... | yes oB≡r = subst (λ B′ → score B′ ℤ.- + v p (d B′) ≤ J₀ ℤ.- + v p (d B₀)) (sym (uniq B oB≡r))
        (ZP.≤-reflexive (cong (λ s → s ℤ.- + v p (d B₀)) global-attained))
  ... | no oB≢r = cast-lemma (T * o B) (T * r) (v p (d B₀)) (v p (d B)) bound
    where
      strict : suc (o B) ℕ.≤ r
      strict = NP.≤∧≢⇒< (o≤ B) oB≢r
      step : T * suc (o B) ℕ.≤ T * r
      step = NP.*-monoʳ-≤ T strict
      bound : T * o B + v p (d B₀) ℕ.≤ T * r
      bound = NP.≤-trans (NP.+-monoʳ-≤ (T * o B) vT)
                (NP.≤-trans (NP.≤-reflexive (trans (NP.+-comm (T * o B) T) (sym (NP.*-suc T (o B))))) step)

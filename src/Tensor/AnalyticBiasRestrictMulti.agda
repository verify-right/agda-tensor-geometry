{-# OPTIONS --safe --without-K #-}
-- Monotonicity of the zero count under restriction, any number of legs (PR-1c for d ≥ 1).
--
-- Source: Lovett, "The analytic rank of tensors and its applications", doi:10.19086/da.8390, Section 2,
-- and the leg-by-leg proof of `Tensor.AnalyticBiasRestrict` (one leg). For Λ = (L₁ ∷ … ∷ L_d) with
-- L_s : m_s × n_s and F : K^{n₁} × … × K^{n_d} → K^w multilinear, the restriction F′ o = act Λ (F o) satisfies
--   Zero F · N(m₁,…,m_d) ≤ Zero F′ · N(n₁,…,n_d)                          (`restrict-zero-multi`)
-- i.e. Zero F / N(n) ≤ Zero F′ / N(m): zero density does not decrease under restriction.
-- Proof, with act (L ∷ Ls) T = headAct L (tailAct Ls T) holding by definition:
--  * tail legs (`tail-step`): Zero F = Σ_x Zero(F contracted with x in leg 1), contraction commutes with
--    `act Ls` (`Tensor.Finite.act-sum`, `act-scale`); apply the induction hypothesis to each slice and sum.
--  * head leg (`head-step`): Zero F = Σ_y Zero(F(·, y)) over the other legs y, each slice a one-leg map
--    (`zero-head`); slicing commutes with restricting leg 1 (`evalT-lin`); apply `restrict-zero` to each slice.
-- Needs a field only through `restrict-zero`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AnalyticBiasRestrictMulti {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_*_; _^_; _≤_)
import Data.Nat.Properties as NP
import Data.Nat.Tactic.RingSolver as RS
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Relation.Nullary using (does)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Sum NP.*-+-semiring using () renaming (*-distribʳ-sum to distribʳℕ)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using () renaming (sum to sumℕ; sum-cong-≋ to sumℕ-cong)
open import Counting.Finite using (Finite; size; to; count; vectors; does-⇔)
open import Counting.FunctionCount using (vectors-size)
open import Counting.CountConvolution using (count-pairs)
open import Counting.CountSlices
open import Tensor.Index using (Shape; Index)
open import Tensor.AnalyticBias isField
open import Tensor.AnalyticBiasRestrict isField inverse nontrivial using (restrict; restrict-zero; N-leg)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix)

private
  Field : CommutativeRing _ _
  Field = record { isCommutativeRing = isField }

open CommutativeRing Field using (*-comm; *-assoc)
open import Matrix.Base (CommutativeRing.semiring Field) using (sum; sum-cong-≋; ∑-comm; *-distribˡ-sum)
open import Tensor.Finite R using (Tensor; Maps; act; tail-at; act-sum; act-scale)
open import Tensor.Finite R using () renaming (_∷_ to _∷ᵐ_; [] to []ᵐ)

------------------------------------------------------------------------
-- Linearity of evaluation in the tensor

swap-scalar : ∀ x c t → x ⊗ (c ⊗ t) ≡ c ⊗ (x ⊗ t)
swap-scalar x c t = trans (sym (*-assoc x c t)) (trans (cong (_⊗ t) (*-comm x c)) (*-assoc c x t))

evalT-lin : ∀ ds {n} (c : Fin n → Fin q) (T : Fin n → Tensor ds) (ys : Vecs ds) →
  evalT (λ is → sum {n} (λ i → c i ⊗ T i is)) ys ≡ sum {n} (λ i → c i ⊗ evalT (T i) ys)
evalT-lin []       c T tt       = refl
evalT-lin (d ∷ ds) {n} c T (x , ys) =
  trans (evalT-cong {ds} swap ys) (evalT-lin ds c (λ i is → sum {d} (λ k → lookup x k ⊗ T i (k , is))) ys)
  where
  swap : ∀ is → sum {d} (λ k → lookup x k ⊗ sum {n} (λ i → c i ⊗ T i (k , is)))
              ≡ sum {n} (λ i → c i ⊗ sum {d} (λ k → lookup x k ⊗ T i (k , is)))
  swap is = trans (sum-cong-≋ {d} (λ k → *-distribˡ-sum {n} (lookup x k) (λ i → c i ⊗ T i (k , is))))
           (trans (∑-comm {d} {n} (λ k i → lookup x k ⊗ (c i ⊗ T i (k , is))))
           (trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {d} (λ k → swap-scalar (lookup x k) (c i) (T i (k , is)))))
                  (sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum {d} (c i) (λ k → lookup x k ⊗ T i (k , is)))))))

-- Equal tables have equal zero counts.
Zero-cong : ∀ {w ds} {F F′ : Map w ds} → (∀ o i → F o i ≡ F′ o i) → Zero F ≡ Zero F′
Zero-cong {ds = ds} {F} {F′} e = count-cong (points ds) (vanishes? F) (vanishes? F′)
  (λ x → does-⇔ (λ van o → trans (sym (evalT-cong (e o) x)) (van o)) (λ van o → trans (evalT-cong (e o) x) (van o))
                (vanishes? F x) (vanishes? F′ x))

N-cons : ∀ d ds → N (d ∷ ds) ≡ q ^ d * N ds
N-cons d ds = cong (_* N ds) (vectors-size q d)

------------------------------------------------------------------------
-- Maps on the tables of a multilinear map

actMap : ∀ {w ms ns} → Maps ms ns → Map w ns → Map w ms
actMap Λ G o = act Λ (G o)

-- Leg 1 only, and all legs but leg 1; act (L ∷ Ls) = headAct L ∘ tailAct Ls by definition.
headAct : ∀ {w m n ds} → Matrix m n → Map w (n ∷ ds) → Map w (m ∷ ds)
headAct {n = n} L G o (j , is) = sum {n} (λ i → L j i ⊗ G o (i , is))

tailAct : ∀ {w n ms ns} → Maps ms ns → Map w (n ∷ ns) → Map w (n ∷ ms)
tailAct Ls G o (i , js) = act Ls (tail-at (G o) i) js

contract : ∀ {w d ds} → Vec (Fin q) d → Map w (d ∷ ds) → Map w ds
contract {d = d} x G o is = sum {d} (λ i → lookup x i ⊗ G o (i , is))

-- The value of F o at (x, y) is that of the contraction of leg 1 with x at y (by definition of evalT).
-- Hence the zero count splits along leg 1:
zero-tail : ∀ {w d ds} (G : Map w (d ∷ ds)) →
  Zero G ≡ sumℕ {size (vectors q d)} (λ i → Zero (contract (to (vectors q d) i) G))
zero-tail {d = d} {ds} G = count-pairs (vectors q d) (points ds) (vanishes? G)

------------------------------------------------------------------------
-- Tail legs

contract-act : ∀ {w n ms ns} (Ls : Maps ms ns) (x : Vec (Fin q) n) (G : Map w (n ∷ ns)) o js →
  contract x (tailAct Ls G) o js ≡ actMap Ls (contract x G) o js
contract-act {n = n} Ls x G o js = sym (trans
  (act-sum Ls {n} (λ k is → lookup x k ⊗ G o (k , is)) js)
  (sum-cong-≋ {n} (λ k → act-scale Ls (lookup x k) (tail-at (G o) k) js)))

tail-step : ∀ {w n ms ns} (Ls : Maps ms ns) →
  (∀ (K : Map w ns) → Zero K * N ms ≤ Zero (actMap Ls K) * N ns) →
  (G : Map w (n ∷ ns)) → Zero G * N ms ≤ Zero (tailAct Ls G) * N ns
tail-step {w} {n} {ms} {ns} Ls ih G = begin
  Zero G * N ms
    ≡⟨ cong (_* N ms) (zero-tail G) ⟩
  sumℕ {X} (λ i → Zero (contract (v i) G)) * N ms
    ≡⟨ distribʳℕ {X} (N ms) (λ i → Zero (contract (v i) G)) ⟩
  sumℕ {X} (λ i → Zero (contract (v i) G) * N ms)
    ≤⟨ sum-mono X (λ i → ih (contract (v i) G)) ⟩
  sumℕ {X} (λ i → Zero (actMap Ls (contract (v i) G)) * N ns)
    ≡⟨ sumℕ-cong {n = X} (λ i → cong (_* N ns) (sym (Zero-cong (contract-act Ls (v i) G)))) ⟩
  sumℕ {X} (λ i → Zero (contract (v i) (tailAct Ls G)) * N ns)
    ≡⟨ sym (distribʳℕ {X} (N ns) (λ i → Zero (contract (v i) (tailAct Ls G)))) ⟩
  sumℕ {X} (λ i → Zero (contract (v i) (tailAct Ls G))) * N ns
    ≡⟨ cong (_* N ns) (sym (zero-tail (tailAct Ls G))) ⟩
  Zero (tailAct Ls G) * N ns ∎
  where
  open NP.≤-Reasoning
  X = size (vectors q n)
  v = to (vectors q n)

------------------------------------------------------------------------
-- Head leg

slice : ∀ {w n ds} → Map w (n ∷ ds) → Vecs ds → Map w (n ∷ [])
slice G ys o (i , tt) = evalT (λ is → G o (i , is)) ys

slice-eval : ∀ {w n ds} (G : Map w (n ∷ ds)) (v : Vec (Fin q) n) ys o →
  evalT (G o) (v , ys) ≡ evalT (slice G ys o) (v , tt)
slice-eval {n = n} G v ys o = evalT-lin _ (lookup v) (λ i is → G o (i , is)) ys

-- count over leg 1 = Zero of the slice
slice-zero : ∀ {w n ds} (G : Map w (n ∷ ds)) (ys : Vecs ds) →
  count (vectors q n) (λ v → vanishes? G (v , ys)) ≡ Zero (slice G ys)
slice-zero {w} {n} {ds} G ys = sym (trans (count-slices (vectors q n) (points []) (vanishes? (slice G ys)))
  (trans (NP.+-identityʳ _) (count-cong (vectors q n) (λ v → vanishes? (slice G ys) (v , tt)) (λ v → vanishes? G (v , ys))
    (λ v → does-⇔ (λ van o → trans (slice-eval G v ys o) (van o)) (λ van o → trans (sym (slice-eval G v ys o)) (van o))
                  (vanishes? (slice G ys) (v , tt)) (vanishes? G (v , ys))))))

zero-head : ∀ {w n ds} (G : Map w (n ∷ ds)) →
  Zero G ≡ sumℕ {size (points ds)} (λ y → Zero (slice G (to (points ds) y)))
zero-head {n = n} {ds} G = trans (count-slices (vectors q n) (points ds) (vanishes? G))
  (sumℕ-cong {n = size (points ds)} (λ y → slice-zero G (to (points ds) y)))

slice-restrict : ∀ {w m n ds} (L : Matrix m n) (G : Map w (n ∷ ds)) ys o i →
  slice (headAct L G) ys o i ≡ restrict L (slice G ys) o i
slice-restrict {n = n} L G ys o (j , tt) = evalT-lin _ (L j) (λ i is → G o (i , is)) ys

head-step : ∀ {w m n ds} (L : Matrix m n) (G : Map w (n ∷ ds)) →
  Zero G * q ^ m ≤ Zero (headAct L G) * q ^ n
head-step {w} {m} {n} {ds} L G = begin
  Zero G * q ^ m
    ≡⟨ cong (_* q ^ m) (zero-head G) ⟩
  sumℕ {Y} (λ y → Zero (slice G (ys y))) * q ^ m
    ≡⟨ distribʳℕ {Y} (q ^ m) (λ y → Zero (slice G (ys y))) ⟩
  sumℕ {Y} (λ y → Zero (slice G (ys y)) * q ^ m)
    ≤⟨ sum-mono Y (λ y → one-leg (slice G (ys y))) ⟩
  sumℕ {Y} (λ y → Zero (restrict L (slice G (ys y))) * q ^ n)
    ≡⟨ sumℕ-cong {n = Y} (λ y → cong (_* q ^ n) (sym (Zero-cong (slice-restrict L G (ys y))))) ⟩
  sumℕ {Y} (λ y → Zero (slice (headAct L G) (ys y)) * q ^ n)
    ≡⟨ sym (distribʳℕ {Y} (q ^ n) (λ y → Zero (slice (headAct L G) (ys y)))) ⟩
  sumℕ {Y} (λ y → Zero (slice (headAct L G) (ys y))) * q ^ n
    ≡⟨ cong (_* q ^ n) (sym (zero-head (headAct L G))) ⟩
  Zero (headAct L G) * q ^ n ∎
  where
  open NP.≤-Reasoning
  Y = size (points ds)
  ys = to (points ds)
  one-leg : ∀ F → Zero F * q ^ m ≤ Zero (restrict L F) * q ^ n
  one-leg F = NP.≤-trans (NP.≤-reflexive (cong (Zero F *_) (sym (N-leg m))))
    (NP.≤-trans (restrict-zero L F) (NP.≤-reflexive (cong (Zero (restrict L F) *_) (N-leg n))))

------------------------------------------------------------------------
-- All legs

restrict-zero-multi : ∀ {w ms ns} (Λ : Maps ms ns) (G : Map w ns) →
  Zero G * N ms ≤ Zero (actMap Λ G) * N ns
restrict-zero-multi []ᵐ G = NP.≤-reflexive (cong (_* 1) (Zero-cong {F = G} {F′ = actMap []ᵐ G} (λ o i → refl)))
restrict-zero-multi {w} {m ∷ ms} {n ∷ ns} (L ∷ᵐ Ls) G = begin
  Zero G * N (m ∷ ms)
    ≡⟨ cong (Zero G *_) (N-cons m ms) ⟩
  Zero G * (q ^ m * N ms)
    ≡⟨ comm₁ (Zero G) (q ^ m) (N ms) ⟩
  (Zero G * N ms) * q ^ m
    ≤⟨ NP.*-monoˡ-≤ (q ^ m) (tail-step Ls (restrict-zero-multi Ls) G) ⟩
  (Zero G′ * N ns) * q ^ m
    ≡⟨ comm₂ (Zero G′) (N ns) (q ^ m) ⟩
  (Zero G′ * q ^ m) * N ns
    ≤⟨ NP.*-monoˡ-≤ (N ns) (head-step L G′) ⟩
  (Zero (headAct L G′) * q ^ n) * N ns
    ≡⟨ NP.*-assoc (Zero (headAct L G′)) (q ^ n) (N ns) ⟩
  Zero (headAct L G′) * (q ^ n * N ns)
    ≡⟨ cong₂ _*_ (Zero-cong {F = headAct L G′} {F′ = actMap (L ∷ᵐ Ls) G} (λ o i → refl)) (sym (N-cons n ns)) ⟩
  Zero (actMap (L ∷ᵐ Ls) G) * N (n ∷ ns) ∎
  where
  open NP.≤-Reasoning
  open import Relation.Binary.PropositionalEquality using (cong₂)
  G′ = tailAct Ls G
  comm₁ : ∀ a c b → a * (c * b) ≡ (a * b) * c
  comm₁ = RS.solve-∀
  comm₂ : ∀ a b c → (a * b) * c ≡ (a * c) * b
  comm₂ = RS.solve-∀

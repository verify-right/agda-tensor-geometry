{-# OPTIONS --safe --without-K #-}
-- Leaf step of the polynomial certificate, as ring algebra in `Algebra.PolyCertCone`.
--
-- On a cell of width h with lower corner t, the cone contains xᵢ − t and t + h − xᵢ.
-- The box contributes the upper rows M − xᵢ for a natural M ≥ 1 (the lower rows xᵢ − 1
-- are the hypothesis of `PolyCertCone.tele`, used for a constant row).
--
-- One variable, then a product.  A factor is a variable or a natural k ≤ M.  For a product W
-- of n such factors the upper-row telescope puts Mⁿ − W in the cone.  Both signs of one
-- replacement then lie in the cone:
--   h · Mⁿ − (xᵢ − t) · W
--     = h · (Mⁿ − W) + (t + h − xᵢ) · W,
--   h · Mⁿ + (xᵢ − t) · W.
-- The length-1 case is `factor-one-var` (W a single variable).
--
-- For the monomial xᵈ the same replacement, inductively, puts
--   tᵈ + h · d · M^(d∸1) − xᵈ
-- in the cone, and the opposite sign xᵈ − tᵈ + h · d · M^(d∸1).  Adding the row, if that
-- constant is −(w+1), yields a `Ref`.  M = 1 and the constant row (L = 0) are instances.
-- A positive natural multiplier preserves a refutation.  There is no division.
--
-- A signed univariate sum is the same fact summed over terms (`signed-sum-gap`).
-- The multivariate sum Σ cₑ x^e is the same induction on a term list once each monomial
-- is a product of variables.  `Algebra.PolyCertSyntax` evaluates natural polynomials in a
-- semiring and does not supply a signed monomial as a ring element, so that sum is not
-- formalized here.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (Leaf construction; integer form).
module Algebra.PolyCertLeaf where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast; pow)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Algebra.PolyCertCone using (Cone; Nn; Ref; tele; zero-cone; nn-nat; nn-var; nn-mul; nn-resp; add; mulN; resp; one)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality.Core as P using (_≡_)
private
  module ℕL where
    open import Data.Nat.Base using (_+_; _*_; _^_; _∸_; _≤_)
    open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong)
    open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
    open ℕP using (
      +-assoc; +-comm; +-identityʳ; +-suc;
      *-assoc; *-comm; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ;
      *-distribˡ-+; *-distribʳ-+; m∸n+n≡m)
    open ≡-Reasoning

    n+1≡suc : ∀ n → n + 1 ≡ suc n
    n+1≡suc n = trans (+-suc n 0) (cong suc (+-identityʳ n))

    h*suc : ∀ h n → h * suc n ≡ h * n + h
    h*suc h n = begin
      h * suc n        ≡⟨ cong (h *_) (sym (n+1≡suc n)) ⟩
      h * (n + 1)      ≡⟨ *-distribˡ-+ h n 1 ⟩
      h * n + h * 1    ≡⟨ cong (h * n +_) (*-identityʳ h) ⟩
      h * n + h        ∎

    distrib-suc : ∀ h n p → (h * suc n) * p ≡ (h * n) * p + h * p
    distrib-suc h n p = begin
      (h * suc n) * p    ≡⟨ cong (_* p) (h*suc h n) ⟩
      (h * n + h) * p    ≡⟨ *-distribʳ-+ p (h * n) h ⟩
      (h * n) * p + h * p ∎

    -- (h·n)·Mⁿ = M·((h·n)·M^(n∸1)), including n = 0 where both sides are 0.
    core : ∀ h n M → (h * n) * (M ^ n) ≡ M * ((h * n) * (M ^ (n ∸ 1)))
    core h zero M = begin
      (h * 0) * (M ^ 0)           ≡⟨ cong (_* (M ^ 0)) (*-zeroʳ h) ⟩
      0 * (M ^ 0)                 ≡⟨ *-zeroˡ (M ^ 0) ⟩
      0                           ≡⟨ sym (*-zeroʳ M) ⟩
      M * 0                       ≡⟨ cong (M *_) (sym (*-zeroˡ (M ^ 0))) ⟩
      M * (0 * (M ^ 0))           ≡⟨ cong (λ z → M * (z * (M ^ 0))) (sym (*-zeroʳ h)) ⟩
      M * ((h * 0) * (M ^ 0))     ∎
    core h (suc n) M = begin
      (h * suc n) * (M ^ suc n)         ≡⟨ sym (*-assoc (h * suc n) M (M ^ n)) ⟩
      ((h * suc n) * M) * (M ^ n)       ≡⟨ cong (_* (M ^ n)) (*-comm (h * suc n) M) ⟩
      (M * (h * suc n)) * (M ^ n)       ≡⟨ *-assoc M (h * suc n) (M ^ n) ⟩
      M * ((h * suc n) * (M ^ n))       ∎

    -- h·(n+1)·Mⁿ = t·(h·n·M^(n∸1)) + (M∸t)·(h·n·M^(n∸1)) + h·Mⁿ, when t ≤ M.
    lip-step : ∀ h t M n → t ≤ M →
      (h * suc n) * (M ^ n) ≡
        ((t * ((h * n) * (M ^ (n ∸ 1)))) +
         ((M ∸ t) * ((h * n) * (M ^ (n ∸ 1))))) +
        (h * (M ^ n))
    lip-step h t M n t≤M = begin
      (h * suc n) * (M ^ n)
        ≡⟨ distrib-suc h n (M ^ n) ⟩
      (h * n) * (M ^ n) + h * (M ^ n)
        ≡⟨ cong (_+ (h * (M ^ n))) (core h n M) ⟩
      M * q + h * (M ^ n)
        ≡⟨ cong (λ z → z * q + h * (M ^ n))
             (sym (trans (+-comm t (M ∸ t)) (m∸n+n≡m t≤M))) ⟩
      (t + (M ∸ t)) * q + h * (M ^ n)
        ≡⟨ cong (_+ (h * (M ^ n))) (*-distribʳ-+ q t (M ∸ t)) ⟩
      (t * q + (M ∸ t) * q) + h * (M ^ n) ∎
      where q = (h * n) * (M ^ (n ∸ 1))

    1^n≡1 : ∀ n → 1 ^ n ≡ 1
    1^n≡1 zero = refl
    1^n≡1 (suc n) = trans (*-identityˡ (1 ^ n)) (1^n≡1 n)

    -- At M = 1 the Lipschitz coefficient collapses to h·d.
    L-one : ∀ h d → (h * d) * (1 ^ (d ∸ 1)) ≡ h * d
    L-one h d = trans (cong ((h * d) *_) (1^n≡1 (d ∸ 1))) (*-identityʳ (h * d))

    -- c·((h·d)·p) = h·((c·d)·p), so a coefficient scales the monomial bound.
    scale-L : ∀ c h d p → c * ((h * d) * p) ≡ h * ((c * d) * p)
    scale-L c h d p = begin
      c * ((h * d) * p)    ≡⟨ sym (*-assoc c (h * d) p) ⟩
      (c * (h * d)) * p    ≡⟨ cong (_* p) (sym (*-assoc c h d)) ⟩
      ((c * h) * d) * p    ≡⟨ cong (λ z → (z * d) * p) (*-comm c h) ⟩
      ((h * c) * d) * p    ≡⟨ cong (_* p) (*-assoc h c d) ⟩
      (h * (c * d)) * p    ≡⟨ *-assoc h (c * d) p ⟩
      h * ((c * d) * p)    ∎

    -- suc k · suc w = suc (k + w · suc k).  The scaled refutation index.
    *-suc-suc : ∀ k w → suc k * suc w ≡ suc (k + w * suc k)
    *-suc-suc k w = begin
      suc k * suc w              ≡⟨ cong (suc k *_) (sym (n+1≡suc w)) ⟩
      suc k * (w + 1)            ≡⟨ *-distribˡ-+ (suc k) w 1 ⟩
      suc k * w + suc k * 1      ≡⟨ cong (suc k * w +_) (*-identityʳ (suc k)) ⟩
      suc k * w + suc k          ≡⟨ cong (suc k * w +_) (sym (n+1≡suc k)) ⟩
      suc k * w + (k + 1)        ≡⟨ sym (+-assoc (suc k * w) k 1) ⟩
      (suc k * w + k) + 1        ≡⟨ cong (_+ 1) (+-comm (suc k * w) k) ⟩
      (k + suc k * w) + 1        ≡⟨ cong (λ z → (k + z) + 1) (*-comm (suc k) w) ⟩
      (k + w * suc k) + 1        ≡⟨ +-comm (k + w * suc k) 1 ⟩
      1 + (k + w * suc k)        ∎

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set}
         (xv : I → CommutativeRing.Carrier K) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (
    -‿distribʳ-*; -‿anti-homo-+; -‿involutive; x[y-z]≈xy-xz; [y-z]x≈yx-zx)
  open import Relation.Binary.Reasoning.Setoid setoid
  private
    nat = natCast commutativeSemiring
    pw = pow commutativeSemiring
    CS = commutativeSemiring

  ≡⇒≈ : ∀ {a b : Carrier} → a ≡ b → a ≈ b
  ≡⇒≈ P.refl = refl

  -- (a − b) + (b − c) ≈ a − c
  cancel-+ : ∀ a b c → (a - b) + (b - c) ≈ a - c
  cancel-+ a b c = begin
    (a + - b) + (b + - c)  ≈⟨ +-assoc a (- b) (b + - c) ⟩
    a + (- b + (b + - c))  ≈⟨ +-congˡ (sym (+-assoc (- b) b (- c))) ⟩
    a + ((- b + b) + - c)  ≈⟨ +-congˡ (+-congʳ (-‿inverseˡ b)) ⟩
    a + (0# + - c)         ≈⟨ +-congˡ (+-identityˡ (- c)) ⟩
    a - c                  ∎

  -- a − (d − c) ≈ (a + c) − d
  sub-comm : ∀ a c d → a - (d - c) ≈ (a + c) - d
  sub-comm a c d = begin
    a - (d - c)          ≈⟨ +-congˡ (-‿anti-homo-+ d (- c)) ⟩
    a + (- (- c) + - d)  ≈⟨ +-congˡ (+-congʳ (-‿involutive c)) ⟩
    a + (c + - d)        ≈⟨ sym (+-assoc a c (- d)) ⟩
    (a + c) - d          ∎

  -- (a − b) + ((c + b) − d) ≈ a − (d − c)
  slide : ∀ a b c d → (a - b) + ((c + b) - d) ≈ a - (d - c)
  slide a b c d = begin
    (a - b) + ((c + b) - d)   ≈⟨ +-assoc a (- b) ((c + b) - d) ⟩
    a + (- b + ((c + b) - d)) ≈⟨ +-congˡ (sym (+-assoc (- b) (c + b) (- d))) ⟩
    a + ((- b + (c + b)) - d) ≈⟨ +-congˡ (+-congʳ (sym (+-assoc (- b) c b))) ⟩
    a + (((- b + c) + b) - d) ≈⟨ +-congˡ (+-congʳ (+-congʳ (+-comm (- b) c))) ⟩
    a + (((c - b) + b) - d)   ≈⟨ +-congˡ (+-congʳ (+-assoc c (- b) b)) ⟩
    a + ((c + (- b + b)) - d) ≈⟨ +-congˡ (+-congʳ (+-congˡ (-‿inverseˡ b))) ⟩
    a + ((c + 0#) - d)        ≈⟨ +-congˡ (+-congʳ (+-identityʳ c)) ⟩
    a + (c - d)               ≈⟨ sym (+-assoc a c (- d)) ⟩
    (a + c) - d               ≈⟨ sym (sub-comm a c d) ⟩
    a - (d - c)               ∎

  -- (z − e) + s ≈ (z + s) − e
  move-s : ∀ z e s → (z - e) + s ≈ (z + s) - e
  move-s z e s = begin
    (z + - e) + s  ≈⟨ +-assoc z (- e) s ⟩
    z + (- e + s)  ≈⟨ +-congˡ (+-comm (- e) s) ⟩
    z + (s + - e)  ≈⟨ sym (+-assoc z s (- e)) ⟩
    (z + s) - e    ∎

  -- b + (z + −b) ≈ z
  spin : ∀ b z → b + (z + - b) ≈ z
  spin b z = begin
    b + (z + - b)  ≈⟨ +-congˡ (+-comm z (- b)) ⟩
    b + (- b + z)  ≈⟨ sym (+-assoc b (- b) z) ⟩
    (b - b) + z    ≈⟨ +-congʳ (-‿inverseʳ b) ⟩
    0# + z         ≈⟨ +-identityˡ z ⟩
    z              ∎

  -- One positive monomial step, before the natural-coefficient cast.
  pos-eval : ∀ T hn s H P Tn X Xn →
    (T * ((Tn + hn) - Xn) + (H * P - (X - T) * Xn)) + s ≈
    (T * Tn + ((T * hn + s) + H * P)) - (X * Xn)
  pos-eval T hn s H P Tn X Xn = begin
    (T * ((Tn + hn) - Xn) + (H * P - (X - T) * Xn)) + s
      ≈⟨ +-congʳ (+-cong (term Tn hn Xn) (gap Xn)) ⟩
    (((u + v) - b) + ((p + b) - e)) + s
      ≈⟨ +-congʳ (slide (u + v) b p e) ⟩
    ((u + v) - (e - p)) + s
      ≈⟨ +-congʳ (sub-comm (u + v) p e) ⟩
    (((u + v) + p) - e) + s
      ≈⟨ move-s ((u + v) + p) e s ⟩
    (((u + v) + p) + s) - e
      ≈⟨ +-congʳ (reassoc u v p s) ⟩
    (u + ((v + s) + p)) - e ∎
    where
    u = T * Tn
    v = T * hn
    b = T * Xn
    e = X * Xn
    p = H * P
    term : ∀ Tn hn Xn → T * ((Tn + hn) - Xn) ≈ (T * Tn + T * hn) - T * Xn
    term Tn hn Xn = trans (x[y-z]≈xy-xz T (Tn + hn) Xn) (+-congʳ (distribˡ T Tn hn))
    gap : ∀ Xn → H * P - (X - T) * Xn ≈ (H * P + T * Xn) - X * Xn
    gap Xn = trans (+-congˡ (-‿cong ([y-z]x≈yx-zx Xn X T))) (sub-comm (H * P) (T * Xn) (X * Xn))
    reassoc : ∀ u v p s → ((u + v) + p) + s ≈ u + ((v + s) + p)
    reassoc u v p s = begin
      ((u + v) + p) + s  ≈⟨ +-assoc (u + v) p s ⟩
      (u + v) + (p + s)  ≈⟨ +-congˡ (+-comm p s) ⟩
      (u + v) + (s + p)  ≈⟨ sym (+-assoc (u + v) s p) ⟩
      ((u + v) + s) + p  ≈⟨ +-congʳ (+-assoc u v s) ⟩
      (u + (v + s)) + p  ≈⟨ +-assoc u (v + s) p ⟩
      u + ((v + s) + p)  ∎

  -- The opposite sign.
  neg-eval : ∀ T hn s H P Tn X Xn →
    (T * ((Xn - Tn) + hn) + (H * P + (X - T) * Xn)) + s ≈
    (X * Xn - T * Tn) + ((T * hn + s) + H * P)
  neg-eval T hn s H P Tn X Xn = begin
    (T * ((Xn - Tn) + hn) + (H * P + (X - T) * Xn)) + s
      ≈⟨ +-congʳ (+-cong (term Xn Tn hn) (gap Xn)) ⟩
    (((b - u) + v) + (p + (e - b))) + s
      ≈⟨ +-congʳ (core b u v p e) ⟩
    ((e - u) + (v + p)) + s
      ≈⟨ +-assoc (e - u) (v + p) s ⟩
    (e - u) + ((v + p) + s)
      ≈⟨ +-congˡ (bump v p s) ⟩
    (e - u) + ((v + s) + p) ∎
    where
    u = T * Tn
    v = T * hn
    b = T * Xn
    e = X * Xn
    p = H * P
    term : ∀ Xn Tn hn → T * ((Xn - Tn) + hn) ≈ (T * Xn - T * Tn) + T * hn
    term Xn Tn hn = trans (distribˡ T (Xn - Tn) hn) (+-congʳ (x[y-z]≈xy-xz T Xn Tn))
    gap : ∀ Xn → H * P + (X - T) * Xn ≈ H * P + (X * Xn - T * Xn)
    gap Xn = +-congˡ ([y-z]x≈yx-zx Xn X T)
    core : ∀ b u v P e → ((b - u) + v) + (P + (e - b)) ≈ (e - u) + (v + P)
    core b u v P e = begin
      ((b - u) + v) + (P + (e - b))
        ≈⟨ +-assoc (b - u) v (P + (e - b)) ⟩
      (b - u) + (v + (P + (e - b)))
        ≈⟨ +-assoc b (- u) (v + (P + (e - b))) ⟩
      b + (- u + (v + (P + (e - b))))
        ≈⟨ +-congˡ (+-congˡ (+-congˡ (sym (+-assoc P e (- b))))) ⟩
      b + (- u + (v + ((P + e) + - b)))
        ≈⟨ +-congˡ (+-congˡ (sym (+-assoc v (P + e) (- b)))) ⟩
      b + (- u + ((v + (P + e)) + - b))
        ≈⟨ +-congˡ (sym (+-assoc (- u) (v + (P + e)) (- b))) ⟩
      b + ((- u + (v + (P + e))) + - b)
        ≈⟨ spin b (- u + (v + (P + e))) ⟩
      - u + (v + (P + e))
        ≈⟨ +-congˡ (+-congˡ (+-comm P e)) ⟩
      - u + (v + (e + P))
        ≈⟨ +-congˡ (sym (+-assoc v e P)) ⟩
      - u + ((v + e) + P)
        ≈⟨ +-congˡ (+-congʳ (+-comm v e)) ⟩
      - u + ((e + v) + P)
        ≈⟨ +-congˡ (+-assoc e v P) ⟩
      - u + (e + (v + P))
        ≈⟨ sym (+-assoc (- u) e (v + P)) ⟩
      (- u + e) + (v + P)
        ≈⟨ +-congʳ (+-comm (- u) e) ⟩
      (e - u) + (v + P) ∎
    bump : ∀ v P s → (v + P) + s ≈ (v + s) + P
    bump v P s = begin
      (v + P) + s  ≈⟨ +-assoc v P s ⟩
      v + (P + s)  ≈⟨ +-congˡ (+-comm P s) ⟩
      v + (s + P)  ≈⟨ sym (+-assoc v s P) ⟩
      (v + s) + P  ∎

  nat-in : ∀ {Γ} k → Cone K xv Γ (nat k)
  nat-in {Γ} k = resp (*-identityʳ (nat k)) (mulN (nn-nat k) one)

  -- L = 0.  A constant row needs no width: the lower-row telescope gives nat k − nat k.
  constant-gap : ∀ {Γ} (low : ∀ i → Cone K xv Γ (xv i - 1#)) k →
                 Cone K xv Γ (nat k - nat k)
  constant-gap low k = tele K xv low (nn-nat k)

  add-row : ∀ {Γ g C} → Cone K xv Γ (C - g) → Cone K xv Γ g → Cone K xv Γ C
  add-row {g = g} {C = C} gap rowg = resp (cancel g C) (add gap rowg)
    where
    cancel : ∀ g C → (C - g) + g ≈ C
    cancel g C = begin
      (C + (- g)) + g  ≈⟨ +-assoc C (- g) g ⟩
      C + ((- g) + g)  ≈⟨ +-congˡ (-‿inverseˡ g) ⟩
      C + 0#           ≈⟨ +-identityʳ C ⟩
      C                ∎

  -- If g(t) + h·L − g is in the cone and that constant is −(w+1), adding the row
  -- leaves the negative constant.  The constant stays −(w+1); it is not scaled to −1.
  cell-ref : ∀ {Γ g C w} → Cone K xv Γ (C - g) → Cone K xv Γ g →
             C ≈ - nat (suc w) → Ref K xv Γ
  cell-ref {w = w} gap rowg eq = w , resp eq (add-row gap rowg)

  -- A constant row equal to −(w+1) is already a refutation (the L = 0 case of `cell-ref`).
  constant-row-ref : ∀ {Γ g w} → Cone K xv Γ g → g ≈ - nat (suc w) → Ref K xv Γ
  constant-row-ref {g = g} {w = w} c eq =
    cell-ref {C = - nat (suc w)} {w = w} (resp (sym (diff-zero eq)) (zero-cone K xv)) c
      (refl {x = - nat (suc w)})
    where
    diff-zero : g ≈ - nat (suc w) → ((- nat (suc w)) - g) ≈ 0#
    diff-zero e = begin
      - nat (suc w) + (- g)                  ≈⟨ +-congˡ (-‿cong e) ⟩
      - nat (suc w) + (- (- nat (suc w)))    ≈⟨ +-congˡ (-‿involutive (nat (suc w))) ⟩
      - nat (suc w) + nat (suc w)            ≈⟨ -‿inverseˡ (nat (suc w)) ⟩
      0#                                     ∎

  -- Multiplication by a positive natural.  No division: the new constant is still −(w′+1).
  scale-ref : ∀ {Γ} k {w} → Cone K xv Γ (- nat (suc w)) → Ref K xv Γ
  scale-ref {Γ} k {w} c =
    (k ℕ.+ w ℕ.* suc k) , resp scale-eq (mulN (nn-nat (suc k)) c)
    where
    scale-eq : nat (suc k) * (- nat (suc w)) ≈ - nat (suc (k ℕ.+ w ℕ.* suc k))
    scale-eq = begin
      nat (suc k) * (- nat (suc w))
        ≈⟨ sym (-‿distribʳ-* (nat (suc k)) (nat (suc w))) ⟩
      - (nat (suc k) * nat (suc w))
        ≈⟨ -‿cong (sym (natCast-* CS (suc k) (suc w))) ⟩
      - nat (suc k ℕ.* suc w)
        ≈⟨ -‿cong (≡⇒≈ (P.cong nat (ℕL.*-suc-suc k w))) ⟩
      - nat (suc (k ℕ.+ w ℕ.* suc k)) ∎

  module _ {Γ : Carrier → Set (c ⊔ ℓ)} (M : ℕ)
           (upper : ∀ i → Cone K xv Γ (nat M - xv i)) where

    ConeΓ : Carrier → Set (c ⊔ ℓ)
    ConeΓ = Cone K xv Γ

    -- One factor: a variable, using its upper row, or a natural k ≤ M.
    data Fac : Carrier → Set (c ⊔ ℓ) where
      fac-var : ∀ i → ConeΓ (nat M - xv i) → Fac (xv i)
      fac-nat : ∀ k → k ℕ.≤ M → Fac (nat k)

    -- nat M − nat k ≈ nat (M ∸ k) when k ≤ M, so the natural gap is a constant in the cone.
    nat-sub : ∀ k → k ℕ.≤ M → (nat M - nat k) ≈ nat (M ℕ.∸ k)
    nat-sub k k≤M = begin
      nat M - nat k
        ≈⟨ +-congʳ (≡⇒≈ (P.cong nat (P.sym (ℕP.m∸n+n≡m k≤M)))) ⟩
      nat ((M ℕ.∸ k) ℕ.+ k) - nat k
        ≈⟨ +-congʳ (natCast-+ CS (M ℕ.∸ k) k) ⟩
      (nat (M ℕ.∸ k) + nat k) - nat k
        ≈⟨ cancel (nat (M ℕ.∸ k)) (nat k) ⟩
      nat (M ℕ.∸ k) ∎
      where
      cancel : ∀ a b → (a + b) - b ≈ a
      cancel a b = begin
        (a + b) + (- b)  ≈⟨ +-assoc a b (- b) ⟩
        a + (b - b)      ≈⟨ +-congˡ (-‿inverseʳ b) ⟩
        a + 0#           ≈⟨ +-identityʳ a ⟩
        a                ∎

    fac-gap : ∀ {F} → Fac F → ConeΓ (nat M - F)
    fac-gap (fac-var i u) = u
    fac-gap (fac-nat k k≤M) = resp (sym (nat-sub k k≤M)) (nat-in (M ℕ.∸ k))

    fac-nn : ∀ {F} → Fac F → Σ ℕ (λ a → Nn K xv F a)
    fac-nn (fac-var i _) = 1 , nn-var i
    fac-nn (fac-nat k _) = k , nn-nat k

    -- A product of n factors.  The empty product is 1, of length 0.
    data Prod : Carrier → ℕ → Set (c ⊔ ℓ) where
      pr-one : Prod 1# 0
      pr-fac : ∀ {F W n} → Fac F → Prod W n → Prod (F * W) (suc n)

    prod-nn : ∀ {W n} → Prod W n → Σ ℕ (λ a → Nn K xv W a)
    prod-nn pr-one = 1 , nn-resp (+-identityʳ 1#) (nn-nat 1)
    prod-nn (pr-fac f p) = prod-step (fac-nn f) (prod-nn p)
      where
      prod-step : ∀ {F W} → Σ ℕ (λ a → Nn K xv F a) → Σ ℕ (λ b → Nn K xv W b) →
                  Σ ℕ (λ c → Nn K xv (F * W) c)
      prod-step (a , nF) (b , nW) = a ℕ.* b , nn-mul nF nW

    -- Multiply a cone element on the left by the carrier of an Nn witness.
    left-mul : ∀ {W q} → Σ ℕ (λ a → Nn K xv W a) → ConeΓ q → ConeΓ (W * q)
    left-mul (_ , nW) c = mulN nW c

    -- Upper-row telescope: Mⁿ − W is in the cone.
    upper-gap : ∀ {W n} → Prod W n → ConeΓ (nat (M ℕ.^ n) - W)
    upper-gap pr-one = resp (sym nat1-sub) (zero-cone K xv)
      where
      nat1-sub : (nat 1 - 1#) ≈ 0#
      nat1-sub = begin
        nat 1 - 1#  ≈⟨ +-congʳ (+-identityʳ 1#) ⟩
        1# - 1#     ≈⟨ -‿inverseʳ 1# ⟩
        0#          ∎
    upper-gap (pr-fac {F} {W} {n} f p) =
      resp (step-eq W F) (add (mulN (nn-nat M) (upper-gap p)) (left-mul (prod-nn p) (fac-gap f)))
      where
      step-eq : ∀ W′ F′ →
        (nat M * (nat (M ℕ.^ n) - W′) + W′ * (nat M - F′)) ≈ (nat (M ℕ.^ suc n) - (F′ * W′))
      step-eq W′ F′ = begin
        m * (A - W′) + W′ * (m - F′)
          ≈⟨ +-cong (x[y-z]≈xy-xz m A W′) (right W′ F′) ⟩
        (m * A - m * W′) + (m * W′ - F′ * W′)
          ≈⟨ cancel-+ (m * A) (m * W′) (F′ * W′) ⟩
        m * A - F′ * W′
          ≈⟨ +-congʳ (sym (natCast-* CS M (M ℕ.^ n))) ⟩
        nat (M ℕ.^ suc n) - F′ * W′ ∎
        where
        m = nat M
        A = nat (M ℕ.^ n)
        right : ∀ W′ F′ → W′ * (m - F′) ≈ m * W′ - F′ * W′
        right W′ F′ = trans (*-comm W′ (m - F′)) ([y-z]x≈yx-zx W′ m F′)

    -- xⁿ as a product of n copies of the variable.
    var-prod : ∀ i n → Prod (pw (xv i) n) n
    var-prod i zero = pr-one
    var-prod i (suc n) = pr-fac (fac-var i (upper i)) (var-prod i n)

    -- M = 1: the upper telescope is 1 − xᵢᵈ.
    m-one-gap : ∀ i d → M ≡ 1 → ConeΓ (nat 1 - pw (xv i) d)
    m-one-gap i d eq =
      resp (+-congʳ (≡⇒≈ (P.cong nat (P.trans (P.cong (λ m → m ℕ.^ d) eq) (ℕL.1^n≡1 d)))))
           (upper-gap (var-prod i d))

    -- h·Mⁿ − (x − t)·W = h·(Mⁿ − W) + (t + h − x)·W.
    factor-eq : ∀ H P W T X S → S ≈ (T + H) →
      (H * (P - W) + (S - X) * W) ≈ (H * P - (X - T) * W)
    factor-eq H P W T X S S≈ = begin
      H * (P - W) + (S - X) * W
        ≈⟨ +-congˡ (*-congʳ (+-congʳ S≈)) ⟩
      H * (P - W) + ((T + H) - X) * W
        ≈⟨ +-cong (x[y-z]≈xy-xz H P W) ([y-z]x≈yx-zx W (T + H) X) ⟩
      (H * P - H * W) + ((T + H) * W - X * W)
        ≈⟨ +-congˡ (+-congʳ (distribʳ W T H)) ⟩
      (H * P - H * W) + ((T * W + H * W) - X * W)
        ≈⟨ slide (H * P) (H * W) (T * W) (X * W) ⟩
      H * P - (X * W - T * W)
        ≈⟨ +-congˡ (-‿cong (sym ([y-z]x≈yx-zx W X T))) ⟩
      H * P - (X - T) * W ∎

    -- One replacement.  W is a product of n factors, each a variable or a natural ≤ M.
    factor⁺ : ∀ {W n} i t h → ConeΓ (nat (t ℕ.+ h) - xv i) → Prod W n →
              ConeΓ (nat h * nat (M ℕ.^ n) - (xv i - nat t) * W)
    factor⁺ {W} {n} i t h hi p =
      resp (factor-eq (nat h) (nat (M ℕ.^ n)) W (nat t) (xv i) (nat (t ℕ.+ h))
              (natCast-+ CS t h))
           (add (mulN (nn-nat h) (upper-gap p))
                (resp (*-comm W (nat (t ℕ.+ h) - xv i)) (left-mul (prod-nn p) hi)))

    -- The other sign: add the nonnegative constant h·Mⁿ to (x − t)·W.
    factor⁻ : ∀ {W n} i t h → ConeΓ (xv i - nat t) → Prod W n →
              ConeΓ (nat h * nat (M ℕ.^ n) + (xv i - nat t) * W)
    factor⁻ {W} {n} i t h lo p =
      add (mulN (nn-nat h) (nat-in (M ℕ.^ n)))
          (resp (*-comm W (xv i - nat t)) (left-mul (prod-nn p) lo))

    -- Length 1: W is one variable.  M¹ = M, and xⱼ · 1 = xⱼ.
    one-shrink⁺ : ∀ h i t W →
      (nat h * nat (M ℕ.^ 1) - (xv i - nat t) * (W * 1#)) ≈
      (nat h * nat M - (xv i - nat t) * W)
    one-shrink⁺ h i t W =
      +-cong (*-congˡ (≡⇒≈ (P.cong nat (ℕP.*-identityʳ M))))
             (-‿cong (*-congˡ (*-identityʳ W)))

    one-shrink⁻ : ∀ h i t W →
      (nat h * nat (M ℕ.^ 1) + (xv i - nat t) * (W * 1#)) ≈
      (nat h * nat M + (xv i - nat t) * W)
    one-shrink⁻ h i t W =
      +-cong (*-congˡ (≡⇒≈ (P.cong nat (ℕP.*-identityʳ M))))
             (*-congˡ (*-identityʳ W))

    -- Stated for one variable first: W = xⱼ, so the power is M¹.
    factor-one-var : ∀ i j t h →
      ConeΓ (nat (t ℕ.+ h) - xv i) → ConeΓ (nat M - xv j) →
      ConeΓ (nat h * nat M - (xv i - nat t) * xv j)
    factor-one-var i j t h hi uj =
      resp (one-shrink⁺ h i t (xv j))
           (factor⁺ i t h hi (pr-fac (fac-var j uj) pr-one))

    factor-one-var⁻ : ∀ i j t h →
      ConeΓ (xv i - nat t) → ConeΓ (nat M - xv j) →
      ConeΓ (nat h * nat M + (xv i - nat t) * xv j)
    factor-one-var⁻ i j t h lo uj =
      resp (one-shrink⁻ h i t (xv j))
           (factor⁻ i t h lo (pr-fac (fac-var j uj) pr-one))

    qOf : ℕ → ℕ → ℕ
    qOf h n = (h ℕ.* n) ℕ.* (M ℕ.^ (n ℕ.∸ 1))

    -- Coefficient of the inductive slack: t·q + (M∸t)·q + h·Mⁿ = h·(n+1)·Mⁿ.
    coeff-eq : ∀ t h n → t ℕ.≤ M →
      (nat t * nat (qOf h n) + nat ((M ℕ.∸ t) ℕ.* qOf h n)) + nat h * nat (M ℕ.^ n)
      ≈ nat ((h ℕ.* suc n) ℕ.* (M ℕ.^ n))
    coeff-eq t h n t≤M = begin
      (nat t * nat q + nat ((M ℕ.∸ t) ℕ.* q)) + nat h * nat (M ℕ.^ n)
        ≈⟨ +-cong (+-congʳ (sym (natCast-* CS t q)))
                  (sym (natCast-* CS h (M ℕ.^ n))) ⟩
      (nat (t ℕ.* q) + nat ((M ℕ.∸ t) ℕ.* q)) + nat (h ℕ.* (M ℕ.^ n))
        ≈⟨ +-congʳ (sym (natCast-+ CS (t ℕ.* q) ((M ℕ.∸ t) ℕ.* q))) ⟩
      nat (t ℕ.* q ℕ.+ (M ℕ.∸ t) ℕ.* q) + nat (h ℕ.* (M ℕ.^ n))
        ≈⟨ sym (natCast-+ CS (t ℕ.* q ℕ.+ (M ℕ.∸ t) ℕ.* q) (h ℕ.* (M ℕ.^ n))) ⟩
      nat ((t ℕ.* q ℕ.+ (M ℕ.∸ t) ℕ.* q) ℕ.+ h ℕ.* (M ℕ.^ n))
        ≈⟨ ≡⇒≈ (P.cong nat (P.sym (ℕL.lip-step h t M n t≤M))) ⟩
      nat ((h ℕ.* suc n) ℕ.* (M ℕ.^ n)) ∎
      where q = qOf h n

    -- tᵈ + h·d·M^(d∸1) − xᵈ, and the opposite sign.
    monomial-gap : ∀ i t h d → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ (nat (t ℕ.^ d) + nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))) - pw (xv i) d)
    monomial-neg-gap : ∀ i t h d → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ ((pw (xv i) d - nat (t ℕ.^ d)) + nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))))

    monomial-gap i t h zero _ _ _ = resp (sym pos-base) (zero-cone K xv)
      where
      z = (h ℕ.* 0) ℕ.* (M ℕ.^ 0)
      z≡0 : z ≡ 0
      z≡0 = P.trans (P.cong (λ z → z ℕ.* (M ℕ.^ 0)) (ℕP.*-zeroʳ h)) (ℕP.*-zeroˡ (M ℕ.^ 0))
      pos-base : (nat 1 + nat z - 1#) ≈ 0#
      pos-base = begin
        (nat 1 + nat z) - 1#   ≈⟨ +-congʳ (+-congˡ (≡⇒≈ (P.cong nat z≡0))) ⟩
        (nat 1 + nat 0) - 1#   ≈⟨ +-congʳ (+-identityʳ (nat 1)) ⟩
        nat 1 - 1#             ≈⟨ +-congʳ (+-identityʳ 1#) ⟩
        1# - 1#                ≈⟨ -‿inverseʳ 1# ⟩
        0#                     ∎
    monomial-gap i t h (suc n) t≤ lo hi =
      resp pos-finish (add (add (mulN (nn-nat t) ih) fpos) (nat-in slack))
      where
      q = qOf h n
      slack = (M ℕ.∸ t) ℕ.* q
      ih = monomial-gap i t h n t≤ lo hi
      fpos = factor⁺ i t h hi (var-prod i n)
      pos-finish :
        ((nat t * (nat (t ℕ.^ n) + nat q - pw (xv i) n) +
          (nat h * nat (M ℕ.^ n) - (xv i - nat t) * pw (xv i) n)) + nat slack)
        ≈ (nat (t ℕ.^ suc n) + nat ((h ℕ.* suc n) ℕ.* (M ℕ.^ n)) - pw (xv i) (suc n))
      pos-finish = begin
        body ≈⟨ pos-eval (nat t) (nat q) (nat slack) (nat h) (nat (M ℕ.^ n))
                          (nat (t ℕ.^ n)) (xv i) (pw (xv i) n) ⟩
        (nat t * nat (t ℕ.^ n) + ((nat t * nat q + nat slack) + nat h * nat (M ℕ.^ n)))
          - pw (xv i) (suc n)
          ≈⟨ +-congʳ (+-cong (sym (natCast-* CS t (t ℕ.^ n))) (coeff-eq t h n t≤)) ⟩
        nat (t ℕ.^ suc n) + nat ((h ℕ.* suc n) ℕ.* (M ℕ.^ n)) - pw (xv i) (suc n) ∎
        where
        body = (nat t * (nat (t ℕ.^ n) + nat q - pw (xv i) n) +
                (nat h * nat (M ℕ.^ n) - (xv i - nat t) * pw (xv i) n)) + nat slack

    monomial-neg-gap i t h zero _ _ _ = resp (sym neg-base) (zero-cone K xv)
      where
      z = (h ℕ.* 0) ℕ.* (M ℕ.^ 0)
      z≡0 : z ≡ 0
      z≡0 = P.trans (P.cong (λ z → z ℕ.* (M ℕ.^ 0)) (ℕP.*-zeroʳ h)) (ℕP.*-zeroˡ (M ℕ.^ 0))
      neg-base : ((1# - nat 1) + nat z) ≈ 0#
      neg-base = begin
        (1# - nat 1) + nat z  ≈⟨ +-congˡ (≡⇒≈ (P.cong nat z≡0)) ⟩
        (1# - nat 1) + nat 0  ≈⟨ +-identityʳ _ ⟩
        1# - nat 1            ≈⟨ +-congˡ (-‿cong (+-identityʳ 1#)) ⟩
        1# - 1#               ≈⟨ -‿inverseʳ 1# ⟩
        0#                    ∎
    monomial-neg-gap i t h (suc n) t≤ lo hi =
      resp neg-finish (add (add (mulN (nn-nat t) ih) fneg) (nat-in slack))
      where
      q = qOf h n
      slack = (M ℕ.∸ t) ℕ.* q
      ih = monomial-neg-gap i t h n t≤ lo hi
      fneg = factor⁻ i t h lo (var-prod i n)
      neg-finish :
        ((nat t * ((pw (xv i) n - nat (t ℕ.^ n)) + nat q) +
          (nat h * nat (M ℕ.^ n) + (xv i - nat t) * pw (xv i) n)) + nat slack)
        ≈ ((pw (xv i) (suc n) - nat (t ℕ.^ suc n)) + nat ((h ℕ.* suc n) ℕ.* (M ℕ.^ n)))
      neg-finish = begin
        body ≈⟨ neg-eval (nat t) (nat q) (nat slack) (nat h) (nat (M ℕ.^ n))
                          (nat (t ℕ.^ n)) (xv i) (pw (xv i) n) ⟩
        (pw (xv i) (suc n) - nat t * nat (t ℕ.^ n)) +
          ((nat t * nat q + nat slack) + nat h * nat (M ℕ.^ n))
          ≈⟨ +-cong (+-congˡ (-‿cong (sym (natCast-* CS t (t ℕ.^ n))))) (coeff-eq t h n t≤) ⟩
        (pw (xv i) (suc n) - nat (t ℕ.^ suc n)) + nat ((h ℕ.* suc n) ℕ.* (M ℕ.^ n)) ∎
        where
        body = (nat t * ((pw (xv i) n - nat (t ℕ.^ n)) + nat q) +
                (nat h * nat (M ℕ.^ n) + (xv i - nat t) * pw (xv i) n)) + nat slack

    -- M = 1: the width coefficient is h·d, since 1^(d∸1) = 1.
    monomial-gap-one : ∀ i t h d → M ≡ 1 → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ (nat (t ℕ.^ d) + nat (h ℕ.* d) - pw (xv i) d)
    monomial-gap-one i t h d eq t≤ lo hi =
      resp (cong-L eq) (monomial-gap i t h d t≤ lo hi)
      where
      cong-L : M ≡ 1 →
        (nat (t ℕ.^ d) + nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))) - pw (xv i) d) ≈
        (nat (t ℕ.^ d) + nat (h ℕ.* d) - pw (xv i) d)
      cong-L eq′ =
        +-congʳ (+-congˡ (≡⇒≈ (P.cong nat
          (P.trans (P.cong (λ m → (h ℕ.* d) ℕ.* (m ℕ.^ (d ℕ.∸ 1))) eq′) (ℕL.L-one h d)))))

    -- Cell conclusion for one monomial.  The row is xᵈ, or −xᵈ for the other sign.
    monomial-ref : ∀ i t h d w → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ (pw (xv i) d) →
      (nat (t ℕ.^ d) + nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1)))) ≈ - nat (suc w) →
      Ref K xv Γ
    monomial-ref i t h d w t≤ lo hi rowg eq =
      cell-ref {w = w} (monomial-gap i t h d t≤ lo hi) rowg eq

    neg-as-diff : ∀ X A L → ((X - A) + L) ≈ ((L - A) - (- X))
    neg-as-diff X A L = begin
      (X - A) + L            ≈⟨ +-assoc X (- A) L ⟩
      X + (- A + L)          ≈⟨ +-congˡ (+-comm (- A) L) ⟩
      X + (L - A)            ≈⟨ +-comm X (L - A) ⟩
      (L - A) + X            ≈⟨ +-congˡ (sym (-‿involutive X)) ⟩
      (L - A) - (- X)        ∎

    monomial-neg-ref : ∀ i t h d w → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ (- pw (xv i) d) →
      (nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))) - nat (t ℕ.^ d)) ≈ - nat (suc w) →
      Ref K xv Γ
    monomial-neg-ref i t h d w t≤ lo hi rowg eq =
      cell-ref {w = w} (resp (neg-as-diff (pw (xv i) d) (nat (t ℕ.^ d))
                               (nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1)))))
                              (monomial-neg-gap i t h d t≤ lo hi))
                        rowg eq

    ------------------------------------------------------------------------
    -- Signed univariate sum.  One step of the induction is
    --   (a + p − b) + (c + q − d) ≈ (a + c) + (p + q) − (b + d),
    -- and p + q ≈ nat (h · (L₁ + L₂)).

    data Term : Set where
      posT : (c d : ℕ) → Term
      negT : (c d : ℕ) → Term

    L1 : Term → ℕ
    L1 (posT c d) = (c ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))
    L1 (negT c d) = (c ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))

    termX : I → Term → Carrier
    termX i (posT c d) = nat c * pw (xv i) d
    termX i (negT c d) = - (nat c * pw (xv i) d)

    termT : ℕ → Term → Carrier
    termT t (posT c d) = nat c * nat (t ℕ.^ d)
    termT t (negT c d) = - (nat c * nat (t ℕ.^ d))

    gX : I → List Term → Carrier
    gX i [] = 0#
    gX i (tm ∷ ts) = termX i tm + gX i ts

    gT : ℕ → List Term → Carrier
    gT t [] = 0#
    gT t (tm ∷ ts) = termT t tm + gT t ts

    Ls : List Term → ℕ
    Ls [] = 0
    Ls (tm ∷ ts) = L1 tm ℕ.+ Ls ts

    scale⁺ : ∀ k A B X → k * (A + B - X) ≈ (k * A + k * B) - k * X
    scale⁺ k A B X = trans (x[y-z]≈xy-xz k (A + B) X) (+-congʳ (distribˡ k A B))

    scale⁻ : ∀ k X A B → k * ((X - A) + B) ≈ (k * X - k * A) + k * B
    scale⁻ k X A B = trans (distribˡ k (X - A) B) (+-congʳ (x[y-z]≈xy-xz k X A))

    -- (−v + w) − (−u) is the negative term written as a constant minus the row.
    neg-present : ∀ u v w → ((u - v) + w) ≈ (((- v) + w) - (- u))
    neg-present u v w = begin
      (u - v) + w        ≈⟨ +-assoc u (- v) w ⟩
      u + (- v + w)      ≈⟨ +-comm u (- v + w) ⟩
      (- v + w) + u      ≈⟨ +-congˡ (sym (-‿involutive u)) ⟩
      (- v + w) - (- u)  ∎

    b-scale : ∀ c h d →
      nat c * nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))) ≈
      nat (h ℕ.* ((c ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))))
    b-scale c h d = begin
      nat c * nat Ld
        ≈⟨ sym (natCast-* CS c Ld) ⟩
      nat (c ℕ.* Ld)
        ≈⟨ ≡⇒≈ (P.cong nat (ℕL.scale-L c h d (M ℕ.^ (d ℕ.∸ 1)))) ⟩
      nat (h ℕ.* ((c ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1)))) ∎
      where Ld = (h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))

    term-gap : ∀ i t h tm → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ (termT t tm + nat (h ℕ.* L1 tm) - termX i tm)
    term-gap i t h (posT c d) t≤ lo hi =
      resp (finish c d) (mulN (nn-nat c) (monomial-gap i t h d t≤ lo hi))
      where
      finish : ∀ c d →
        nat c * (nat (t ℕ.^ d) + nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1))) - pw (xv i) d) ≈
        (nat c * nat (t ℕ.^ d) + nat (h ℕ.* L1 (posT c d)) - nat c * pw (xv i) d)
      finish c d = begin
        nat c * (A + B - X)
          ≈⟨ scale⁺ (nat c) A B X ⟩
        (nat c * A + nat c * B) - nat c * X
          ≈⟨ +-congʳ (+-congˡ (b-scale c h d)) ⟩
        (nat c * A + nat (h ℕ.* L1 (posT c d))) - nat c * X ∎
        where
        A = nat (t ℕ.^ d)
        B = nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1)))
        X = pw (xv i) d
    term-gap i t h (negT c d) t≤ lo hi =
      resp (finish c d) (mulN (nn-nat c) (monomial-neg-gap i t h d t≤ lo hi))
      where
      finish : ∀ c d →
        nat c * ((pw (xv i) d - nat (t ℕ.^ d)) + nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1)))) ≈
        (termT t (negT c d) + nat (h ℕ.* L1 (negT c d)) - termX i (negT c d))
      finish c d = begin
        nat c * ((X - A) + B)
          ≈⟨ scale⁻ (nat c) X A B ⟩
        (nat c * X - nat c * A) + nat c * B
          ≈⟨ +-congˡ (b-scale c h d) ⟩
        (u - v) + w
          ≈⟨ neg-present u v w ⟩
        ((- v) + w) - (- u) ∎
        where
        A = nat (t ℕ.^ d)
        B = nat ((h ℕ.* d) ℕ.* (M ℕ.^ (d ℕ.∸ 1)))
        X = pw (xv i) d
        u = nat c * X
        v = nat c * A
        w = nat (h ℕ.* L1 (negT c d))

    add-gaps : ∀ a p b r q s →
      ((a + p - b) + (r + q - s)) ≈ ((a + r) + (p + q) - (b + s))
    add-gaps a p b r q s = begin
      ((a + p) - b) + ((r + q) - s)
        ≈⟨ +-assoc (a + p) (- b) ((r + q) - s) ⟩
      (a + p) + (- b + ((r + q) - s))
        ≈⟨ +-congˡ (shift b r q s) ⟩
      (a + p) + ((r + q) - (b + s))
        ≈⟨ sym (+-assoc (a + p) (r + q) (- (b + s))) ⟩
      ((a + p) + (r + q)) - (b + s)
        ≈⟨ +-congʳ (interchange a p r q) ⟩
      ((a + r) + (p + q)) - (b + s) ∎
      where
      shift : ∀ b r q s → - b + ((r + q) - s) ≈ (r + q) - (b + s)
      shift b r q s = begin
        - b + ((r + q) - s)    ≈⟨ +-comm (- b) ((r + q) - s) ⟩
        ((r + q) - s) + - b    ≈⟨ +-assoc (r + q) (- s) (- b) ⟩
        (r + q) + (- s + - b)  ≈⟨ +-congˡ (sym (-‿anti-homo-+ b s)) ⟩
        (r + q) - (b + s)      ∎
      interchange : ∀ a p r q → (a + p) + (r + q) ≈ (a + r) + (p + q)
      interchange a p r q = begin
        (a + p) + (r + q)  ≈⟨ +-assoc a p (r + q) ⟩
        a + (p + (r + q))  ≈⟨ +-congˡ (sym (+-assoc p r q)) ⟩
        a + ((p + r) + q)  ≈⟨ +-congˡ (+-congʳ (+-comm p r)) ⟩
        a + ((r + p) + q)  ≈⟨ +-congˡ (+-assoc r p q) ⟩
        a + (r + (p + q))  ≈⟨ sym (+-assoc a r (p + q)) ⟩
        (a + r) + (p + q)  ∎

    nat-h+ : ∀ h m n → nat (h ℕ.* m) + nat (h ℕ.* n) ≈ nat (h ℕ.* (m ℕ.+ n))
    nat-h+ h m n = begin
      nat (h ℕ.* m) + nat (h ℕ.* n)
        ≈⟨ sym (natCast-+ CS (h ℕ.* m) (h ℕ.* n)) ⟩
      nat (h ℕ.* m ℕ.+ h ℕ.* n)
        ≈⟨ ≡⇒≈ (P.cong nat (P.sym (ℕP.*-distribˡ-+ h m n))) ⟩
      nat (h ℕ.* (m ℕ.+ n)) ∎

    -- g(t) + h·L − g(x) for a signed sum of monomials in one variable.
    -- The multivariate sum is the same induction and is not formalized (see the module header).
    signed-sum-gap : ∀ i t h ts → t ℕ.≤ M →
      ConeΓ (xv i - nat t) → ConeΓ (nat (t ℕ.+ h) - xv i) →
      ConeΓ (gT t ts + nat (h ℕ.* Ls ts) - gX i ts)
    signed-sum-gap i t h [] _ _ _ = resp (sym empty-0) (zero-cone K xv)
      where
      -0≈0 : - 0# ≈ 0#
      -0≈0 = trans (sym (+-identityʳ (- 0#))) (-‿inverseˡ 0#)
      empty-0 : (0# + nat (h ℕ.* 0) - 0#) ≈ 0#
      empty-0 = begin
        (0# + nat (h ℕ.* 0)) + (- 0#)  ≈⟨ +-congˡ -0≈0 ⟩
        (0# + nat (h ℕ.* 0)) + 0#      ≈⟨ +-identityʳ _ ⟩
        0# + nat (h ℕ.* 0)             ≈⟨ +-identityˡ _ ⟩
        nat (h ℕ.* 0)                  ≈⟨ ≡⇒≈ (P.cong nat (ℕP.*-zeroʳ h)) ⟩
        0#                             ∎
    signed-sum-gap i t h (tm ∷ ts) t≤ lo hi =
      resp cons-eq (add (term-gap i t h tm t≤ lo hi) (signed-sum-gap i t h ts t≤ lo hi))
      where
      cons-eq :
        ((termT t tm + nat (h ℕ.* L1 tm) - termX i tm) +
         (gT t ts + nat (h ℕ.* Ls ts) - gX i ts)) ≈
        (gT t (tm ∷ ts) + nat (h ℕ.* Ls (tm ∷ ts)) - gX i (tm ∷ ts))
      cons-eq = begin
        (a + p - b) + (r + q - s)
          ≈⟨ add-gaps a p b r q s ⟩
        (a + r) + (p + q) - (b + s)
          ≈⟨ +-congʳ (+-congˡ (nat-h+ h (L1 tm) (Ls ts))) ⟩
        (a + r) + nat (h ℕ.* (L1 tm ℕ.+ Ls ts)) - (b + s) ∎
        where
        a = termT t tm
        p = nat (h ℕ.* L1 tm)
        b = termX i tm
        r = gT t ts
        q = nat (h ℕ.* Ls ts)
        s = gX i ts

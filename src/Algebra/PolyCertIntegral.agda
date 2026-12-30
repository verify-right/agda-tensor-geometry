{-# OPTIONS --safe --without-K #-}
-- Integer grid data for one cleared signed row, and one mixed head step.
--
-- On ℕ, a term c·x^e of degree l ≤ r is replaced by c·b^(r−l)·y^e.  At y = b·x the weighted
-- polynomial evaluates to b^r times the original, and the box bound of width bM does the same
-- termwise, including degree 0.  For r ≥ 1 the coarser bound L′ = b^(r−1)·L satisfies b·L′ = b^r·L.
-- A failing corner is an inequality of natural numbers G₊(T) + h·L′ + (w+1) = G₋(T), never an
-- element of a ring.
--
-- The head step multiplies an old tail gap by the corner nat t and adds `PolyCertLeaf.factor⁺`
-- (positive term) or `factor⁻` (negative term).  The ring identities are `pos-eval` and `neg-eval`.
-- `cell-ref` turns a negative constant into a refutation.  `split` and `tele` are the cone
-- operations already in `Algebra.PolyCertCone`; they are not redefined.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, implementation round, §3.
module Algebra.PolyCertIntegral where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.PolyCertSyntax using (Poly; Mon)
open import Level using (_⊔_)
open import Algebra.PolyCertCone using (Cone; Nn; Ref; nn-nat; mulN; add; resp; split; tele; Split; _+row_)
open import Algebra.PolyCertLeaf using (Prod; factor⁺; factor⁻; pos-eval; neg-eval; cell-ref; nat-in)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_)
open import Data.Nat.Properties using (
  +-comm; *-identityˡ; *-identityʳ; *-assoc; *-comm; *-distribˡ-+; *-zeroʳ;
  ^-distribˡ-+-*; ^-distribʳ-*; m+[n∸m]≡n)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; cong; cong₂) renaming (refl to ≡-refl; trans to ≡-trans)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

deg : ∀ {n} → Mon n → ℕ
deg [] = 0
deg (e ∷ es) = e ℕ.+ deg es

monℕ : ∀ {n} → Mon n → Vec ℕ n → ℕ
monℕ [] [] = 1
monℕ (e ∷ es) (x ∷ xs) = (x ℕ.^ e) ℕ.* monℕ es xs

evalℕ : ∀ {n} → Poly n → Vec ℕ n → ℕ
evalℕ [] _ = 0
evalℕ ((c , e) ∷ p) ρ = c ℕ.* monℕ e ρ ℕ.+ evalℕ p ρ

scaleV : ∀ {n} → ℕ → Vec ℕ n → Vec ℕ n
scaleV b = Vec.map (b ℕ.*_)

weight : ∀ {n} → ℕ → ℕ → Poly n → Poly n
weight b r = map (λ { (c , e) → (c ℕ.* (b ℕ.^ (r ∸ deg e)) , e) })

-- (c · b^(r−l)) · (b·M)^l = b^r · (c · M^l), including l = 0.
shift-pow : ∀ b r l c M → l ≤ r →
  (c ℕ.* (b ℕ.^ (r ∸ l))) ℕ.* ((b ℕ.* M) ℕ.^ l) ≡ (b ℕ.^ r) ℕ.* (c ℕ.* (M ℕ.^ l))
shift-pow b r l c M l≤r = begin
  (c ℕ.* b^rl) ℕ.* bm               ≡⟨ cong₂ ℕ._*_ (≡-refl {x = c ℕ.* b^rl}) (^-distribʳ-* l b M) ⟩
  (c ℕ.* b^rl) ℕ.* (b^l ℕ.* M^l)    ≡⟨ sym (*-assoc (c ℕ.* b^rl) b^l M^l) ⟩
  ((c ℕ.* b^rl) ℕ.* b^l) ℕ.* M^l    ≡⟨ cong₂ ℕ._*_ (*-assoc c b^rl b^l) ≡-refl ⟩
  (c ℕ.* (b^rl ℕ.* b^l)) ℕ.* M^l    ≡⟨ cong (λ z → (c ℕ.* z) ℕ.* M^l) (sym step) ⟩
  (c ℕ.* b^r) ℕ.* M^l               ≡⟨ cong₂ ℕ._*_ (*-comm c b^r) ≡-refl ⟩
  (b^r ℕ.* c) ℕ.* M^l               ≡⟨ *-assoc b^r c M^l ⟩
  b^r ℕ.* (c ℕ.* M^l)               ∎
  where
  open ≡-Reasoning
  b^r = b ℕ.^ r
  b^l = b ℕ.^ l
  b^rl = b ℕ.^ (r ∸ l)
  M^l = M ℕ.^ l
  bm = (b ℕ.* M) ℕ.^ l
  step : b ℕ.^ r ≡ b^rl ℕ.* b^l
  step = begin
    b ℕ.^ r                         ≡⟨ cong (b ℕ.^_) (sym (≡-trans (+-comm (r ∸ l) l) (m+[n∸m]≡n l≤r))) ⟩
    b ℕ.^ ((r ∸ l) ℕ.+ l)           ≡⟨ ^-distribˡ-+-* b (r ∸ l) l ⟩
    b^rl ℕ.* b^l                    ∎

-- b · (b^(r−1) · L) = b^r · L when r ≥ 1.  This is b·L′ = b^r·L.
b-L′ : ∀ b r L → 1 ≤ r → b ℕ.* ((b ℕ.^ (r ∸ 1)) ℕ.* L) ≡ (b ℕ.^ r) ℕ.* L
b-L′ b r L 1≤r = begin
  b ℕ.* (b^ ℕ.* L)     ≡⟨ sym (*-assoc b b^ L) ⟩
  (b ℕ.* b^) ℕ.* L     ≡⟨ cong₂ ℕ._*_ (sym step) ≡-refl ⟩
  (b ℕ.^ r) ℕ.* L      ∎
  where
  open ≡-Reasoning
  b^ = b ℕ.^ (r ∸ 1)
  step : b ℕ.^ r ≡ b ℕ.* b^
  step = begin
    b ℕ.^ r                      ≡⟨ cong (b ℕ.^_) (sym (m+[n∸m]≡n 1≤r)) ⟩
    b ℕ.^ (1 ℕ.+ (r ∸ 1))        ≡⟨ ^-distribˡ-+-* b 1 (r ∸ 1) ⟩
    (b ℕ.^ 1) ℕ.* b^             ≡⟨ cong₂ ℕ._*_ (*-identityʳ b) ≡-refl ⟩
    b ℕ.* b^                     ∎

mon-scale : ∀ {n} b (e : Mon n) (x : Vec ℕ n) →
  monℕ e (scaleV b x) ≡ (b ℕ.^ deg e) ℕ.* monℕ e x
mon-scale b [] [] = sym (*-identityˡ 1)
mon-scale b (e ∷ es) (x ∷ xs) = begin
  ((b ℕ.* x) ℕ.^ e) ℕ.* monℕ es (scaleV b xs)
    ≡⟨ cong₂ ℕ._*_ (^-distribʳ-* e b x) (mon-scale b es xs) ⟩
  (b^e ℕ.* x^e) ℕ.* (b^s ℕ.* m)
    ≡⟨ swap b^e x^e b^s m ⟩
  (b^e ℕ.* b^s) ℕ.* (x^e ℕ.* m)
    ≡⟨ cong₂ ℕ._*_ (sym (^-distribˡ-+-* b e (deg es))) ≡-refl ⟩
  (b ℕ.^ deg (e ∷ es)) ℕ.* (x^e ℕ.* m) ∎
  where
  open ≡-Reasoning
  b^e = b ℕ.^ e
  x^e = x ℕ.^ e
  b^s = b ℕ.^ deg es
  m = monℕ es xs
  swap : ∀ a b′ c d → (a ℕ.* b′) ℕ.* (c ℕ.* d) ≡ (a ℕ.* c) ℕ.* (b′ ℕ.* d)
  swap a b′ c d = begin
    (a ℕ.* b′) ℕ.* (c ℕ.* d) ≡⟨ *-assoc a b′ (c ℕ.* d) ⟩
    a ℕ.* (b′ ℕ.* (c ℕ.* d)) ≡⟨ cong (a ℕ.*_) (sym (*-assoc b′ c d)) ⟩
    a ℕ.* ((b′ ℕ.* c) ℕ.* d) ≡⟨ cong (a ℕ.*_) (cong₂ ℕ._*_ (*-comm b′ c) ≡-refl) ⟩
    a ℕ.* ((c ℕ.* b′) ℕ.* d) ≡⟨ cong (a ℕ.*_) (*-assoc c b′ d) ⟩
    a ℕ.* (c ℕ.* (b′ ℕ.* d)) ≡⟨ sym (*-assoc a c (b′ ℕ.* d)) ⟩
    (a ℕ.* c) ℕ.* (b′ ℕ.* d) ∎

term-weight : ∀ {n} b r c (e : Mon n) (x : Vec ℕ n) → deg e ≤ r →
  (c ℕ.* (b ℕ.^ (r ∸ deg e))) ℕ.* monℕ e (scaleV b x) ≡ (b ℕ.^ r) ℕ.* (c ℕ.* monℕ e x)
term-weight {n} b r c e x l≤r = begin
  (c ℕ.* b^rl) ℕ.* monℕ e (scaleV b x)
    ≡⟨ cong₂ ℕ._*_ (≡-refl {x = c ℕ.* b^rl}) (mon-scale b e x) ⟩
  (c ℕ.* b^rl) ℕ.* (b^l ℕ.* m)
    ≡⟨ sym (*-assoc (c ℕ.* b^rl) b^l m) ⟩
  ((c ℕ.* b^rl) ℕ.* b^l) ℕ.* m
    ≡⟨ cong₂ ℕ._*_ (*-assoc c b^rl b^l) ≡-refl ⟩
  (c ℕ.* (b^rl ℕ.* b^l)) ℕ.* m
    ≡⟨ cong₂ ℕ._*_ (cong (c ℕ.*_) (sym pow)) ≡-refl ⟩
  (c ℕ.* (b ℕ.^ r)) ℕ.* m
    ≡⟨ cong₂ ℕ._*_ (*-comm c (b ℕ.^ r)) ≡-refl ⟩
  ((b ℕ.^ r) ℕ.* c) ℕ.* m
    ≡⟨ *-assoc (b ℕ.^ r) c m ⟩
  (b ℕ.^ r) ℕ.* (c ℕ.* m) ∎
  where
  open ≡-Reasoning
  b^rl = b ℕ.^ (r ∸ deg e)
  b^l = b ℕ.^ deg e
  m = monℕ e x
  pow : (b ℕ.^ r) ≡ b^rl ℕ.* b^l
  pow = begin
    b ℕ.^ r ≡⟨ cong (b ℕ.^_) (sym (≡-trans (+-comm (r ∸ deg e) (deg e)) (m+[n∸m]≡n l≤r))) ⟩
    b ℕ.^ ((r ∸ deg e) ℕ.+ deg e) ≡⟨ ^-distribˡ-+-* b (r ∸ deg e) (deg e) ⟩
    b^rl ℕ.* b^l ∎

-- On the scaled corner the degree-weighted row equals b^r times the original row.
weight-eval : ∀ {n} b r (p : Poly n) (x : Vec ℕ n) →
  All (λ t → deg (proj₂ t) ≤ r) p →
  evalℕ (weight b r p) (scaleV b x) ≡ (b ℕ.^ r) ℕ.* evalℕ p x
weight-eval b r [] x _ = sym (*-zeroʳ (b ℕ.^ r)) 
weight-eval b r ((c , e) ∷ p) x (l≤r ∷ hs) = begin
  coef ℕ.* monℕ e (scaleV b x) ℕ.+ evalℕ (weight b r p) (scaleV b x)
    ≡⟨ cong₂ ℕ._+_ (term-weight b r c e x l≤r) (weight-eval b r p x hs) ⟩
  (b ℕ.^ r) ℕ.* (c ℕ.* monℕ e x) ℕ.+ (b ℕ.^ r) ℕ.* evalℕ p x
    ≡⟨ sym (*-distribˡ-+ (b ℕ.^ r) _ _) ⟩
  (b ℕ.^ r) ℕ.* (c ℕ.* monℕ e x ℕ.+ evalℕ p x) ∎
  where
  open ≡-Reasoning
  coef = c ℕ.* (b ℕ.^ (r ∸ deg e))

-- Integer sign test.  G₊(T) + h·L′ + (w+1) = G₋(T).
record IntFail (n : ℕ) : Set where
  constructor fail
  field
    b r h L′ : ℕ
    pos neg : Poly n
    T : Vec ℕ n
    w : ℕ
    below : evalℕ (weight b r pos) T ℕ.+ h ℕ.* L′ ℕ.+ suc w ≡ evalℕ (weight b r neg) T

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set}
         (xv : I → CommutativeRing.Carrier K) where
  open CommutativeRing K
  private
    nat = natCast commutativeSemiring

  -- Positive head: factor⁺ subtracts (xᵢ − nat t)·Xn from the tail gap.
  positive-head : ∀ {Γ : Carrier → Set (c ⊔ ℓ)} {Xn : Carrier} {n : ℕ}
    (M : ℕ) (upper : ∀ i → Cone K xv Γ (nat M - xv i))
    (i : I) (t h q : ℕ)
    (hi : Cone K xv Γ (nat (t ℕ.+ h) - xv i))
    (p : Prod K xv {Γ} M upper Xn n)
    (Tn : Carrier)
    (old : Cone K xv Γ ((Tn + nat q) - Xn)) →
    Cone K xv Γ
      ((nat t * Tn + ((nat t * nat q + nat ((M ∸ t) ℕ.* q)) + nat h * nat (M ℕ.^ n))) - (xv i * Xn))
  positive-head {Γ} {Xn} {n} M upper i t h q hi p Tn old =
    resp (pos-eval K xv (nat t) (nat q) (nat ((M ∸ t) ℕ.* q)) (nat h) (nat (M ℕ.^ n)) Tn (xv i) Xn)
         (add (add (mulN (nn-nat t) old)
                       (factor⁺ K xv {Γ} M upper i t h hi p))
                   (nat-in K xv ((M ∸ t) ℕ.* q)))

  -- Negative head: factor⁻ adds (xᵢ − nat t)·Xn.
  negative-head : ∀ {Γ : Carrier → Set (c ⊔ ℓ)} {Xn : Carrier} {n : ℕ}
    (M : ℕ) (upper : ∀ i → Cone K xv Γ (nat M - xv i))
    (i : I) (t h q : ℕ)
    (lo : Cone K xv Γ (xv i - nat t))
    (p : Prod K xv {Γ} M upper Xn n)
    (Tn : Carrier)
    (old : Cone K xv Γ ((Xn - Tn) + nat q)) →
    Cone K xv Γ
      ((xv i * Xn - nat t * Tn) + ((nat t * nat q + nat ((M ∸ t) ℕ.* q)) + nat h * nat (M ℕ.^ n)))
  negative-head {Γ} {Xn} {n} M upper i t h q lo p Tn old =
    resp (neg-eval K xv (nat t) (nat q) (nat ((M ∸ t) ℕ.* q)) (nat h) (nat (M ℕ.^ n)) Tn (xv i) Xn)
         (add (add (mulN (nn-nat t) old)
                       (factor⁻ K xv {Γ} M upper i t h lo p))
                   (nat-in K xv ((M ∸ t) ℕ.* q)))

  -- `cell-ref`: a gap down to −(w+1), together with the row, is a refutation.
  close-cell : ∀ {Γ g C w} → Cone K xv Γ (C - g) → Cone K xv Γ g →
               C ≈ - nat (suc w) → Ref K xv Γ
  close-cell {w = w} gap rowg eq = cell-ref K xv {w = w} gap rowg eq

  -- One cut of an extra row, as `PolyCertCone.split`.
  extra-split : ∀ {Γ f q} → Cone K xv (_+row_ K xv Γ f) q → Split K xv {Γ} f q
  extra-split = split K xv

  -- Telescope of a natural constant at the all-ones point.
  const-tele : ∀ {Γ} (low : ∀ i → Cone K xv Γ (xv i - 1#)) (k : ℕ) →
               Cone K xv Γ (nat k - nat k)
  const-tele low k = tele K xv low (nn-nat k)

{-# OPTIONS --safe --without-K #-}
-- Necessity of the big Dwork congruences over ℤ: for a prime p, n ≥ 1 and p^k ∣ n,
--     p^(k+1) ∣ g_(pn)(a) − g_n(a),                   g_n(a) = Σ_{d ∣ n} d·a_d^(n/d)   (`Arithmetic.BigDwork.ghost`).
-- (Taking k = v_p(n) gives g_(pn) ≡ g_n mod p^(v_p(pn)).)
-- Termwise, for d ≤ pn:
--   d ∣ n:           d·(a^(pm) − a^m) with m = n/d. If m = p^f·w then p^(f+1) ∣ a^(pm) − a^m (`pow-step`: Fermat,
--                    `GhostLift.lift-iter`, and X − Y ∣ X^w − Y^w), and v_p(d) + v_p(m) = v_p(n) ≥ k.
--   d ∤ n, d ∣ pn:  p^(k+1) ∣ d (`cut`), because otherwise d ∣ n; the term of g_n vanishes.
--   d ∤ pn:         both terms vanish.
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §9 and §17 (Dwork's lemma for big Witt vectors).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.BigDworkNecessary (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (zero; _≤_; _^_; _∸_; NonZero) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣m∣n⇒∣m+n; ∣-trans; ∣m⇒∣m*n; *-monoʳ-∣)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.GhostLift using (zpow; zpow-zpow; zpow-+; lift-iter)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.DeterminantValuation using (pw-+)
open import Arithmetic.IntegerFermat q pp using (p; fermat)

private
  split : ∀ X Y A B → X * A - Y * B ≡ X * (A - B) + B * (X - Y)
  split = solve-∀

  regroup : ∀ X Y B c → X * (c * (X - Y)) + B * (X - Y) ≡ (X * c + B) * (X - Y)
  regroup = solve-∀

  -- X − Y ∣ X^u − Y^u.
  pow-sub : ∀ X Y u → (X - Y) ∣ (zpow X u - zpow Y u)
  pow-sub X Y zero = divides (+ 0) (sym (ZP.*-zeroˡ (X - Y)))
  pow-sub X Y (suc u) with pow-sub X Y u
  ... | divides c eq = divides (X * c + zpow Y u)
    (trans (split X Y (zpow X u) (zpow Y u))
      (trans (cong (λ t → X * t + zpow Y u * (X - Y)) eq) (regroup X Y (zpow Y u) c)))

  ferm : ∀ a → pw p 1 ∣ (zpow a p - a)
  ferm a = subst (λ t → t ∣ (zpow a p - a)) (cong +_ (sym (NP.^-identityʳ p))) (fermat a)

-- p^(f+1) ∣ a^(p·m) − a^m for m = p^f · w.
pow-step : ∀ a f w → pw p (suc f) ∣ (zpow a (p ℕ.* (p ^ f ℕ.* w)) - zpow a (p ^ f ℕ.* w))
pow-step a f w = subst (pw p (suc f) ∣_) (cong₂ _-_ e1 e2)
  (∣-trans (lift-iter (suc q) f (zpow a p) a (ferm a)) (pow-sub (zpow (zpow a p) (p ^ f)) (zpow a (p ^ f)) w))
  where
  e1 : zpow (zpow (zpow a p) (p ^ f)) w ≡ zpow a (p ℕ.* (p ^ f ℕ.* w))
  e1 = trans (zpow-zpow (zpow a p) (p ^ f) w) (zpow-zpow a p (p ^ f ℕ.* w))
  e2 : zpow (zpow a (p ^ f)) w ≡ zpow a (p ^ f ℕ.* w)
  e2 = zpow-zpow a (p ^ f) w

------------------------------------------------------------------------
-- Divisibility bookkeeping in ℕ.

open import Data.Nat.Divisibility as ND using (divides; quotient; _∣?_; n∣m*n; *-cancelˡ-∣)
  renaming (_∣_ to _∣ₙ_)
open import Data.Nat.Primality using (euclidsLemma)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Function.Bundles using (module Equivalence)
import Data.Nat.Tactic.RingSolver as NS
open import NumberTheory.Valuation q as V using ()
open V using (Factorization; factorization; exponent; unit; equation; coprime; factorize; divides⇔; valuation-mul)

private
  -- p ∤ u and p ∣ t·u give p ∣ t.
  cancel-unit : ∀ t u → ¬ p ∣ₙ u → p ∣ₙ t ℕ.* u → p ∣ₙ t
  cancel-unit t u ¬pu h with euclidsLemma t u pp h
  ... | inj₁ pt = pt
  ... | inj₂ pu = ⊥-elim (¬pu pu)

  -- p·x = y·p  ⇒  x = y.
  cancel-p : ∀ x y → p ℕ.* x ≡ p ℕ.* y → x ≡ y
  cancel-p x y h = NP.*-cancelˡ-≡ x y p h

  pow-∣ : ∀ i j → i ≤ j → p ^ i ∣ₙ p ^ j
  pow-∣ i j le with NP.m≤n⇒∃[o]m+o≡n le
  ... | o , refl = divides (p ^ o) (trans (NP.^-distribˡ-+-* p i o) (NP.*-comm (p ^ i) (p ^ o)))

  r1 : ∀ c p d → (c ℕ.* p) ℕ.* d ≡ p ℕ.* (c ℕ.* d)
  r1 = NS.solve-∀
  r2 : ∀ t p P u → t ℕ.* ((p ℕ.* P) ℕ.* u) ≡ p ℕ.* (t ℕ.* (P ℕ.* u))
  r2 = NS.solve-∀
  r3 : ∀ c p P u → (c ℕ.* p) ℕ.* (P ℕ.* u) ≡ c ℕ.* ((p ℕ.* P) ℕ.* u)
  r3 = NS.solve-∀
  r4 : ∀ P t u → P ℕ.* (t ℕ.* u) ≡ t ℕ.* (P ℕ.* u)
  r4 = NS.solve-∀
  r5 : ∀ m p P → m ℕ.* (p ℕ.* P) ≡ P ℕ.* (m ℕ.* p)
  r5 = NS.solve-∀

  -- Exponent 0: d = u.
  case0 : ∀ n d t u → d ≡ u → ¬ p ∣ₙ u → p ℕ.* n ≡ t ℕ.* d → d ∣ₙ n
  case0 n d t u du ¬pu eq with cancel-unit t u ¬pu (divides n (trans (cong (t ℕ.*_) (sym du)) (trans (sym eq) (NP.*-comm p n))))
  ... | divides c refl = divides c (cancel-p n (c ℕ.* d) (trans eq (r1 c p d)))

  n-eq : ∀ n e′ d t u → d ≡ p ^ suc e′ ℕ.* u → p ℕ.* n ≡ t ℕ.* d → n ≡ t ℕ.* (p ^ e′ ℕ.* u)
  n-eq n e′ d t u du eq = cancel-p n _ (trans eq (trans (cong (t ℕ.*_) du) (r2 t p (p ^ e′) u)))

  -- Exponent e′+1: d = p^(e′+1)·u, p^(e′+1) ∣ n.
  caseS : ∀ n e′ d t u → d ≡ p ^ suc e′ ℕ.* u → ¬ p ∣ₙ u → p ^ suc e′ ∣ₙ n → p ℕ.* n ≡ t ℕ.* d → d ∣ₙ n
  caseS n e′ d t u du ¬pu (divides m eqm) eq with cancel-unit t u ¬pu (divides m
      (NP.*-cancelˡ-≡ (t ℕ.* u) (m ℕ.* p) (p ^ e′) {{NP.m^n≢0 p e′}}
        (trans (r4 (p ^ e′) t u) (trans (sym (n-eq n e′ d t u du eq)) (trans eqm (r5 m p (p ^ e′)))))))
  ... | divides c refl = divides c (trans (n-eq n e′ d (c ℕ.* p) u du eq) (trans (r3 c p (p ^ e′) u) (cong (c ℕ.*_) (sym du))))

-- If p^k ∣ n, d ∣ pn but d ∤ n, then p^(k+1) ∣ d.
cut : ∀ n k d t → p ^ k ∣ₙ n → p ℕ.* n ≡ t ℕ.* d → ¬ d ∣ₙ n → p ^ suc k ∣ₙ d
cut n k zero t pk eq nd = ⊥-elim (nd (subst (zero ∣ₙ_) (sym n≡0) ND.∣-refl))
  where n≡0 : n ≡ 0
        n≡0 = cancel-p n 0 (trans eq (trans (NP.*-zeroʳ t) (sym (NP.*-zeroʳ p))))
cut n k d@(suc d′) t pk eq nd with p ^ suc k ∣? d
... | yes h = h
... | no ¬h = ⊥-elim (nd (go (exponent F) (unit F) (equation F) (coprime F) e≤k))
  where
  F = factorize d
  e≤k : exponent F ≤ k
  e≤k = NP.≮⇒≥ (λ k<e → ¬h (Equivalence.from (divides⇔ F (suc k)) k<e))
  go : ∀ e u → d ≡ p ^ e ℕ.* u → ¬ p ∣ₙ u → e ≤ k → d ∣ₙ n
  go zero u du ¬pu _ = case0 n d t u (trans du (NP.*-identityˡ u)) ¬pu eq
  go (suc e′) u du ¬pu e≤k′ = caseS n e′ d t u du ¬pu (ND.∣-trans (pow-∣ (suc e′) k e≤k′) pk) eq

------------------------------------------------------------------------
-- Termwise congruence.

open import Arithmetic.BigDwork using (term; ghost; term-yes; term-no; term-zero)
open import Finite.SumZ using (sumZ; sumZ-sub)
open import Data.Product.Base using (_,_)

private
  toℤ : ∀ {x y} → x ∣ₙ y → + x ∣ + y
  toℤ (divides c eq) = divides (+ c) (trans (cong +_ eq) (ZP.pos-* c _))

  factor : ∀ D X Y → D * X - D * Y ≡ D * (X - Y)
  factor = solve-∀

  sub0 : ∀ a → a - + 0 ≡ a
  sub0 = solve-∀

  pw-mono : ∀ i j → i ≤ j → pw p i ∣ pw p j
  pw-mono i j le = toℤ (pow-∣ i j le)

  -- p^k ∣ d·m  ⇒  k ≤ v_p(d) + v_p(m)
  k≤e+f : ∀ k d m .{{_ : NonZero d}} .{{_ : NonZero m}} → p ^ k ∣ₙ d ℕ.* m →
    k ≤ exponent (factorize d) ℕ.+ exponent (factorize m)
  k≤e+f k d m pk = subst (k ≤_) (valuation-mul pp d m) (Equivalence.to (divides⇔ (factorize (d ℕ.* m) {{NP.m*n≢0 d m}}) k) pk)

  pres : ∀ {a b c x} → a ∣ b → c ∣ x → (a * c) ∣ (b * x)
  pres {a} {b} {c} {x} (divides u eq1) (divides v eq2) = divides (u * v)
    (trans (cong₂ _*_ eq1 eq2) (swap u a v c))
    where swap : ∀ u a v c → (u * a) * (v * c) ≡ (u * v) * (a * c)
          swap = solve-∀

  both : ∀ k d m x .{{_ : NonZero d}} .{{_ : NonZero m}} → p ^ k ∣ₙ d ℕ.* m →
    pw p (suc (exponent (factorize m))) ∣ x → pw p (suc k) ∣ (+ d * x)
  both k d m x pk px = ∣-trans (pw-mono (suc k) (e ℕ.+ suc f) (subst (suc k ≤_) (sym (NP.+-suc e f)) (ℕ.s≤s (k≤e+f k d m pk))))
    (subst (_∣ + d * x) (pw-+ p e (suc f)) (pres pd px))
    where
    e = exponent (factorize d)
    f = exponent (factorize m)
    pd : pw p e ∣ + d
    pd = divides (+ unit (factorize d)) (trans (cong +_ (equation (factorize d))) (trans (ZP.pos-* (p ^ e) _) (ZP.*-comm (pw p e) _)))

private
  zero-div : ∀ {k} {x : ℤ} → x ≡ + 0 → pw p k ∣ x
  zero-div {k} eq = divides (+ 0) (trans eq (sym (ZP.*-zeroˡ (pw p k))))

  nz-quotient : ∀ n m d → 1 ≤ n → n ≡ m ℕ.* d → m E.≢ 0
  nz-quotient n .0 d n≥1 eq refl = NP.<⇒≢ n≥1 (sym (trans eq refl))

-- p^(k+1) divides each term of g_(pn) − g_n.
term-diff : ∀ a n k d → 1 ≤ n → p ^ k ∣ₙ n → pw p (suc k) ∣ (term a (p ℕ.* n) d - term a n d)
term-diff a n k zero n≥1 pk = zero-div {suc k} {term a (p ℕ.* n) zero - term a n zero} (trans (cong₂ _-_ (term-zero a (p ℕ.* n)) (term-zero a n)) refl)
term-diff a n k d@(suc d′) n≥1 pk = go (d ∣? p ℕ.* n) (d ∣? n)
  where
  T = term a (p ℕ.* n) d - term a n d
  go : Dec (d ∣ₙ p ℕ.* n) → Dec (d ∣ₙ n) → pw p (suc k) ∣ T
  go (no ¬dpn) (no ¬dn) = zero-div {suc k} {T} (trans (cong₂ _-_ (term-no a (p ℕ.* n) d ¬dpn) (term-no a n d ¬dn)) refl)
  go (no ¬dpn) (yes dn) = ⊥-elim (¬dpn (ND.∣-trans dn (n∣m*n p)))
  go (yes dpn@(divides t eq1)) (no ¬dn) = subst (pw p (suc k) ∣_) (sym eqA) (∣m⇒∣m*n (zpow (a d) t) (toℤ (cut n k d t pk eq1 ¬dn)))
    where
    eqA : T ≡ + d * zpow (a d) t
    eqA = trans (cong₂ _-_ (term-yes a (p ℕ.* n) d dpn) (term-no a n d ¬dn)) (sub0 _)
  go (yes dpn@(divides t eq1)) (yes dn@(divides m eq2)) = subst (pw p (suc k) ∣_) (sym eqB)
    (both k d m D {{_}} {{nzm}} (subst (p ^ k ∣ₙ_) (trans eq2 (NP.*-comm m d)) pk)
      (subst (λ z → pw p (suc f) ∣ (zpow (a d) (p ℕ.* z) - zpow (a d) z)) (sym (equation Fm)) (pow-step (a d) f w)))
    where
    nzm : NonZero m
    nzm = ℕ.≢-nonZero (nz-quotient n m d n≥1 eq2)
    tm : p ℕ.* m ≡ t
    tm = NP.*-cancelʳ-≡ (p ℕ.* m) t d (trans (NP.*-assoc p m d) (trans (cong (p ℕ.*_) (sym eq2)) eq1))
    Fm = factorize m {{nzm}}
    f = exponent Fm
    w = unit Fm
    D = zpow (a d) (p ℕ.* m) - zpow (a d) m
    eqB : T ≡ + d * D
    eqB = trans (cong₂ _-_ (term-yes a (p ℕ.* n) d dpn) (term-yes a n d dn))
      (trans (cong (λ z → + d * zpow (a d) z - + d * zpow (a d) m) (sym tm)) (factor (+ d) (zpow (a d) (p ℕ.* m)) (zpow (a d) m)))

------------------------------------------------------------------------
-- Summation.

private
  dvd-sumZ : ∀ N D (f : ℕ → ℤ) → (∀ i → i <ₙ N → D ∣ f i) → D ∣ sumZ N f
  dvd-sumZ zero D f h = divides (+ 0) (sym (ZP.*-zeroˡ D))
  dvd-sumZ (suc N) D f h = ∣m∣n⇒∣m+n (dvd-sumZ N D f (λ i i<N → h i (NP.m<n⇒m<1+n i<N))) (h N (NP.n<1+n N))

  -- Terms of g_n vanish beyond n.
  pad : ∀ a n o → 1 ≤ n → sumZ (suc (n ℕ.+ o)) (term a n) ≡ ghost a n
  pad a n zero n≥1 = cong (λ N → sumZ (suc N) (term a n)) (NP.+-identityʳ n)
  pad a n (suc o) n≥1 = trans (cong (λ z → sumZ (suc z) (term a n)) (NP.+-suc n o))
    (trans (cong (λ z → sumZ (suc (n ℕ.+ o)) (term a n) + z) (term-no a n (suc (n ℕ.+ o)) beyond))
      (trans (ZP.+-identityʳ _) (pad a n o n≥1)))
    where
    beyond : ¬ suc (n ℕ.+ o) ∣ₙ n
    beyond dv = NP.<⇒≱ (ℕ.s≤s (NP.m≤m+n n o)) (ND.∣⇒≤ {{ℕ.>-nonZero n≥1}} dv)

-- Big Dwork congruence (necessity).
dwork-necessary : ∀ a n k → 1 ≤ n → p ^ k ∣ₙ n → pw p (suc k) ∣ (ghost a (p ℕ.* n) - ghost a n)
dwork-necessary a n k n≥1 pk with NP.m≤n⇒∃[o]m+o≡n (NP.m≤n*m n p)
... | o , eq = subst (pw p (suc k) ∣_) (sym diff)
  (dvd-sumZ (suc (p ℕ.* n)) (pw p (suc k)) (λ d → term a (p ℕ.* n) d - term a n d) (λ d _ → term-diff a n k d n≥1 pk))
  where
  pad′ : sumZ (suc (p ℕ.* n)) (term a n) ≡ ghost a n
  pad′ = subst (λ N → sumZ (suc N) (term a n) ≡ ghost a n) eq (pad a n o n≥1)
  diff : ghost a (p ℕ.* n) - ghost a n ≡ sumZ (suc (p ℕ.* n)) (λ d → term a (p ℕ.* n) d - term a n d)
  diff = trans (cong (λ z → ghost a (p ℕ.* n) - z) (sym pad′))
           (sym (sumZ-sub (suc (p ℕ.* n)) (term a (p ℕ.* n)) (term a n)))

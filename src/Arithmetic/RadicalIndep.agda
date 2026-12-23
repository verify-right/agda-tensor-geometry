{-# OPTIONS --safe --without-K #-}
-- Independence of √d over ℚ: for d squarefree, d ≠ 1, a² = d b² in ℚ forces
-- a = b = 0. The tower level ℚ[√d] therefore has faithful coordinates.
--
-- Proof: clear denominators; (|n|·L)² · 1 = (|k|·M)² · d in ℕ, and the
-- squarefree part is unique (Arithmetic.Squarefree.sqfree-unique), so
-- 1 = d unless k = 0.
module Arithmetic.RadicalIndep where

open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.Squarefree using (SqFree; sqfree-unique)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤ
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
import Data.Nat.Tactic.RingSolver as NS
import Data.Integer.Tactic.RingSolver as ZS
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; mkℚ; 1ℚ; 0ℚ; toℚᵘ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as Q
import Data.Rational.Base as ℚ
import Data.Rational.Tactic.RingSolver as QS
open import Data.Rational.Unnormalised.Base as ℚᵘ using (ℚᵘ; mkℚᵘ; *≡*)
import Data.Rational.Unnormalised.Properties as Qᵘ
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary using (¬_; yes; no)

suc≃ : ∀ n → mkℚᵘ (+ 1) 0 ℚᵘ.+ mkℚᵘ (+ n) 0 ℚᵘ.≃ mkℚᵘ (+ suc n) 0
suc≃ n = *≡* (e (+ n))
  where e : ∀ x → (+ 1 ℤ.* + 1 ℤ.+ x ℤ.* + 1) ℤ.* (+ 1 ℤ.* + 1) ≡ (+ 1 ℤ.+ x) ℤ.* (+ 1 ℤ.* + 1)
        e = ZS.solve-∀

-- ℕ→ℚ n is the integer n over 1 (up to unnormalised equality).
ℕ→ℚ≃ : ∀ n → toℚᵘ (ℕ→ℚ n) ℚᵘ.≃ mkℚᵘ (+ n) 0
ℕ→ℚ≃ zero = *≡* refl
ℕ→ℚ≃ (suc n) = Qᵘ.≃-trans {toℚᵘ (1ℚ +ℚ ℕ→ℚ n)} {toℚᵘ 1ℚ ℚᵘ.+ toℚᵘ (ℕ→ℚ n)} {mkℚᵘ (+ suc n) 0}
  (Q.toℚᵘ-homo-+ 1ℚ (ℕ→ℚ n))
  (Qᵘ.≃-trans {toℚᵘ 1ℚ ℚᵘ.+ toℚᵘ (ℕ→ℚ n)} {mkℚᵘ (+ 1) 0 ℚᵘ.+ mkℚᵘ (+ n) 0} {mkℚᵘ (+ suc n) 0}
    (Qᵘ.+-cong {toℚᵘ 1ℚ} {mkℚᵘ (+ 1) 0} {toℚᵘ (ℕ→ℚ n)} {mkℚᵘ (+ n) 0} (*≡* refl) (ℕ→ℚ≃ n))
    (suc≃ n))

sqfree-1 : SqFree 1
sqfree-1 k k*k∣1 = ℕ.m*n≡1⇒m≡1 k k (∣1⇒≡1 k*k∣1)
  where open import Data.Nat.Divisibility using (∣1⇒≡1)

*≢0 : ∀ {a b} → a ≢ 0 → b ≢ 0 → a ℕ.* b ≢ 0
*≢0 {a} a≢0 b≢0 p with ℕ.m*n≡0⇒m≡0∨n≡0 a p
... | inj₁ x = a≢0 x
... | inj₂ y = b≢0 y

sq≡0 : ∀ {a} → a ℕ.* a ≡ 0 → a ≡ 0
sq≡0 {a} p with ℕ.m*n≡0⇒m≡0∨n≡0 a p
... | inj₁ x = x
... | inj₂ y = y

sq1 : ∀ N L → N ℕ.* N ℕ.* (L ℕ.* L) ≡ N ℕ.* L ℕ.* (N ℕ.* L)
sq1 = NS.solve-∀

sq2 : ∀ N L → N ℕ.* L ℕ.* (N ℕ.* L) ℕ.* 1 ≡ N ℕ.* N ℕ.* (L ℕ.* L)
sq2 = NS.solve-∀

sq3 : ∀ d K M → d ℕ.* (K ℕ.* K) ℕ.* (M ℕ.* M) ≡ K ℕ.* M ℕ.* (K ℕ.* M) ℕ.* d
sq3 = NS.solve-∀

sq4 : ∀ d M → d ℕ.* (0 ℕ.* 0) ℕ.* (M ℕ.* M) ≡ 0
sq4 = NS.solve-∀

-- Natural-number core: N²L² = d K²M² forces K = N = 0.
natCore : ∀ {d} → SqFree d → d ≢ 0 → d ≢ 1 → ∀ N K L M → L ≢ 0 → M ≢ 0 →
  N ℕ.* N ℕ.* (L ℕ.* L) ≡ d ℕ.* (K ℕ.* K) ℕ.* (M ℕ.* M) → K ≡ 0 × N ≡ 0
natCore {d} sfd d≢0 d≢1 N K L M L≢0 M≢0 eq with K ℕ.≟ 0
... | no K≢0 = ⊥-elim (d≢1 (sym (sqfree-unique sqfree-1 sfd NL≢0 KM≢0 eq')))
  where
  KM≢0 : K ℕ.* M ≢ 0
  KM≢0 = *≢0 K≢0 M≢0
  rhs≢0 : d ℕ.* (K ℕ.* K) ℕ.* (M ℕ.* M) ≢ 0
  rhs≢0 = *≢0 (*≢0 d≢0 (*≢0 K≢0 K≢0)) (*≢0 M≢0 M≢0)
  NL≢0 : N ℕ.* L ≢ 0
  NL≢0 p = rhs≢0 (trans (sym eq) (trans (sq1 N L) (cong (λ x → x ℕ.* x) p)))
  eq' : N ℕ.* L ℕ.* (N ℕ.* L) ℕ.* 1 ≡ K ℕ.* M ℕ.* (K ℕ.* M) ℕ.* d
  eq' = trans (sq2 N L) (trans eq (sq3 d K M))
... | yes K0 with ℕ.m*n≡0⇒m≡0∨n≡0 (N ℕ.* N) lhs0
  where
  lhs0 : N ℕ.* N ℕ.* (L ℕ.* L) ≡ 0
  lhs0 = trans eq (trans (cong (λ x → d ℕ.* (x ℕ.* x) ℕ.* (M ℕ.* M)) K0) (sq4 d M))
... | inj₁ nn = K0 , sq≡0 nn
... | inj₂ ll = ⊥-elim (L≢0 (sq≡0 ll))

abs-lhs : ∀ n M → ℤ.∣ (n ℤ.* n) ℤ.* (+ 1 ℤ.* (+ M ℤ.* + M)) ∣ ≡ ℤ.∣ n ∣ ℕ.* ℤ.∣ n ∣ ℕ.* (1 ℕ.* (M ℕ.* M))
abs-lhs n M = trans (ℤ.abs-* (n ℤ.* n) _) (cong₂ ℕ._*_ (ℤ.abs-* n n) (trans (ℤ.abs-* (+ 1) (+ M ℤ.* + M)) (cong (1 ℕ.*_) (ℤ.abs-* (+ M) (+ M)))))

abs-rhs : ∀ d k L → ℤ.∣ (+ d ℤ.* (k ℤ.* k)) ℤ.* (+ L ℤ.* + L) ∣ ≡ d ℕ.* (ℤ.∣ k ∣ ℕ.* ℤ.∣ k ∣) ℕ.* (L ℕ.* L)
abs-rhs d k L = trans (ℤ.abs-* (+ d ℤ.* (k ℤ.* k)) _) (cong₂ ℕ._*_ (trans (ℤ.abs-* (+ d) _) (cong (d ℕ.*_) (ℤ.abs-* k k))) (ℤ.abs-* (+ L) (+ L)))

sq7 : ∀ N M → N ℕ.* N ℕ.* (M ℕ.* M) ≡ N ℕ.* N ℕ.* (1 ℕ.* (M ℕ.* M))
sq7 = NS.solve-∀

-- Integer form of a² = d b² for a = n/L, b = k/M.
module _ {d} (sfd : SqFree d) (d≢0 : d ≢ 0) (d≢1 : d ≢ 1) where

  aux : ∀ a b → a *ℚ a ≡ ℕ→ℚ d *ℚ (b *ℚ b) → ℤ.∣ ℚ.numerator b ∣ ≡ 0 × ℤ.∣ ℚ.numerator a ∣ ≡ 0
  aux a@(mkℚ n l' _) b@(mkℚ k m' _) eq = natCore sfd d≢0 d≢1 ℤ.∣ n ∣ ℤ.∣ k ∣ (suc m') (suc l') (λ ()) (λ ()) (trans (sq7 ℤ.∣ n ∣ (suc m')) ℕeq)
    where
    ≃eq : mkℚᵘ n l' ℚᵘ.* mkℚᵘ n l' ℚᵘ.≃ mkℚᵘ (+ d) 0 ℚᵘ.* (mkℚᵘ k m' ℚᵘ.* mkℚᵘ k m')
    ≃eq = Qᵘ.≃-trans {mkℚᵘ n l' ℚᵘ.* mkℚᵘ n l'} {toℚᵘ (a *ℚ a)} {mkℚᵘ (+ d) 0 ℚᵘ.* (mkℚᵘ k m' ℚᵘ.* mkℚᵘ k m')}
        (Qᵘ.≃-sym {toℚᵘ (a *ℚ a)} {mkℚᵘ n l' ℚᵘ.* mkℚᵘ n l'} (Q.toℚᵘ-homo-* a a))
        (Qᵘ.≃-trans {toℚᵘ (a *ℚ a)} {toℚᵘ (ℕ→ℚ d *ℚ (b *ℚ b))} {mkℚᵘ (+ d) 0 ℚᵘ.* (mkℚᵘ k m' ℚᵘ.* mkℚᵘ k m')}
          (Q.toℚᵘ-cong eq)
          (Qᵘ.≃-trans {toℚᵘ (ℕ→ℚ d *ℚ (b *ℚ b))} {toℚᵘ (ℕ→ℚ d) ℚᵘ.* toℚᵘ (b *ℚ b)} {mkℚᵘ (+ d) 0 ℚᵘ.* (mkℚᵘ k m' ℚᵘ.* mkℚᵘ k m')}
            (Q.toℚᵘ-homo-* (ℕ→ℚ d) (b *ℚ b))
            (Qᵘ.*-cong {toℚᵘ (ℕ→ℚ d)} {mkℚᵘ (+ d) 0} {toℚᵘ (b *ℚ b)} {mkℚᵘ k m' ℚᵘ.* mkℚᵘ k m'} (ℕ→ℚ≃ d) (Q.toℚᵘ-homo-* b b))))
    ℤeq : (n ℤ.* n) ℤ.* (+ 1 ℤ.* (+ suc m' ℤ.* + suc m')) ≡ (+ d ℤ.* (k ℤ.* k)) ℤ.* (+ suc l' ℤ.* + suc l')
    ℤeq with ≃eq
    ... | *≡* z = z
    ℕeq : ℤ.∣ n ∣ ℕ.* ℤ.∣ n ∣ ℕ.* (1 ℕ.* (suc m' ℕ.* suc m')) ≡ d ℕ.* (ℤ.∣ k ∣ ℕ.* ℤ.∣ k ∣) ℕ.* (suc l' ℕ.* suc l')
    ℕeq = trans (sym (abs-lhs n (suc m'))) (trans (cong ℤ.∣_∣ ℤeq) (abs-rhs d k (suc l')))

  indep-ℚ : ∀ a b → a *ℚ a ≡ ℕ→ℚ d *ℚ (b *ℚ b) → a ≡ 0ℚ × b ≡ 0ℚ
  indep-ℚ a b eq with aux a b eq
  ... | K0 , N0 = Q.↥p≡0⇒p≡0 a (ℤ.∣n∣≡0⇒n≡0 N0) , Q.↥p≡0⇒p≡0 b (ℤ.∣n∣≡0⇒n≡0 K0)

  -- The norm a² - d b² of a + b√d vanishes only at 0: ℚ[√d] is a field.
  norm-nonzero : ∀ a b → a *ℚ a +ℚ ℚ.- (ℕ→ℚ d *ℚ (b *ℚ b)) ≡ 0ℚ → a ≡ 0ℚ × b ≡ 0ℚ
  norm-nonzero a b n0 = indep-ℚ a b (trans (lem (a *ℚ a) (ℕ→ℚ d *ℚ (b *ℚ b))) (trans (cong (_+ℚ ℕ→ℚ d *ℚ (b *ℚ b)) n0) (Q.+-identityˡ _)))
    where lem : ∀ x y → x ≡ (x +ℚ ℚ.- y) +ℚ y
          lem = QS.solve-∀

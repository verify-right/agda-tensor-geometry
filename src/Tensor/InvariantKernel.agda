{-# OPTIONS --safe --without-K #-}
-- Fixed by the unipotents I + t·E_ij  ⇒  killed by e_ij  (I-Ker, direction ⇒, over ℤ).
--
-- Let g_t = I + t·E_ij (`unip i j t`), t ∈ ℤ, acting on x : Word a d → ℤ by `act-power`
-- (`Tensor.DeterminantTensor`). For a fixed word w the value (g_t^{⊗d} x)(w) is a polynomial in t of
-- degree ≤ d. `Q x w` is its coefficient vector, defined by recursion on w with
--     Q x (c∷w) = Q x_c w + t·δ(c,i)·Q x_j w,       x_c = x(c ∷ –)
-- (the first letter of w either keeps its index, or contributes one factor t·E_ij). Then
--   * `Q-eval`:  evalV (Q x w) t = (g_t^{⊗d} x)(w)  for every t ∈ ℤ;
--   * `c1-Q`:    the coefficient of t¹ is (e_ij x)(w), with e_ij = `Tensor.InvariantWeight.E`;
--   * `hd0-Q`:   the coefficient of t⁰ is x(w).
-- `unipotent-fixed⇒killed`: if (g_t^{⊗d} x)(w) = x(w) for all t ∈ ℤ and all w, then (e_ij x)(w) = 0.
-- Proof: Q x w with its constant coefficient reduced by x(w) vanishes on ℤ, hence is the zero
-- vector (`Arithmetic.PolynomialVanishing.vanishing-coefficients`); read off the t¹ coefficient.
-- The hypothesis is "for all t ∈ ℤ"; only t = 0,…,d is used in the proof. No inverse of an integer
-- is needed, so this is a statement over ℤ and makes no claim about characteristic p > d.
-- The matrix unit E_ii is allowed (i = j): g_t is then diag(…,1+t,…) and e_ii x(w) = cnt_i(w)·x(w).
-- `unipotent-fixed⇒balanced` combines it with the weight condition of `Tensor.InvariantWeight`.
-- Converse (⇐) is not proved: it needs division by m! for the coefficient of t^m.
-- Source: Chen–Yuan, arXiv:2611.28474v2, I-Ker (theorem number not checked here). The expansion in
-- divided powers of e_ij is the standard one for algebraic-group actions, see Jantzen, Representations of
-- Algebraic Groups, 2nd ed., I.7.
module Tensor.InvariantKernel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; zipWith; replicate)
open import Data.Integer.Base as ZB using (ℤ; +_; _+_; _-_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing using (weighted-first)
open import Matrix.Base R.semiring using (Matrix; I; delta-left)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum R.semiring using (*-distribˡ-sum)
open import Ring.IntegerSolver Z.+-*-commutativeRing using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Arithmetic.DividedDifference Z.+-*-commutativeRing using (evalV; evalV-+; evalV-scale; evalV-snoc0; evalV-cons0)
open import Arithmetic.PolynomialVanishing using (vanishing-coefficients)
open import Tensor.WordBasis using (Word)
open import Tensor.DeterminantTensor using (act-power)
open import Tensor.SLAction using (Tensor)
open import Tensor.InvariantWeight using (E; cnt; weight-balanced-all)

private
  _⊗_ : ℤ → ℤ → ℤ
  _⊗_ = ZB._*_

-- g_t = I + t·E_ij
unip : ∀ {a} → Fin a → Fin a → ℤ → Matrix a a
unip i j t c b = I c b + t ⊗ (I c i ⊗ I j b)

------------------------------------------------------------------------
-- Coefficient vectors

Q : ∀ {a d} → Fin a → Fin a → Tensor a d → Word a d → Vec ℤ (suc d)
Q i j x [] = x [] ∷ []
Q i j x (c ∷ w) = zipWith _+_ (Q i j (λ w′ → x (c ∷ w′)) w ∷ʳ + 0) (+ 0 ∷ map (I c i ⊗_) (Q i j (λ w′ → x (j ∷ w′)) w))

-- first-letter expansion of the action of g_t
act-first : ∀ {a d} (i j : Fin a) (t : ℤ) (x : Tensor a (suc d)) (c : Fin a) (w : Word a d) →
  act-power (unip i j t) x (c ∷ w)
  ≡ act-power (unip i j t) (λ σ → x (c ∷ σ)) w + t ⊗ (I c i ⊗ act-power (unip i j t) (λ σ → x (j ∷ σ)) w)
act-first {a} i j t x c w =
  trans (weighted-first x (unip i j t c) (map (unip i j t) w))
  (trans (sum-cong-≋ {a} split)
  (trans (∑-distrib-+ (λ b → I c b ⊗ A b) (λ b → (t ⊗ I c i) ⊗ (I j b ⊗ A b)))
  (cong₂ _+_ (delta-left c A)
     (trans (sym (*-distribˡ-sum (t ⊗ I c i) (λ b → I j b ⊗ A b)))
       (trans (cong ((t ⊗ I c i) ⊗_) (delta-left j A)) (Z.*-assoc t (I c i) (A j)))))))
  where
  A : Fin a → ℤ
  A b = act-power (unip i j t) (λ σ → x (b ∷ σ)) w
  split : ∀ b → unip i j t c b ⊗ A b ≡ I c b ⊗ A b + (t ⊗ I c i) ⊗ (I j b ⊗ A b)
  split b = solve 5 (λ cb t ci jb ab → (cb :+ t :* (ci :* jb)) :* ab := cb :* ab :+ (t :* ci) :* (jb :* ab)) refl (I c b) t (I c i) (I j b) (A b)

Q-eval : ∀ {a d} (i j : Fin a) (x : Tensor a d) (w : Word a d) (t : ℤ) → evalV (Q i j x w) t ≡ act-power (unip i j t) x w
Q-eval i j x [] t = trans (cong (λ r → x [] + r) (Z.*-zeroʳ t)) (trans (Z.+-identityʳ (x [])) (sym (Z.*-identityʳ (x []))))
Q-eval {a} {suc d} i j x (c ∷ w) t =
  trans (evalV-+ (Q i j (λ w′ → x (c ∷ w′)) w ∷ʳ + 0) (+ 0 ∷ map (I c i ⊗_) (Q i j (λ w′ → x (j ∷ w′)) w)) t)
  (trans (cong₂ _+_ (evalV-snoc0 (Q i j (λ w′ → x (c ∷ w′)) w) t)
                    (trans (evalV-cons0 (map (I c i ⊗_) (Q i j (λ w′ → x (j ∷ w′)) w)) t) (cong (t ⊗_) (evalV-scale (I c i) (Q i j (λ w′ → x (j ∷ w′)) w) t))))
  (trans (cong₂ (λ p q → p + t ⊗ (I c i ⊗ q)) (Q-eval i j (λ w′ → x (c ∷ w′)) w t) (Q-eval i j (λ w′ → x (j ∷ w′)) w t))
  (sym (act-first i j t x c w))))

------------------------------------------------------------------------
-- Reading coefficients (total functions; 0 on the empty vector)

tl : ∀ {n} → Vec ℤ n → Vec ℤ (ℕ.pred n)
tl [] = []
tl (_ ∷ xs) = xs

hd0 : ∀ {n} → Vec ℤ n → ℤ
hd0 [] = + 0
hd0 (x ∷ _) = x

-- coefficient of t¹
c1 : ∀ {n} → Vec ℤ n → ℤ
c1 v = hd0 (tl v)

hd0-comb : ∀ n (u v : Vec ℤ (suc n)) → hd0 (zipWith _+_ (u ∷ʳ + 0) (+ 0 ∷ v)) ≡ hd0 u
hd0-comb n (a ∷ u) (b ∷ v) = Z.+-identityʳ a

c1-comb : ∀ n (u v : Vec ℤ (suc n)) → c1 (zipWith _+_ (u ∷ʳ + 0) (+ 0 ∷ v)) ≡ c1 u + hd0 v
c1-comb zero (a ∷ []) (b ∷ []) = refl
c1-comb (suc n) (a ∷ e ∷ u) (b ∷ v) = refl

hd0-map : ∀ {n} (k : ℤ) (v : Vec ℤ n) → hd0 (map (k ⊗_) v) ≡ k ⊗ hd0 v
hd0-map k [] = sym (Z.*-zeroʳ k)
hd0-map k (x ∷ _) = refl

hd0-Q : ∀ {a d} (i j : Fin a) (x : Tensor a d) (w : Word a d) → hd0 (Q i j x w) ≡ x w
hd0-Q i j x [] = refl
hd0-Q i j x (c ∷ w) = trans (hd0-comb _ (Q i j (λ w′ → x (c ∷ w′)) w) _) (hd0-Q i j (λ w′ → x (c ∷ w′)) w)

-- the t¹ coefficient of (g_t^{⊗d} x)(w) is (e_ij x)(w)
c1-Q : ∀ {a d} (i j : Fin a) (x : Tensor a d) (w : Word a d) → c1 (Q i j x w) ≡ E i j x w
c1-Q i j x [] = refl
c1-Q i j x (c ∷ w) =
  trans (c1-comb _ (Q i j (λ w′ → x (c ∷ w′)) w) (map (I c i ⊗_) (Q i j (λ w′ → x (j ∷ w′)) w)))
  (trans (cong₂ _+_ (c1-Q i j (λ w′ → x (c ∷ w′)) w) (trans (hd0-map (I c i) (Q i j (λ w′ → x (j ∷ w′)) w)) (cong (I c i ⊗_) (hd0-Q i j (λ w′ → x (j ∷ w′)) w))))
         (Z.+-comm (E i j (λ w′ → x (c ∷ w′)) w) (I c i ⊗ x (j ∷ w))))

------------------------------------------------------------------------
-- I-Ker (⇒)

-- subtract s from the constant coefficient
sub0 : ∀ {n} → ℤ → Vec ℤ n → Vec ℤ n
sub0 s [] = []
sub0 s (x ∷ xs) = x - s ∷ xs

evalV-sub0 : ∀ {n} s (v : Vec ℤ (suc n)) t → evalV (sub0 s v) t ≡ evalV v t - s
evalV-sub0 s (x ∷ xs) t = solve 4 (λ x s t e → (x :+ :- s) :+ t :* e := (x :+ t :* e) :+ :- s) refl x s t (evalV xs t)

c1-sub0 : ∀ {n} s (v : Vec ℤ n) → c1 (sub0 s v) ≡ c1 v
c1-sub0 s [] = refl
c1-sub0 s (x ∷ xs) = refl

c1-replicate : ∀ n → c1 (replicate n (+ 0)) ≡ + 0
c1-replicate zero = refl
c1-replicate (suc zero) = refl
c1-replicate (suc (suc n)) = refl

-- If g_t^{⊗d} x = x for every unipotent g_t = I + t·E_ij, t ∈ ℤ, then e_ij x = 0.
unipotent-fixed⇒killed : ∀ {a d} (i j : Fin a) (x : Tensor a d) →
  (∀ t w → act-power (unip i j t) x w ≡ x w) → ∀ w → E i j x w ≡ + 0
unipotent-fixed⇒killed {d = d} i j x fixed w =
  trans (sym (c1-Q i j x w))
  (trans (sym (c1-sub0 (x w) (Q i j x w)))
  (trans (cong c1 (vanishing-coefficients (suc d) (sub0 (x w) (Q i j x w)) vanish))
         (c1-replicate (suc d))))
  where
  vanish : ∀ t → evalV (sub0 (x w) (Q i j x w)) t ≡ + 0
  vanish t = trans (evalV-sub0 (x w) (Q i j x w) t) (trans (cong (λ r → r - x w) (trans (Q-eval i j x w t) (fixed t w))) (Z.+-inverseʳ (x w)))

-- With `Tensor.InvariantWeight`: a tensor fixed by all I + t·E_ij has weight-balanced support
-- (x(w) ≠ 0 ⇒ every letter occurs equally often in w).
unipotent-fixed⇒balanced : ∀ {a d} (x : Tensor a d) →
  (∀ i j t w → act-power (unip i j t) x w ≡ x w) → ∀ i j w → ¬ x w ≡ + 0 → cnt i w ≡ cnt j w
unipotent-fixed⇒balanced x fixed = weight-balanced-all x (λ i j → unipotent-fixed⇒killed i j x (fixed i j))

{-# OPTIONS --safe --without-K #-}
-- Minor calculus under row operations on the left factor.
--
-- Setting. E is a p × m integer matrix, A an m × n integer matrix, x scores the
-- columns, h′ scores the rows of E·A and h the rows of A, and t ∈ ℕ scales the
-- valuation. The score of a k-minor (I, J) of a matrix M is
--     Σ_a h(I a) + Σ_b x(J b) − t·v(det M_{I,J}).
-- The valuation v and the powers pw w are as in `Arithmetic.PrefixMatrixBound`,
-- with one more hypothesis `pw-mul`: pw(w + w′) divides pw w · pw w′.
--
-- Entry condition (`EntryCond`): every nonzero entry E i j satisfies
--     h′ i ≤ h j + t·v(E i j).
--
-- Result (`multiplier-reach`). If det (E·A)_{I,J} ≠ 0, then there is a word K
-- with det A_{K,J} ≠ 0 whose score is at least the score of (I, J) in E·A.
--
-- Proof. Cauchy–Binet in the form `Matrix.Determinant.product-expansion`:
--     det (E·A)_{I,J} = Σ_τ (∏_a E(I a, τ a)) · det A_{τ,J}
-- summed over all words τ : Vec (Fin m) k (`box`). Put g(τ) = Σ_a v(E(I a, τ a)) +
-- v(det A_{τ,J}). Each summand is divisible by pw(g τ). The search over words is
-- decidable, so either some summand with g τ ≤ v(det (E·A)_{I,J}) is nonzero, or
-- pw(v(det)+1) divides every summand and hence det, which contradicts `vmax`.
-- A summand with g τ ≤ v(det) gives the required word, because the entry
-- condition bounds Σ_a h′(I a) − Σ_a h(τ a) by t·Σ_a v(E(I a, τ a)).
--
-- Sources: the Cauchy–Binet expansion as in `Matrix.Determinant.product-expansion`
-- (agda-linear-algebra), the valuated-matroid exchange as in Murota, Discrete
-- Convex Analysis, §5.2; the valuation of determinantal divisors as in Smith normal form.
module Arithmetic.MinorRowOperation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; map)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-∘; tabulate∘lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; -_; _*_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides; ∣-trans)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
  using (Matrix; _·_; _ᵀ; sum; _≋_; delta-left; ·-assoc; ·-identityˡ; ·-cong; sum-cong-≋; *-distribʳ-sum; *-distribˡ-sum)
  renaming (I to idM)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid ZP.+-*-commutativeRing)
  using (∑-distrib-+)
open import Matrix.Determinant ZP.+-*-commutativeRing using (Row; term; box; box-cong; D; det; rows-times; product-expansion; det-cong)
open import Matrix.Determinant.Transpose ZP.+-*-commutativeRing using (det-transpose)
open import Integer.Smith using (∣-sum)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Arithmetic.PrefixValuationBound using (wsum; zero-∣; v-neg)
open import Arithmetic.PrefixMatrixBound using (best-minor; wsum-cong)
open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥; ⊥-elim)

-- Ring identity and the final inequality of `multiplier-reach`.
arith-ring : ∀ a b c d e → ((a + b) + c) + (- e) ≡ ((a + c) + (- d)) + ((b + d) + (- e))
arith-ring = solve-∀

arith-lemma : ∀ W′ Wτ S′ Mv′ vR′ Xs → W′ ≤ Wτ + S′ → S′ + Mv′ ≤ vR′ →
  W′ + Xs - vR′ ≤ Wτ + Xs - Mv′
arith-lemma W′ Wτ S′ Mv′ vR′ Xs b1 b2 =
  ZP.≤-trans (ZP.+-monoˡ-≤ (- vR′) (ZP.+-monoˡ-≤ Xs b1))
    (ZP.≤-trans (ZP.≤-reflexive (arith-ring Wτ S′ Xs Mv′ vR′))
      (ZP.≤-trans (ZP.+-monoʳ-≤ (Wτ + Xs - Mv′) (ZP.i≤j⇒i-j≤0 b2))
        (ZP.≤-reflexive (ZP.+-identityʳ (Wτ + Xs - Mv′)))))

------------------------------------------------------------------------
-- Kronecker delta (`idM` = `Matrix.Base.I`) and elementary matrices.

idM-self : ∀ {n} (a : Fin n) → idM a a ≡ + 1
idM-self fz = refl
idM-self (fs a) = idM-self a

idM-sym : ∀ {n} (a b : Fin n) → idM a b ≡ idM b a
idM-sym fz fz = refl
idM-sym fz (fs b) = refl
idM-sym (fs a) fz = refl
idM-sym (fs a) (fs b) = idM-sym a b

idM-eq : ∀ {n} {a b : Fin n} → idM a b ≢ + 0 → a ≡ b
idM-eq {a = fz} {b = fz} _ = refl
idM-eq {a = fz} {b = fs b} ne = ⊥-elim (ne refl)
idM-eq {a = fs a} {b = fz} ne = ⊥-elim (ne refl)
idM-eq {a = fs a} {b = fs b} ne = cong fs (idM-eq ne)

idM-off : ∀ {n} {a b : Fin n} → ¬ (a ≡ b) → idM a b ≡ + 0
idM-off {a = fz} {b = fz} ne = ⊥-elim (ne refl)
idM-off {a = fz} {b = fs b} _ = refl
idM-off {a = fs a} {b = fz} _ = refl
idM-off {a = fs a} {b = fs b} ne = idM-off (λ e → ne (cong fs e))

-- Two Kronecker deltas with different second index multiply to zero.
idM-prod0 : ∀ {n} (l s d : Fin n) → ¬ (s ≡ d) → idM l s * idM l d ≡ + 0
idM-prod0 l s d ne with idM l s ZP.≟ + 0
... | yes z = trans (cong (λ w → w * idM l d) z) (ZP.*-zeroˡ (idM l d))
... | no nz with idM l d ZP.≟ + 0
...   | yes z′ = trans (cong (λ w → idM l s * w) z′) (ZP.*-zeroʳ (idM l s))
...   | no nz′ = ⊥-elim (ne (trans (sym (idM-eq {a = l} {b = s} nz)) (idM-eq {a = l} {b = d} nz′)))

-- Elementary matrix: add c times row s to row d, E = I + c·e_{d,s}.
elem : ∀ {m} → Fin m → Fin m → ℤ → Matrix m m
elem d s c i l = idM i l + idM i d * idM l s * c

elem-diag : ∀ {m} (d s : Fin m) (c : ℤ) → ¬ (s ≡ d) → ∀ i → elem d s c i i ≡ + 1
elem-diag d s c ne i = trans (cong (λ z → idM i i + z * c) (trans (ZP.*-comm (idM i d) (idM i s)) (idM-prod0 i s d ne)))
  (trans (cong (λ z → idM i i + z) (ZP.*-zeroˡ c)) (trans (ZP.+-identityʳ (idM i i)) (idM-self i)))

elem-ds : ∀ {m} (d s : Fin m) (c : ℤ) → ¬ (d ≡ s) → elem d s c d s ≡ c
elem-ds d s c ne = trans (cong₂ (λ z w → z + w * c) (idM-off ne) (cong₂ _*_ (idM-self d) (idM-self s)))
  (ring-ds c)
  where
    ring-ds : ∀ x → + 0 + (+ 1 * + 1) * x ≡ x
    ring-ds = solve-∀

-- Inverse pair: (I + (−c)e_{d,s})·(I + c e_{d,s}) = I when s ≠ d.
elem-inv : ∀ {m} (d s : Fin m) (c : ℤ) → ¬ (s ≡ d) → elem d s (- c) · elem d s c ≋ idM
elem-inv {m} d s c ne i j = trans (sum-cong-≋ per-l)
    (trans (∑-distrib-+ (λ l → G1 l + G2 l) G3)
      (trans (cong₂ _+_ (trans (∑-distrib-+ G1 G2) (cong₂ _+_ g1 g2)) g3) final))
  where
    G1 : Fin m → ℤ
    G1 l = idM i l * idM l j
    G2 : Fin m → ℤ
    G2 l = idM i l * idM l d * (idM j s * c)
    G3 : Fin m → ℤ
    G3 l = (idM i d * (- c)) * (idM s l * idM l j)

    ringP : ∀ a b p q r u c′ → (a + p * q * (- c′)) * (b + r * u * c′) ≡
      (a * b + a * r * u * c′ + p * (- c′) * (q * b)) + (p * q * (- c′)) * (r * u * c′)
    ringP = solve-∀
    ringX : ∀ p q r u c′ → (p * q * (- c′)) * (r * u * c′) ≡ (p * (- c′) * u * c′) * (q * r)
    ringX = solve-∀
    ringG : ∀ a b r p q u c′ → (a * b + a * r * u * c′ + p * (- c′) * (q * b)) ≡
      ((a * b) + (a * r) * (u * c′)) + (p * (- c′)) * (q * b)
    ringG = solve-∀
    ringF : ∀ a p s c′ → a + p * (s * c′) + (p * (- c′)) * s ≡ a
    ringF = solve-∀

    per-l : ∀ l → elem d s (- c) i l * elem d s c l j ≡ (G1 l + G2 l) + G3 l
    per-l l = trans (ringP (idM i l) (idM l j) (idM i d) (idM l s) (idM l d) (idM j s) c)
      (trans (cong (λ z → (idM i l * idM l j + idM i l * idM l d * idM j s * c + idM i d * (- c) * (idM l s * idM l j)) + z) Xzero)
        (trans (ZP.+-identityʳ _)
          (trans (ringG (idM i l) (idM l j) (idM l d) (idM i d) (idM l s) (idM j s) c)
            (cong (λ z → ((idM i l * idM l j) + (idM i l * idM l d) * (idM j s * c)) + (idM i d * (- c)) * (z * idM l j))
              (idM-sym l s)))))
      where
        Xzero : (idM i d * idM l s * (- c)) * (idM l d * idM j s * c) ≡ + 0
        Xzero = trans (ringX (idM i d) (idM l s) (idM l d) (idM j s) c)
          (trans (cong (λ z → (idM i d * (- c) * idM j s * c) * z) (idM-prod0 l s d ne)) (ZP.*-zeroʳ (idM i d * (- c) * idM j s * c)))

    g1 : sum (λ l → G1 l) ≡ idM i j
    g1 = delta-left i (λ l → idM l j)
    g2 : sum (λ l → G2 l) ≡ idM i d * (idM j s * c)
    g2 = trans (sym (*-distribʳ-sum (idM j s * c) (λ l → idM i l * idM l d)))
               (cong (_* (idM j s * c)) (delta-left i (λ l → idM l d)))
    g3 : sum (λ l → G3 l) ≡ (idM i d * (- c)) * idM s j
    g3 = trans (sym (*-distribˡ-sum (idM i d * (- c)) (λ l → idM s l * idM l j)))
               (cong (idM i d * (- c) *_) (delta-left s (λ l → idM l j)))
    final : idM i j + idM i d * (idM j s * c) + (idM i d * (- c)) * idM s j ≡ idM i j
    final = trans (cong (λ z → idM i j + idM i d * (z * c) + (idM i d * (- c)) * idM s j) (idM-sym j s))
      (ringF (idM i j) (idM i d) (idM s j) c)

module _ (pw : ℕ → ℤ) (v : ℤ → ℕ)
  (pw-div : ∀ {w w′} → w ℕ.≤ w′ → pw w ∣ pw w′)
  (vdiv : ∀ n → pw (v n) ∣ n)
  (vmax : ∀ {n w} → n ≢ + 0 → pw w ∣ n → w ℕ.≤ v n)
  (v1 : v (+ 1) ≡ 0)
  (pw-mul : ∀ {w w′} → pw (w ℕ.+ w′) ∣ pw w * pw w′)
  where

  ------------------------------------------------------------------------
  -- Divisibility and nonvanishing

  ∣-mul : ∀ {a b c d : ℤ} → a ∣ b → c ∣ d → (a * c) ∣ (b * d)
  ∣-mul (divides p ep) (divides q eq) = divides (p * q) (trans (cong₂ _*_ ep eq) (mul-eq p _ q _))
    where
      mul-eq : ∀ p a q c → (p * a) * (q * c) ≡ (p * q) * (a * c)
      mul-eq = solve-∀

  nz-left : ∀ {x y : ℤ} → x * y ≢ + 0 → x ≢ + 0
  nz-left {x} {y} ne e = ne (trans (cong (_* y) e) (ZP.*-zeroˡ y))

  nz-right : ∀ {x y : ℤ} → x * y ≢ + 0 → y ≢ + 0
  nz-right {x} {y} ne e = ne (trans (cong (x *_) e) (ZP.*-zeroʳ x))

  -- Scalar multiples of the valuation: t·v(n) as an integer.
  scale : ℕ → ℕ → ℤ
  scale t n = (+ t) * (+ n)

  ------------------------------------------------------------------------
  -- Products of entries: the valuation of a word product.

  -- Sum of the valuations of the entries selected by a word.
  vS : ∀ {m d} → Vec (Row m) d → Vec (Fin m) d → ℕ
  vS [] [] = zero
  vS (r ∷ rs) (a ∷ σ) = v (r a) ℕ.+ vS rs σ

  pw-one : pw zero ∣ + 1
  pw-one = subst (λ w → pw w ∣ + 1) v1 (vdiv (+ 1))

  pw-prod : ∀ {m d} (rs : Vec (Row m) d) (τ : Vec (Fin m) d) → pw (vS rs τ) ∣ term rs τ
  pw-prod [] [] = pw-one
  pw-prod (r ∷ rs) (a ∷ σ) = ∣-trans pw-mul (∣-mul (vdiv (r a)) (pw-prod rs σ))

  ------------------------------------------------------------------------
  -- Words: sums over all words and a decidable search over words.

  box-∣ : ∀ {m d} (w : ℤ) (F : Vec (Fin m) d → ℤ) → (∀ τ → w ∣ F τ) → w ∣ box F
  box-∣ {d = zero} w F h = h []
  box-∣ {m} {suc d} w F h =
    ∣-sum w (λ a → box (λ τ → F (a ∷ τ))) (λ a → box-∣ w (λ τ → F (a ∷ τ)) (λ τ → h (a ∷ τ)))

  words-dec : ∀ {m d} (Q : Vec (Fin m) d → Set) → (∀ τ → Dec (Q τ)) → Dec (∃ Q)
  words-dec {d = zero} Q dec with dec []
  ... | yes q = yes ([] , q)
  ... | no ¬q = no λ { ([] , q) → ¬q q }
  words-dec {m} {suc d} Q dec with any? (λ a → words-dec (λ τ → Q (a ∷ τ)) (λ τ → dec (a ∷ τ)))
  ... | yes (a , τ , q) = yes (a ∷ τ , q)
  ... | no ¬any = no λ { (a ∷ τ , q) → ¬any (a , τ , q) }

  ------------------------------------------------------------------------
  -- Scaled valuations. `scale t n` is t·n as an integer.

  scale-mono : ∀ t {a b} → a ℕ.≤ b → scale t a ≤ scale t b
  scale-mono t le = ZP.≤-trans (ZP.≤-reflexive (sym (ZP.pos-* t _)))
    (ZP.≤-trans (ℤ.+≤+ (NP.*-monoʳ-≤ t le)) (ZP.≤-reflexive (ZP.pos-* t _)))

  scale-+ : ∀ t x y → scale t (x ℕ.+ y) ≡ scale t x + scale t y
  scale-+ t x y = trans (sym (ZP.pos-* t (x ℕ.+ y)))
    (trans (cong (+_) (NP.*-distribˡ-+ t x y))
      (trans (ZP.pos-+ (t ℕ.* x) (t ℕ.* y)) (cong₂ _+_ (ZP.pos-* t x) (ZP.pos-* t y))))

  ------------------------------------------------------------------------
  -- Bound on a word from the entry condition. Over the rows selected by a word,
  -- Σ_a hr(a) ≤ Σ_a h(τ a) + t·Σ_a v(entry), whenever the word product is nonzero.

  bound : ∀ {m d} (t : ℕ) (h : Fin m → ℤ) (hr : Fin d → ℤ) (rs : Vec (Row m) d) (τ : Vec (Fin m) d) →
    term rs τ ≢ + 0 →
    (∀ a l → lookup rs a l ≢ + 0 → hr a ≤ h l + scale t (v (lookup rs a l))) →
    wsum hr ≤ wsum (λ a → h (lookup τ a)) + scale t (vS rs τ)
  bound {d = zero} t h hr [] [] _ _ =
    ZP.≤-reflexive (sym (trans (cong (λ z → + 0 + z) (ZP.*-zeroʳ (+ t))) (ZP.+-identityʳ (+ 0))))
  bound {d = suc d} t h hr (r ∷ rs) (a ∷ σ) nz H =
    ZP.≤-trans (ZP.+-monoˡ-≤ (wsum (λ y → hr (fs′ y))) (H fz a (nz-left {x = r a} {y = term rs σ} nz)))
      (ZP.≤-trans (ZP.+-monoʳ-≤ (h a + scale t (v (r a))) ih)
        (ZP.≤-reflexive (trans (ring4 (h a) (scale t (v (r a))) (wsum (λ y → h (lookup σ y))) (scale t (vS rs σ)))
          (cong (λ z → (h a + wsum (λ y → h (lookup σ y))) + z) (sym (scale-+ t (v (r a)) (vS rs σ)))))))
    where
      fs′ = fs
      ih = bound {d = d} t h (λ y → hr (fs′ y)) rs σ (nz-right {x = r a} {y = term rs σ} nz) (λ y l → H (fs′ y) l)
      ring4 : ∀ p q s u → (p + q) + (s + u) ≡ (p + s) + (q + u)
      ring4 = solve-∀

  ------------------------------------------------------------------------
  -- Cauchy–Binet expansion of a minor of E·A over the words of the rows of A.

  expand-minor : ∀ {m n p k} (E : Matrix p m) (A : Matrix m n)
    (I : Fin k → Fin p) (J : Fin k → Fin n) →
    det (λ a b → (E · A) (I a) (J b)) ≡
      box (λ τ → term (tabulate (λ a → E (I a))) τ * det (λ a b → A (lookup τ a) (J b)))
  expand-minor {m} {n} {p} {k} E A I J =
    trans (trans (cong D (tabulate-∘ ρ gf)) (product-expansion g B))
      (box-cong (λ τ → cong (term g τ *_) (sym (image τ))))
    where
      gf : Fin k → Row m
      gf a = E (I a)
      g = tabulate gf
      B : Fin m → Row k
      B l b = A l (J b)
      ρ : Row m → Row k
      ρ r j = sum (λ l → r l * B l j)
      image : ∀ (τ : Vec (Fin m) k) → det (λ a b → A (lookup τ a) (J b)) ≡ D (map B τ)
      image τ = cong D (trans (tabulate-∘ B (lookup τ)) (cong (map B) (tabulate∘lookup τ)))

  ------------------------------------------------------------------------
  -- Multiplier reach.

  EntryCond : ∀ {m p} → ℕ → (Fin p → ℤ) → (Fin m → ℤ) → Matrix p m → Set
  EntryCond t h′ h E = ∀ i j → E i j ≢ + 0 → h′ i ≤ h j + scale t (v (E i j))

  multiplier-reach : ∀ {m n p k} (t : ℕ) (h′ : Fin p → ℤ) (h : Fin m → ℤ) (x : Fin n → ℤ)
    (E : Matrix p m) (A : Matrix m n) → EntryCond t h′ h E →
    (I : Fin k → Fin p) (J : Fin k → Fin n) →
    det (λ a b → (E · A) (I a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → A (K a) (J b)) ≢ + 0 ×
      (wsum (λ a → h′ (I a)) + wsum (λ b → x (J b)) - scale t (v (det (λ a b → (E · A) (I a) (J b)))) ≤
       wsum (λ a → h (K a)) + wsum (λ b → x (J b)) - scale t (v (det (λ a b → A (K a) (J b)))))
  multiplier-reach {m} {n} {p} {k} t h′ h x E A econd I J nz = witness (words-dec Q dec)
    where
      gf : Fin k → Row m
      gf a = E (I a)

      rs : Vec (Row m) k
      rs = tabulate gf

      rowAt : ∀ a l → lookup rs a l ≡ E (I a) l
      rowAt a l = cong (λ r → r l) (lookup∘tabulate gf a)

      -- Words: M τ is the minor of A on rows τ, F τ the summand of the expansion.
      M : Vec (Fin m) k → ℤ
      M τ = det (λ a b → A (lookup τ a) (J b))

      F : Vec (Fin m) k → ℤ
      F τ = term rs τ * M τ

      R : ℤ
      R = det (λ a b → (E · A) (I a) (J b))

      gτ : Vec (Fin m) k → ℕ
      gτ τ = vS rs τ ℕ.+ v (M τ)

      pwF : ∀ τ → pw (gτ τ) ∣ F τ
      pwF τ = ∣-trans pw-mul (∣-mul (pw-prod rs τ) (vdiv (M τ)))

      rowBound : ∀ a l → lookup rs a l ≢ + 0 → h′ (I a) ≤ h l + scale t (v (lookup rs a l))
      rowBound a l ne = subst (λ z → h′ (I a) ≤ h l + scale t (v z)) (sym (rowAt a l))
        (econd (I a) l (subst (λ z → z ≢ + 0) (rowAt a l) ne))

      Q : Vec (Fin m) k → Set
      Q τ = (F τ ≢ + 0) × (gτ τ ℕ.≤ v R)

      dec : ∀ τ → Dec (Q τ)
      dec τ = ¬? (F τ ZP.≟ + 0) ×? (gτ τ NP.≤? v R)

      -- If no word qualifies, every summand is divisible by pw (v R + 1), hence so is R.
      cover : ¬ (∃ Q) → ∀ τ → pw (suc (v R)) ∣ F τ
      cover ¬ex τ with F τ ZP.≟ + 0
      ... | yes z = zero-∣ (pw (suc (v R))) z
      ... | no nz′ = ∣-trans (pw-div {w = suc (v R)} {w′ = gτ τ} (NP.≰⇒> (λ le → ¬ex (τ , nz′ , le)))) (pwF τ)

      no-case : ¬ (∃ Q) → ⊥
      no-case ¬ex = NP.n≮n (v R) (vmax nz (subst (λ z → pw (suc (v R)) ∣ z) (sym expand-R)
        (box-∣ (pw (suc (v R))) F (cover ¬ex))))
        where expand-R = expand-minor E A I J

      arith : ∀ τ → F τ ≢ + 0 → gτ τ ℕ.≤ v R → M τ ≢ + 0 ×
        (wsum (λ a → h′ (I a)) + wsum (λ b → x (J b)) - scale t (v R) ≤
         wsum (λ a → h (lookup τ a)) + wsum (λ b → x (J b)) - scale t (v (M τ)))
      arith τ Fne le = nz-right {x = term rs τ} {y = M τ} Fne ,
        arith-lemma (wsum (λ a → h′ (I a))) (wsum (λ a → h (lookup τ a))) (scale t (vS rs τ))
          (scale t (v (M τ))) (scale t (v R)) (wsum (λ b → x (J b)))
          (bound t h (λ a → h′ (I a)) rs τ (nz-left {x = term rs τ} {y = M τ} Fne) rowBound)
          (ZP.≤-trans (ZP.≤-reflexive (sym (scale-+ t (vS rs τ) (v (M τ))))) (scale-mono t le))

      witness : Dec (∃ Q) → ∃ λ (K : Fin k → Fin m) → det (λ a b → A (K a) (J b)) ≢ + 0 ×
        (wsum (λ a → h′ (I a)) + wsum (λ b → x (J b)) - scale t (v R) ≤
         wsum (λ a → h (K a)) + wsum (λ b → x (J b)) - scale t (v (det (λ a b → A (K a) (J b)))))
      witness (yes (τ , Fne , le)) = lookup τ , arith τ Fne le
      witness (no ¬ex) = ⊥-elim (no-case ¬ex)

  ------------------------------------------------------------------------
  -- Row operations: entry condition, two-sided dominance, equal bounds.

  -- The entry condition for E = I + c·e_{d,s} with h′ = h.
  elem-entry : ∀ {m} (t : ℕ) (h : Fin m → ℤ) (d s : Fin m) (c : ℤ) → ¬ (d ≡ s) →
    h d ≤ h s + scale t (v c) → EntryCond t h h (elem d s c)
  elem-entry t h d s c ne hd i l nz with i ≟ l
  elem-entry t h d s c ne hd i .i nz | yes refl = ZP.≤-reflexive (sym (trans (cong (λ z → h i + scale t z) eqv)
      (trans (cong (λ z → h i + z) (ZP.*-zeroʳ (+ t))) (ZP.+-identityʳ (h i)))))
    where
      eqv : v (elem d s c i i) ≡ 0
      eqv = trans (cong v (elem-diag d s c (λ e → ne (sym e)) i)) v1
  elem-entry t h d s c ne hd i l nz | no ni = ZP.≤-trans (ZP.≤-reflexive (cong h hi))
      (ZP.≤-trans hd (ZP.≤-reflexive (sym (cong₂ (λ p q → p + scale t (v q)) (cong h hl) Ev))))
    where
      Erew : elem d s c i l ≡ idM i d * idM l s * c
      Erew = trans (cong (λ z → z + idM i d * idM l s * c) (idM-off ni)) (ZP.+-identityˡ _)
      nzX : idM i d * idM l s * c ≢ + 0
      nzX e = nz (trans Erew e)
      hi : i ≡ d
      hi = idM-eq (nz-left {x = idM i d} {y = idM l s} (nz-left {x = idM i d * idM l s} {y = c} nzX))
      hl : l ≡ s
      hl = idM-eq (nz-right {x = idM i d} {y = idM l s} (nz-left {x = idM i d * idM l s} {y = c} nzX))
      Ev : elem d s c i l ≡ c
      Ev = trans (cong₂ (λ a b → elem d s c a b) hi hl) (elem-ds d s c ne)

  -- v(−c) = v(c) for every c.
  v-neg-all : ∀ c → v (- c) ≡ v c
  v-neg-all c with c ZP.≟ + 0
  ... | no nc = v-neg pw v pw-div vdiv vmax nc
  ... | yes z = trans (cong (λ w → v (- w)) z) (sym (cong v z))

  -- Score of a k-minor (I, J) of a matrix M.
  score : ∀ {m n k} → ℕ → (Fin m → ℤ) → (Fin n → ℤ) → Matrix m n →
    (Fin k → Fin m) → (Fin k → Fin n) → ℤ
  score t h x M I J = wsum (λ a → h (I a)) + wsum (λ b → x (J b)) - scale t (v (det (λ a b → M (I a) (J b))))

  -- Matrices equal at every entry have equal scores.
  score-≋ : ∀ {m n k} t h x {M N : Matrix m n} → M ≋ N → (I : Fin k → Fin m) (J : Fin k → Fin n) →
    score t h x M I J ≡ score t h x N I J
  score-≋ t h x e I J = cong (λ z → wsum (λ a → h (I a)) + wsum (λ b → x (J b)) - scale t (v z))
    (det-cong (λ a b → e (I a) (J b)))

  -- Dominance from the left: a nonzero minor of E·A is dominated by one of A.
  rowop-left : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) →
    (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → A (K a) (J b)) ≢ + 0 ×
      (score t h x (elem d s c · A) I J ≤ score t h x A K J)
  rowop-left t h x d s c A ne hd I J nz =
    multiplier-reach t h h x (elem d s c) A (elem-entry t h d s c ne hd) I J nz

  -- Dominance from the right: a nonzero minor of A is dominated by one of E·A.
  rowop-right : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) →
    (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0 →
    ∃ λ (K : Fin k → Fin m) → det (λ a b → (elem d s c · A) (K a) (J b)) ≢ + 0 ×
      (score t h x A I J ≤ score t h x (elem d s c · A) K J)
  rowop-right t h x d s c A ne hd I J nz = K , nzK , ZP.≤-trans (ZP.≤-reflexive (sym (score-≋ t h x cancel I J)))
      (proj₂ (proj₂ dom))
    where
      E′ = elem d s (- c)
      B = elem d s c · A
      cancel : E′ · B ≋ A
      cancel i j = trans (sym (·-assoc E′ (elem d s c) A i j))
        (trans (·-cong {B = A} {B′ = A} (elem-inv d s c (λ e → ne (sym e))) (λ _ _ → refl) i j) (·-identityˡ A i j))
      hd′ : h d ≤ h s + scale t (v (- c))
      hd′ = subst (λ z → h d ≤ h s + scale t z) (sym (v-neg-all c)) hd
      nzE : det (λ a b → (E′ · B) (I a) (J b)) ≢ + 0
      nzE = subst (λ z → z ≢ + 0) (sym (det-cong (λ a b → cancel (I a) (J b)))) nz
      dom = multiplier-reach t h h x E′ B (elem-entry t h d s (- c) ne hd′) I J nzE
      K = proj₁ dom
      nzK = proj₁ (proj₂ dom)

  -- Score bounds after a row operation. Equal bounds for every s′ mean equal maximal
  -- scores over the nonzero k-minors, and nonzero minors correspond.
  rowop-bounded→ : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) → (s′ : ℤ) →
    (∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0 → score t h x A I J ≤ s′) →
    ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I a) (J b)) ≢ + 0 →
      score t h x (elem d s c · A) I J ≤ s′
  rowop-bounded→ t h x d s c A ne hd s′ bA I J nz =
    ZP.≤-trans (proj₂ (proj₂ (rowop-left t h x d s c A ne hd I J nz)))
      (bA (proj₁ (rowop-left t h x d s c A ne hd I J nz)) J (proj₁ (proj₂ (rowop-left t h x d s c A ne hd I J nz))))

  rowop-bounded← : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) → (s′ : ℤ) →
    (∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I a) (J b)) ≢ + 0 →
      score t h x (elem d s c · A) I J ≤ s′) →
    ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0 →
      score t h x A I J ≤ s′
  rowop-bounded← t h x d s c A ne hd s′ bB I J nz =
    ZP.≤-trans (proj₂ (proj₂ (rowop-right t h x d s c A ne hd I J nz)))
      (bB (proj₁ (rowop-right t h x d s c A ne hd I J nz)) J (proj₁ (proj₂ (rowop-right t h x d s c A ne hd I J nz))))

  rowop-nonzero→ : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) →
    (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I a) (J b)) ≢ + 0) →
    ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0
  rowop-nonzero→ t h x d s c A ne hd (I , J , nz) =
    proj₁ (rowop-left t h x d s c A ne hd I J nz) , J , proj₁ (proj₂ (rowop-left t h x d s c A ne hd I J nz))

  rowop-nonzero← : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) →
    (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0) →
    ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I a) (J b)) ≢ + 0
  rowop-nonzero← t h x d s c A ne hd (I , J , nz) =
    proj₁ (rowop-right t h x d s c A ne hd I J nz) , J , proj₁ (proj₂ (rowop-right t h x d s c A ne hd I J nz))

  ------------------------------------------------------------------------
  -- Column operations: transposition. The column operation A ↦ A·(elem d s c)ᵀ is the
  -- row operation elem d s c on Aᵀ, because det(M_{I,J}) = det((Mᵀ)_{J,I}) (`det-transpose`).

  minor-transpose : ∀ {m n k} (M : Matrix m n) (I : Fin k → Fin m) (J : Fin k → Fin n) →
    det (λ a b → M (I a) (J b)) ≡ det (λ a b → (M ᵀ) (J a) (I b))
  minor-transpose M I J = sym (det-transpose (λ a b → M (I a) (J b)))

  transpose-· : ∀ {m p n} (A : Matrix m p) (B : Matrix p n) → (A · B) ᵀ ≋ (B ᵀ) · (A ᵀ)
  transpose-· A B i j = sum-cong-≋ (λ l → ZP.*-comm (A j l) (B l i))

  -- Transposing a matrix swaps the row and column weights of its score.
  score-transpose : ∀ {m n k} t (h : Fin m → ℤ) (x : Fin n → ℤ) (M : Matrix m n)
    (I : Fin k → Fin m) (J : Fin k → Fin n) →
    score t x h (M ᵀ) J I ≡ score t h x M I J
  score-transpose t h x M I J =
    trans (cong (λ z → wsum (λ a → x (J a)) + wsum (λ b → h (I b)) - scale t (v z)) (sym (minor-transpose M I J)))
      (cong (λ z → z - scale t (v (det (λ a b → M (I a) (J b)))))
        (ZP.+-comm (wsum (λ a → x (J a))) (wsum (λ b → h (I b)))))

  -- Score of a column operation A·(elem d s c)ᵀ, read on the transposed matrix.
  score-col : ∀ {m n k} t (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin n) (c : ℤ) (A : Matrix m n)
    (I : Fin k → Fin m) (J : Fin k → Fin n) →
    score t h x (A · (elem d s c ᵀ)) I J ≡ score t x h (elem d s c · (A ᵀ)) J I
  score-col t h x d s c A I J = trans
    (cong (λ z → wsum (λ a → h (I a)) + wsum (λ b → x (J b)) - scale t (v z)) e)
    (cong (λ z → z - scale t (v (det (λ a b → (elem d s c · (A ᵀ)) (J a) (I b)))))
      (ZP.+-comm (wsum (λ a → h (I a))) (wsum (λ b → x (J b)))))
    where
      e : det (λ a b → (A · (elem d s c ᵀ)) (I a) (J b)) ≡ det (λ a b → (elem d s c · (A ᵀ)) (J a) (I b))
      e = trans (minor-transpose (A · (elem d s c ᵀ)) I J)
        (det-cong (λ a b → transpose-· A (elem d s c ᵀ) (J a) (I b)))

  -- Column operations: the two-sided dominance and equal score bounds, from the row case on Aᵀ.
  colop-bounded→ : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin n) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → x d ≤ x s + scale t (v c) → (s′ : ℤ) →
    (∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0 → score t h x A I J ≤ s′) →
    ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (A · (elem d s c ᵀ)) (I a) (J b)) ≢ + 0 →
      score t h x (A · (elem d s c ᵀ)) I J ≤ s′
  -- The minor of A·(elem d s c)ᵀ on rows I and columns J is the minor of elem d s c·Aᵀ on rows J and columns I.
  col-det : ∀ {m n k} (d s : Fin n) (c : ℤ) (A : Matrix m n) (I : Fin k → Fin m) (J : Fin k → Fin n) →
    det (λ a b → (A · (elem d s c ᵀ)) (I a) (J b)) ≡ det (λ a b → (elem d s c · (A ᵀ)) (J a) (I b))
  col-det d s c A I J = trans (minor-transpose (A · (elem d s c ᵀ)) I J)
    (det-cong (λ a b → transpose-· A (elem d s c ᵀ) (J a) (I b)))

  colop-bounded→ {m} {n} {k} t h x d s c A ne hd s′ bA I J nz =
    subst (λ z → z ≤ s′) (sym (score-col t h x d s c A I J))
      (rowop-bounded→ t x h d s c (A ᵀ) ne hd s′ bAT J I (subst (λ z → z ≢ + 0) (col-det d s c A I J) nz))
    where
      bAT : ∀ (I′ : Fin k → Fin n) (J′ : Fin k → Fin m) → det (λ a b → (A ᵀ) (I′ a) (J′ b)) ≢ + 0 →
        score t x h (A ᵀ) I′ J′ ≤ s′
      bAT I′ J′ nz′ = subst (λ z → z ≤ s′) (sym (score-transpose t h x A J′ I′))
        (bA J′ I′ (subst (λ z → z ≢ + 0) (sym (minor-transpose A J′ I′)) nz′))

  colop-bounded← : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin n) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → x d ≤ x s + scale t (v c) → (s′ : ℤ) →
    (∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → (A · (elem d s c ᵀ)) (I a) (J b)) ≢ + 0 →
      score t h x (A · (elem d s c ᵀ)) I J ≤ s′) →
    ∀ (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0 →
      score t h x A I J ≤ s′
  colop-bounded← {m} {n} {k} t h x d s c A ne hd s′ bA I J nz =
    subst (λ z → z ≤ s′) (score-transpose t h x A I J)
      (rowop-bounded← t x h d s c (A ᵀ) ne hd s′ bB J I (subst (λ z → z ≢ + 0) (minor-transpose A I J) nz))
    where
      bB : ∀ (I′ : Fin k → Fin n) (J′ : Fin k → Fin m) → det (λ a b → (elem d s c · (A ᵀ)) (I′ a) (J′ b)) ≢ + 0 →
        score t x h (elem d s c · (A ᵀ)) I′ J′ ≤ s′
      bB I′ J′ nzB = subst (λ z → z ≤ s′) (score-col t h x d s c A J′ I′)
        (bA J′ I′ (subst (λ z → z ≢ + 0) (sym (col-det d s c A J′ I′)) nzB))

  colop-nonzero→ : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin n) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → x d ≤ x s + scale t (v c) →
    (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → (A · (elem d s c ᵀ)) (I a) (J b)) ≢ + 0) →
    ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0
  colop-nonzero→ {m} {n} {k} t h x d s c A ne hd (I , J , nz) with rowop-nonzero→ t x h d s c (A ᵀ) ne hd
    (J , I , subst (λ z → z ≢ + 0) (col-det d s c A I J) nz)
  ... | I″ , J″ , nzT = J″ , I″ , subst (λ z → z ≢ + 0) (sym (minor-transpose A J″ I″)) nzT

  colop-nonzero← : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin n) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → x d ≤ x s + scale t (v c) →
    (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0) →
    ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → (A · (elem d s c ᵀ)) (I a) (J b)) ≢ + 0
  colop-nonzero← {m} {n} {k} t h x d s c A ne hd (I , J , nz) with rowop-nonzero← t x h d s c (A ᵀ) ne hd
    (J , I , subst (λ z → z ≢ + 0) (minor-transpose A I J) nz)
  ... | I″ , J″ , nzT = J″ , I″ , subst (λ z → z ≢ + 0) (sym (col-det d s c A J″ I″)) nzT

  ------------------------------------------------------------------------
  -- Pivot invariance of the best score. The best score of a matrix M is the
  -- maximal score of its nonzero k-minors, obtained from `best-minor`.

  -- The score of a minor respects equal row and column index functions.
  score-resp : ∀ {m n k} t (h : Fin m → ℤ) (x : Fin n → ℤ) (M : Matrix m n)
    {I I′ : Fin k → Fin m} {J J′ : Fin k → Fin n} →
    (∀ a → I a ≡ I′ a) → (∀ b → J b ≡ J′ b) → score t h x M I J ≡ score t h x M I′ J′
  score-resp t h x M eI eJ = cong₂ _-_
    (cong₂ _+_ (wsum-cong (λ a → cong h (eI a))) (wsum-cong (λ b → cong x (eJ b))))
    (cong (λ z → scale t (v z)) (det-cong (λ a b → cong₂ M (eI a) (eJ b))))

  -- Two maximal nonzero minors have equal scores when A and E·A are related by an
  -- admissible row operation (E = elem d s c, hypothesis h d ≤ h s + t·v(c)).
  maxima-eq : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) →
    (I : Fin k → Fin m) (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0 →
    (∀ R C → det (λ a b → A (R a) (C b)) ≢ + 0 → score t h x A R C ≤ score t h x A I J) →
    (I′ : Fin k → Fin m) (J′ : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I′ a) (J′ b)) ≢ + 0 →
    (∀ R C → det (λ a b → (elem d s c · A) (R a) (C b)) ≢ + 0 →
      score t h x (elem d s c · A) R C ≤ score t h x (elem d s c · A) I′ J′) →
    score t h x A I J ≡ score t h x (elem d s c · A) I′ J′
  maxima-eq t h x d s c A ne hd I J nzA maxA I′ J′ nzE maxE =
    ZP.≤-antisym
      (rowop-bounded← t h x d s c A ne hd (score t h x (elem d s c · A) I′ J′) maxE I J nzA)
      (rowop-bounded→ t h x d s c A ne hd (score t h x A I J) maxA I′ J′ nzE)

  -- Equal best scores: `best-minor` returns a maximal nonzero minor, and the
  -- score of the matrix's best minor is well defined (`best-score`).
  best-score : ∀ {m n k} t (h : Fin m → ℤ) (x : Fin n → ℤ) (M : Matrix m n) →
    (∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → M (I a) (J b)) ≢ + 0) → ℤ
  best-score t h x M w = score t h x M (proj₁ r) (proj₁ (proj₂ r))
    where r = best-minor M _ (score t h x M) (score-resp t h x M) w

  -- Pivot invariance (row operation): the best scores of A and E·A are equal.
  rowop-best-score : ∀ {m n k} (t : ℕ) (h : Fin m → ℤ) (x : Fin n → ℤ) (d s : Fin m) (c : ℤ) (A : Matrix m n) →
    ¬ (d ≡ s) → h d ≤ h s + scale t (v c) →
    (wA : ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → A (I a) (J b)) ≢ + 0) →
    (wE : ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) → det (λ a b → (elem d s c · A) (I a) (J b)) ≢ + 0) →
    best-score t h x A wA ≡ best-score t h x (elem d s c · A) wE
  rowop-best-score {k = k} t h x d s c A ne hd wA wE =
    maxima-eq t h x d s c A ne hd
      (proj₁ rA) (proj₁ (proj₂ rA)) (proj₁ (proj₂ (proj₂ rA))) (proj₂ (proj₂ (proj₂ rA)))
      (proj₁ rE) (proj₁ (proj₂ rE)) (proj₁ (proj₂ (proj₂ rE))) (proj₂ (proj₂ (proj₂ rE)))
    where
      rA = best-minor A k (score t h x A) (score-resp t h x A) wA
      rE = best-minor (elem d s c · A) k (score t h x (elem d s c · A)) (score-resp t h x (elem d s c · A)) wE

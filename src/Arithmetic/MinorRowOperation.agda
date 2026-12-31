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
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; sum)
open import Matrix.Determinant ZP.+-*-commutativeRing using (Row; term; box; box-cong; D; det; rows-times; product-expansion)
open import Integer.Smith using (∣-sum)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Arithmetic.PrefixValuationBound using (wsum; zero-∣)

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


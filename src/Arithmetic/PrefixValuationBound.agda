{-# OPTIONS --safe --without-K #-}
-- Cofactor bound for weighted minor valuations (the inequality l_k ≤ g_k).
--
-- Fix an integer matrix A, column scores x and a valuation v on ℤ given by the powers pw w = p^w:
--     pw (v n) ∣ n,   and for n ≠ 0, pw w ∣ n implies w ≤ v n.
-- The score of a k-minor with rows I and independent columns J is  Σ_b x(J b) − v(det A_{I,J}).
-- `Reach k t` says that some k-minor with nonzero determinant has score ≥ t.
-- `descend`: if every nonzero k-minor has a column of score ≤ g, then Reach k t implies Reach (k−1) (t − g).
-- Equivalently D_k ≤ D_{k−1} + g, where D_k is the best k-minor score.
-- Proof. Move a column of score ≤ g to the front (alternation, `Arithmetic.AlternatingPosition`).
-- Expand along it. Some cofactor is nonzero with v(cofactor) ≤ v(minor) (`cofactor-valuation`: the
-- cofactor of least valuation has p^w dividing all cofactors, hence the minor). That cofactor is a
-- (k−1)-minor on the remaining columns.
-- Source: Murota, Discrete Convex Analysis, §5.2 (valuated matroids from minors); the exchange of
-- the lowest column is the expansion step of the greedy algorithm.
module Arithmetic.PrefixValuationBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; punchIn; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?; finToFun-funToFin)
open import Data.Fin.Base using (funToFin; finToFun)
open import Data.Vec.Base using (Vec; _∷_; tabulate; lookup; removeAt; insertAt)
open import Data.Vec.Properties using (insertAt-removeAt; insertAt-punchIn; lookup∘tabulate; tabulate∘lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; -_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣m⇒∣-m; 0∣⇒≡0; ∣-trans; divides; ∣n⇒∣m*n)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; D; D-alternating; det-cong)
open import Matrix.Determinant.Transpose ZP.+-*-commutativeRing using (det-transpose)
open import Matrix.LaplaceFirstRow ZP.+-*-commutativeRing using (det-first-row; minor; ep)
open import Integer.Smith using (∣-sum)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Arithmetic.AlternatingPosition using (move-front)
open import Arithmetic.MinorPermutation using (Pm)

-- A finite minimum among the elements satisfying a decidable predicate.
argmin : ∀ {k} (f : Fin k → ℕ) (P : Fin k → Set) → (∀ a → Dec (P a)) → ∃ P →
  ∃ λ a → P a × ∀ b → P b → f a ℕ.≤ f b
argmin {zero} f P dec (() , _)
argmin {suc k} f P dec (a , Pa) = go (any? (λ b → dec (fs b)))
  where
    go : Dec (∃ λ b → P (fs b)) → ∃ λ a → P a × ∀ b → P b → f a ℕ.≤ f b
    go (no none) = fz , zeroP , λ b Pb → least b Pb
      where
        zeroP : P fz
        zeroP = pick a Pa
          where pick : ∀ a → P a → P fz
                pick fz p = p
                pick (fs b) p = ⊥-elim (none (b , p))
        least : ∀ b → P b → f fz ℕ.≤ f b
        least fz _ = NP.≤-refl
        least (fs b) p = ⊥-elim (none (b , p))
    go (yes ex) with argmin (λ b → f (fs b)) (λ b → P (fs b)) (λ b → dec (fs b)) ex
    ... | (a′ , Pa′ , m) = choose (dec fz)
      where
        choose : Dec (P fz) → ∃ λ a → P a × ∀ b → P b → f a ℕ.≤ f b
        choose (no ¬P0) = fs a′ , Pa′ , λ { fz p → ⊥-elim (¬P0 p) ; (fs b) p → m b p }
        choose (yes P0) with NP.≤-total (f fz) (f (fs a′))
        ... | inj₁ le = fz , P0 , λ { fz _ → NP.≤-refl ; (fs b) p → NP.≤-trans le (m b p) }
        ... | inj₂ ge = fs a′ , Pa′ , λ { fz _ → ge ; (fs b) p → m b p }

-- Sum of a finite family of integers.
wsum : ∀ {k} → (Fin k → ℤ) → ℤ
wsum {zero} f = + 0
wsum {suc k} f = f fz + wsum (λ y → f (fs y))

-- Removing one summand.
wsum-punch : ∀ {k} (f : Fin (suc k) → ℤ) (q : Fin (suc k)) →
  wsum f ≡ f q + wsum (λ y → f (punchIn q y))
wsum-punch f fz = refl
wsum-punch {suc k} f (fs q) =
  trans (cong (λ z → f fz + z) (wsum-punch (λ y → f (fs y)) q))
    (trans (sym (ZP.+-assoc (f fz) (f (fs q)) R))
      (trans (cong (λ z → z + R) (ZP.+-comm (f fz) (f (fs q))))
        (ZP.+-assoc (f (fs q)) (f fz) R)))
  where R = wsum (λ y → f (fs (punchIn q y)))

arith : ∀ (t xq R g : ℤ) (vC vN : ℕ) → xq ℤ.≤ g → vC ℕ.≤ vN →
  t ℤ.≤ (xq + R) - + vN → t - g ℤ.≤ R - + vC
arith t xq R g vC vN xg cn sc = ZP.≤-trans (ZP.+-monoˡ-≤ (- g) sc)
  (ZP.≤-trans (ZP.≤-reflexive (alg xq R (+ vN) g))
    (ZP.≤-trans (ZP.+-monoˡ-≤ (R - + vN) (ZP.i≤j⇒i-j≤0 xg))
      (ZP.≤-trans (ZP.≤-reflexive (ZP.+-identityˡ _))
        (ZP.+-monoʳ-≤ R (ZP.neg-mono-≤ (ℤ.+≤+ cn))))))
  where
    alg : ∀ a b c d → (a + b - c) - d ≡ (a - d) + (b - c)
    alg = solve-∀

zero-∣ : ∀ h {x} → x ≡ + 0 → h ∣ x
zero-∣ h refl = divides (+ 0) (sym (ZP.*-zeroˡ h))

module _ (pw : ℕ → ℤ) (v : ℤ → ℕ)
  (pw-div : ∀ {w w′} → w ℕ.≤ w′ → pw w ∣ pw w′)
  (vdiv : ∀ n → pw (v n) ∣ n)
  (vmax : ∀ {n w} → n ≢ + 0 → pw w ∣ n → w ℕ.≤ v n) where

  -- Valuation is invariant under sign.
  v-neg : ∀ {n} → n ≢ + 0 → v (- n) ≡ v n
  v-neg {n} ne = NP.≤-antisym
    (vmax ne (subst (pw (v (- n)) ∣_) (ZP.neg-involutive n) (∣m⇒∣-m (vdiv (- n)))))
    (vmax (λ e → ne (ZP.neg-injective e)) (∣m⇒∣-m (vdiv n)))

  -- Some cofactor along the first row is nonzero with valuation at most that of the determinant.
  cofactor-valuation : ∀ {r} (N : Matrix (suc r) (suc r)) → det N ≢ + 0 →
    ∃ λ a → det (minor a N) ≢ + 0 × v (det (minor a N)) ℕ.≤ v (det N)
  cofactor-valuation {r} N ne = a* , nz* , vmax ne div
    where
      C : Fin (suc r) → ℤ
      C a = det (minor a N)

      term : Fin (suc r) → ℤ
      term a = ep (toℕ a) * (N fz a * C a)

      P : Fin (suc r) → Set
      P a = C a ≢ + 0

      dec : ∀ a → Dec (P a)
      dec a = ¬? (C a ZP.≟ + 0)

      ex : ∃ P
      ex with any? dec
      ... | yes e = e
      ... | no none = ⊥-elim (ne (trans (det-first-row N)
            (0∣⇒≡0 (∣-sum (+ 0) term (λ a → zero-∣ (+ 0) (zt a))))))
        where
          zt : ∀ a → term a ≡ + 0
          zt a with C a ZP.≟ + 0
          ... | yes z = trans (cong (λ y → ep (toℕ a) * (N fz a * y)) z)
                          (trans (cong (λ y → ep (toℕ a) * y) (ZP.*-zeroʳ (N fz a))) (ZP.*-zeroʳ (ep (toℕ a))))
          ... | no nz = ⊥-elim (none (a , nz))

      am : ∃ λ a → P a × ∀ b → P b → v (C a) ℕ.≤ v (C b)
      am = argmin (λ a → v (C a)) P dec ex

      a* = proj₁ am
      nz* = proj₁ (proj₂ am)
      least = proj₂ (proj₂ am)

      divC : ∀ a → pw (v (C a*)) ∣ C a
      divC a with C a ZP.≟ + 0
      ... | yes z = zero-∣ _ z
      ... | no nz = ∣-trans (pw-div (least a nz)) (vdiv (C a))

      div : pw (v (C a*)) ∣ det N
      div = subst (pw (v (C a*)) ∣_) (sym (det-first-row N))
        (∣-sum _ term (λ a → ∣n⇒∣m*n (ep (toℕ a)) (∣n⇒∣m*n (N fz a) (divC a))))

  -- Minor scores and the descent inequality.
  module Descent {m n : ℕ} (A : Matrix m n) (x : Fin n → ℤ) where

    mnr : ∀ {k} → (Fin k → Fin m) → (Fin k → Fin n) → ℤ
    mnr I J = det (λ a b → A (I a) (J b))

    -- Some k-minor with nonzero determinant has score at least t.
    Reach : ℕ → ℤ → Set
    Reach k t = ∃ λ (I : Fin k → Fin m) → ∃ λ (J : Fin k → Fin n) →
      mnr I J ≢ + 0 × t ℤ.≤ wsum (λ b → x (J b)) - + v (mnr I J)

    -- Sign changes preserve nonvanishing and valuation.
    Pm-v : ∀ {a b} → a ≢ + 0 → Pm a b → b ≢ + 0 × v b ≡ v a
    Pm-v ne (inj₁ refl) = ne , refl
    Pm-v {a} ne (inj₂ refl) = (λ e → ne (trans (cong -_ e) refl)) , sym (v-neg {n = _} (λ e → ne (trans (cong -_ e) refl)))

    -- Delete a specified column. The remaining minor can be chosen
    -- independently of the scores and of the scale of the valuation.
    drop-column : ∀ {r} (I : Fin (suc r) → Fin m) (J : Fin (suc r) → Fin n) →
      mnr I J ≢ + 0 → ∀ q → ∃ λ (I′ : Fin r → Fin m) →
        let J′ = λ y → J (punchIn q y) in
        mnr I′ J′ ≢ + 0 × v (mnr I′ J′) ℕ.≤ v (mnr I J)
    drop-column {r} I J ne q = I′ , nzC , vle
      where
        colAt : Fin n → Fin (suc r) → ℤ
        colAt y a = A (I a) y

        rs : Vec (Fin (suc r) → ℤ) (suc r)
        rs = tabulate (λ b → colAt (J b))

        lrs : ∀ b → lookup rs b ≡ colAt (J b)
        lrs b = lookup∘tabulate (λ b → colAt (J b)) b

        u = lookup rs q
        ws = removeAt rs q

        eqrs : insertAt ws q u ≡ rs
        eqrs = insertAt-removeAt rs q

        lws : ∀ y → lookup ws y ≡ lookup rs (punchIn q y)
        lws y = trans (sym (insertAt-punchIn ws q u y)) (cong (λ w → lookup w (punchIn q y)) eqrs)

        Q : Matrix (suc r) (suc r)
        Q = lookup (u ∷ ws)

        det-rows : D rs ≡ mnr I J
        det-rows = det-transpose (λ a b → A (I a) (J b))

        pm : Pm (D rs) (D (u ∷ ws))
        pm = subst (λ w → Pm (D w) (D (u ∷ ws))) eqrs (move-front (D-alternating (suc r)) u ws q)

        detQ : D (u ∷ ws) ≡ det Q
        detQ = cong D (sym (tabulate∘lookup (u ∷ ws)))

        ne′ : D rs ≢ + 0
        ne′ e = ne (trans (sym det-rows) e)

        nzQ : det Q ≢ + 0
        nzQ e = proj₁ (Pm-v ne′ pm) (trans detQ e)

        vQ : v (det Q) ≡ v (mnr I J)
        vQ = trans (cong v (sym detQ)) (trans (proj₂ (Pm-v ne′ pm)) (cong v det-rows))

        cv = cofactor-valuation Q nzQ
        a = proj₁ cv

        I′ : Fin r → Fin m
        I′ y = I (punchIn a y)
        J′ : Fin r → Fin n
        J′ y = J (punchIn q y)

        N : Matrix r r
        N y x′ = A (I′ y) (J′ x′)

        cc : ∀ x′ y → minor a Q x′ y ≡ N y x′
        cc x′ y = trans (cong (λ w → w (punchIn a y)) (lws x′))
                        (cong (λ w → w (punchIn a y)) (lrs (punchIn q x′)))

        detC : det (minor a Q) ≡ mnr I′ J′
        detC = trans (det-cong {M = minor a Q} {N = λ x′ y → N y x′} cc) (det-transpose N)

        nzC : mnr I′ J′ ≢ + 0
        nzC e = proj₁ (proj₂ cv) (trans detC e)

        vle : v (mnr I′ J′) ℕ.≤ v (mnr I J)
        vle = subst₂ ℕ._≤_ (cong v detC) vQ (proj₂ (proj₂ cv))

    descend : ∀ {r} g → (∀ (I : Fin (suc r) → Fin m) (J : Fin (suc r) → Fin n) →
        mnr I J ≢ + 0 → ∃ λ q → x (J q) ℤ.≤ g) →
      ∀ {t} → Reach (suc r) t → Reach r (t - g)
    descend {r} g low {t} (I , J , ne , sc) = I′ , J′ , nzC , final
      where
        q = proj₁ (low I J ne)
        xq = proj₂ (low I J ne)

        J′ = λ y → J (punchIn q y)
        picked = drop-column I J ne q
        I′ = proj₁ picked
        nzC = proj₁ (proj₂ picked)
        vle = proj₂ (proj₂ picked)

        split : wsum (λ b → x (J b)) ≡ x (J q) + wsum (λ y → x (J′ y))
        split = wsum-punch (λ b → x (J b)) q

        final : t - g ℤ.≤ wsum (λ y → x (J′ y)) - + v (mnr I′ J′)
        final = arith t (x (J q)) (wsum (λ y → x (J′ y))) g (v (mnr I′ J′)) (v (mnr I J)) xq vle
                  (subst (λ z → t ℤ.≤ z - + v (mnr I J)) split sc)

  -- Among the determinants of a fixed column selection J, some nonzero one has valuation at most v d,
  -- where d is a greatest common divisor of all of them (d ≠ 0).
  least-minor : ∀ {m k n} (A : Matrix m n) (J : Fin k → Fin n) (d : ℤ) → d ≢ + 0 →
    (∀ (I : Fin k → Fin m) → d ∣ det (λ a b → A (I a) (J b))) →
    (∀ h → (∀ (I : Fin k → Fin m) → h ∣ det (λ a b → A (I a) (J b))) → h ∣ d) →
    ∃ λ (I : Fin k → Fin m) → det (λ a b → A (I a) (J b)) ≢ + 0 × v (det (λ a b → A (I a) (J b))) ℕ.≤ v d
  least-minor {m} {k} A J d dne _ greatest = I* , nz , vmax dne (greatest (pw w) divAll)
    where
      mn : (Fin k → Fin m) → ℤ
      mn I = det (λ a b → A (I a) (J b))

      Pt : Fin (m ℕ.^ k) → Set
      Pt t = mn (finToFun t) ≢ + 0

      dec : ∀ t → Dec (Pt t)
      dec t = ¬? (mn (finToFun t) ZP.≟ + 0)

      back : ∀ I → mn (finToFun (funToFin I)) ≡ mn I
      back I = det-cong (λ a b → cong (λ z → A z (J b)) (finToFun-funToFin I a))

      ex : ∃ Pt
      ex with any? dec
      ... | yes e = e
      ... | no none = ⊥-elim (dne (0∣⇒≡0 (greatest (+ 0) (λ I → zero-∣ (+ 0) (zero-min I)))))
        where zero-min : ∀ I → mn I ≡ + 0
              zero-min I with mn I ZP.≟ + 0
              ... | yes z = z
              ... | no nz = ⊥-elim (none (funToFin I , λ e → nz (trans (sym (back I)) e)))

      am = argmin (λ t → v (mn (finToFun t))) Pt dec ex
      t* = proj₁ am
      I* = finToFun t*
      nz = proj₁ (proj₂ am)
      w = v (mn I*)

      divAll : ∀ I → pw w ∣ mn I
      divAll I with mn I ZP.≟ + 0
      ... | yes z = zero-∣ _ z
      ... | no nzI = subst (pw w ∣_) (back I)
            (∣-trans (pw-div (proj₂ (proj₂ am) (funToFin I) (λ e → nzI (trans (sym (back I)) e))))
                     (vdiv (mn (finToFun (funToFin I)))))

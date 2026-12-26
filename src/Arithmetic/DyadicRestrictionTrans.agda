{-# OPTIONS --safe --without-K #-}
-- Amplification of the dyadic errors of Definition 5.1 by restriction maps of bounded height.
--
-- Transitivity of ⪯M (`Arithmetic.DyadicRestriction`) applies the maps of the outer comparison to the error
-- terms Gₙ and Lₙ of the inner one. Let As : Maps es ds have entries of height ≤ h (`HtMaps h As`), let
-- r = length ds, and let every leg dimension of ds be ≤ 2^s (`Dims s ds`). Then:
--     additivity   act As (S + T) = act As S + act As T                                       (`act-+`, `act-split`)
--     divisible    entries of T in 2^(r·h + j) ℤ  ⇒  entries of act As T in 2^j ℤ                 (`Div2-act`)
--     small        |T i| ≤ 2^-(r·(s+h) + j)  ⇒  |act As T j′| ≤ 2^-j                             (`Small-act`)
--     both         the two above with the common exponent r·(s+h) + j                              (`Err-act`)
-- Each entry of a product of r map entries has denominator 2^(r·h) (loss r·h for divisibility) and absolute value
-- ≤ 2^(r·h); a sum over the ≤ 2^(r·s) index tuples adds r·s. With h and s linear in n, both losses are linear in n,
-- so an inner rate c′ ≥ c + r·K absorbs them. Not proved here: ⪯M-transitivity, which also needs the action of
-- block-diagonal maps on `copies` (`dsumMaps`, see `Arithmetic.HeightBoundedRestriction`).
module Arithmetic.DyadicRestrictionTrans where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Unnormalised.Base using (mkℚᵘ; *≤*; *<*)
import Data.Rational.Unnormalised.Properties as UP
import Data.Integer.Properties as ZP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeRing; CommutativeMonoid)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (Div2; Small)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; Small-zero)
open import Tensor.Finite CS
import Algebra.Solver.CommutativeMonoid (CommutativeRing.*-commutativeMonoid QP.+-*-commutativeRing) as MulS
import Algebra.Solver.CommutativeMonoid (CommutativeRing.+-commutativeMonoid QP.+-*-commutativeRing) as AddS

private
  variable
    ds es : Shape

------------------------------------------------------------------------
-- Additivity

sum-+ : ∀ n (f g : Fin n → ℚ) → sum {n} (λ i → f i ℚ.+ g i) ≡ sum {n} f ℚ.+ sum {n} g
sum-+ zero    f g = sym (QP.+-identityˡ 0ℚ)
sum-+ (suc n) f g = trans (cong ((f Fin.zero ℚ.+ g Fin.zero) ℚ.+_) (sum-+ n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
  (AddS.solve 4 (λ a b c d → ((a AddS.⊕ b) AddS.⊕ (c AddS.⊕ d)) , ((a AddS.⊕ c) AddS.⊕ (b AddS.⊕ d)) )
     refl (f Fin.zero) (g Fin.zero) (sum {n} (λ i → f (Fin.suc i))) (sum {n} (λ i → g (Fin.suc i))))

-- `act As` is additive.
act-+ : ∀ {es ds} (As : Maps es ds) (S T : Tensor ds) →
  act As (λ i → S i ℚ.+ T i) ≈ᵗ (λ j → act As S j ℚ.+ act As T j)
act-+ []       S T tt = refl
act-+ (_∷_ {d = d} A As) S T (j , js) =
  trans (sum-cong-≋ {d} (λ i → trans (cong (A j i ℚ.*_) (act-+ As (tail-at S i) (tail-at T i) js))
                                     (QP.*-distribˡ-+ (A j i) _ _)))
        (sum-+ d (λ i → A j i ℚ.* act As (tail-at S i) js) (λ i → A j i ℚ.* act As (tail-at T i) js))

------------------------------------------------------------------------
-- Divisible errors

Div2-+ : ∀ {k a b} → Div2 k a → Div2 k b → Div2 k (a ℚ.+ b)
Div2-+ {k} (z , e) (w , e′) = z ℤ.+ w ,
  trans (cong₂ ℚ._+_ e e′) (trans (sym (QP.*-distribˡ-+ (P k) (ι z) (ι w))) (cong (P k ℚ.*_) (sym (+-homo z w))))

Div2-sum : ∀ {k} n {f : Fin n → ℚ} → (∀ i → Div2 k (f i)) → Div2 k (sum {n} f)
Div2-sum         zero    d = Div2-zero _
Div2-sum {k} (suc n) {f} d = Div2-+ {k} (d Fin.zero) (Div2-sum {k} n {λ i → f (Fin.suc i)} (λ i → d (Fin.suc i)))

-- A dyadic entry of height h divides the denominator 2^h.
Div2-* : ∀ {h j A y} → Ht h A → Div2 (h +ₙ j) y → Div2 j (A ℚ.* y)
Div2-* {h} {j} {A} {y} (m , _ , eA) (z , ey) = m ℤ.* z ,
  trans (cong (A ℚ.*_) ey)
  (trans (cong (λ t → A ℚ.* (t ℚ.* ι z)) (P-+ h j))
  (trans (MulS.solve 4 (λ a p q x → (a MulS.⊕ ((p MulS.⊕ q) MulS.⊕ x)) , (q MulS.⊕ ((p MulS.⊕ a) MulS.⊕ x))) refl A (P h) (P j) (ι z))
  (trans (cong (λ t → P j ℚ.* (t ℚ.* ι z)) (sym eA))
         (cong (P j ℚ.*_) (sym (*-homo m z))))))

private
  budget : ∀ r h j → (h +ₙ r ×ₙ h) +ₙ j ≡ r ×ₙ h +ₙ (h +ₙ j)
  budget r h j = solve 3 (λ r h j → (h :+ r :* h) :+ j := r :* h :+ (h :+ j)) refl r h j

-- Acting by r legs of height ≤ h costs r·h in the divisibility exponent.
Div2-act : ∀ {es ds h} {As : Maps es ds} → HtMaps h As → ∀ {j} {T : Tensor ds} →
  (∀ is → Div2 (length ds ×ₙ h +ₙ j) (T is)) → ∀ js → Div2 j (act As T js)
Div2-act []         d tt = d tt
Div2-act {ds = d ∷ ds} {h = h} (hA ∷ hAs) {j} {T} dT (j′ , js) =
  Div2-sum d (λ i → Div2-* (hA j′ i)
    (Div2-act hAs {h +ₙ j} {tail-at T i} (λ is → subst (λ k → Div2 k (T (i , is))) (budget (length ds) h j) (dT (i , is))) js))

-- Dividing the exponent: 2^(a+b) ℤ ⊆ 2^a ℤ.
Div2-weaken : ∀ {a b y} → Div2 (a +ₙ b) y → Div2 a y
Div2-weaken {a} {b} {y} (z , e) = ℤ.+ (2 ^ b) ℤ.* z ,
  trans e (trans (cong (ℚ._* ι z) (P-+ a b))
    (trans (MulS.solve 3 (λ p q x → ((p MulS.⊕ q) MulS.⊕ x) , (p MulS.⊕ (q MulS.⊕ x))) refl (P a) (P b) (ι z))
           (cong (P a ℚ.*_) (sym (trans (*-homo (ℤ.+ (2 ^ b)) z) (cong (ℚ._* ι z) (ι-P b)))))))

------------------------------------------------------------------------
-- Small errors

private
  ι-pos : ∀ {a} → 0 ℕ.< a → 0ℚ ℚ.< ι (ℤ.+ a)
  ι-pos {a} lt = QP.toℚᵘ-cancel-< (UP.<-respˡ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ 0) 0)))
    (UP.<-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ a) 0)))
      (*<* (subst₂ ℤ._<_ (sym (ZP.*-identityʳ (ℤ.+ 0))) (sym (ZP.*-identityʳ (ℤ.+ a))) (ℤ.+<+ lt)))))

  ι-mono : ∀ {a b} → a ≤ b → ι (ℤ.+ a) ℚ.≤ ι (ℤ.+ b)
  ι-mono {a} {b} le = QP.toℚᵘ-cancel-≤ (UP.≤-respˡ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ a) 0)))
    (UP.≤-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ b) 0)))
      (*≤* (subst₂ ℤ._≤_ (sym (ZP.*-identityʳ (ℤ.+ a))) (sym (ZP.*-identityʳ (ℤ.+ b))) (ℤ.+≤+ le))))) 

  abs-ι : ∀ z → ℚ.∣ ι z ∣ ≡ ι (ℤ.+ ℤ.∣ z ∣)
  abs-ι z = QP.toℚᵘ-injective (UP.≃-trans (QP.toℚᵘ-homo-∣-∣ (ι z))
    (UP.≃-trans (UP.∣-∣-cong (QP.toℚᵘ-fromℚᵘ (mkℚᵘ z 0)))
      (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ ℤ.∣ z ∣) 0)))))

  P-pos : ∀ k → 0ℚ ℚ.< P k
  P-pos k = subst (0ℚ ℚ.<_) (ι-P k) (ι-pos (NP.m^n>0 2 k))

  0≤P : ∀ k → 0ℚ ℚ.≤ P k
  0≤P k = QP.<⇒≤ (P-pos k)

  mulMono : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → r ℚ.* p ℚ.≤ r ℚ.* q
  mulMono {r} 0≤r le = QP.*-monoˡ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le

  mulMonoʳ : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → p ℚ.* r ℚ.≤ q ℚ.* r
  mulMonoʳ {r} 0≤r le = QP.*-monoʳ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le

  cancelPos : ∀ {r p q} → 0ℚ ℚ.< r → r ℚ.* p ℚ.≤ r ℚ.* q → p ℚ.≤ q
  cancelPos {r} 0<r le = QP.*-cancelˡ-≤-pos r {{ℚ.positive 0<r}} le

-- An entry of height h has absolute value at most 2^h.
Ht-abs : ∀ {h A} → Ht h A → ℚ.∣ A ∣ ℚ.≤ P h
Ht-abs {h} {A} (m , le , e) = cancelPos (P-pos h) step
  where
  lhs : P h ℚ.* ℚ.∣ A ∣ ≡ ι (ℤ.+ ℤ.∣ m ∣)
  lhs = trans (cong (ℚ._* ℚ.∣ A ∣) (sym (QP.0≤p⇒∣p∣≡p (0≤P h))))
        (trans (sym (QP.∣p*q∣≡∣p∣*∣q∣ (P h) A)) (trans (cong ℚ.∣_∣ (sym e)) (abs-ι m)))
  step : P h ℚ.* ℚ.∣ A ∣ ℚ.≤ P h ℚ.* P h
  step = subst₂ ℚ._≤_ (sym lhs) (trans (ι-P (h +ₙ h)) (P-+ h h)) (ι-mono le)

abs-sum : ∀ n (f : Fin n → ℚ) → ℚ.∣ sum {n} f ∣ ℚ.≤ sum {n} (λ i → ℚ.∣ f i ∣)
abs-sum zero    f = QP.≤-reflexive (QP.0≤p⇒∣p∣≡p QP.≤-refl)
abs-sum (suc n) f = QP.≤-trans (QP.∣p+q∣≤∣p∣+∣q∣ (f Fin.zero) (sum {n} (λ i → f (Fin.suc i))))
  (QP.+-mono-≤ {ℚ.∣ f Fin.zero ∣} {ℚ.∣ f Fin.zero ∣} QP.≤-refl (abs-sum n (λ i → f (Fin.suc i))))

sum-mono : ∀ n (f g : Fin n → ℚ) → (∀ i → f i ℚ.≤ g i) → sum {n} f ℚ.≤ sum {n} g
sum-mono zero    f g h = QP.≤-refl
sum-mono (suc n) f g h = QP.+-mono-≤ (h Fin.zero) (sum-mono n (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i)) (λ i → h (Fin.suc i)))

-- n terms, each at most 1, sum to at most n.
sum-count : ∀ n (f : Fin n → ℚ) → (∀ i → f i ℚ.≤ 1ℚ) → sum {n} f ℚ.≤ ι (ℤ.+ n)
sum-count zero    f h = QP.≤-refl
sum-count (suc n) f h = QP.≤-trans (QP.+-mono-≤ (h Fin.zero) (sum-count n (λ i → f (Fin.suc i)) (λ i → h (Fin.suc i))))
  (QP.≤-reflexive (sym (+-homo (ℤ.+ 1) (ℤ.+ n))))

-- One leg: the sum of d ≤ 2^s products of an entry of height h and a small error.
Small-leg : ∀ {h j s d} {a y : Fin d → ℚ} → d ≤ 2 ^ s → (∀ i → Ht h (a i)) →
  (∀ i → Small (s +ₙ (h +ₙ j)) (y i)) → Small j (sum {d} (λ i → a i ℚ.* y i))
Small-leg {h} {j} {s} {d} {a} {y} dle ha hy =
  QP.≤-trans (mulMono (0≤P j) (abs-sum d t))
  (QP.≤-trans (QP.≤-reflexive (*-distribˡ-sum {d} (P j) (λ i → ℚ.∣ t i ∣)))
  (QP.≤-trans (sum-mono d (λ i → P j ℚ.* ℚ.∣ t i ∣) u termB) sumu≤1))
  where
  t : Fin d → ℚ
  t i = a i ℚ.* y i
  u : Fin d → ℚ
  u i = P (h +ₙ j) ℚ.* ℚ.∣ y i ∣
  eqU : ∀ i → P j ℚ.* (P h ℚ.* ℚ.∣ y i ∣) ≡ u i
  eqU i = trans (MulS.solve 3 (λ p q x → (p MulS.⊕ (q MulS.⊕ x)) , ((q MulS.⊕ p) MulS.⊕ x)) refl (P j) (P h) ℚ.∣ y i ∣)
                (cong (ℚ._* ℚ.∣ y i ∣) (sym (P-+ h j)))
  termB : ∀ i → P j ℚ.* ℚ.∣ t i ∣ ℚ.≤ u i
  termB i = QP.≤-trans (QP.≤-reflexive (cong (P j ℚ.*_) (QP.∣p*q∣≡∣p∣*∣q∣ (a i) (y i))))
    (QP.≤-trans (mulMono (0≤P j) (mulMonoʳ (QP.0≤∣p∣ (y i)) (Ht-abs (ha i)))) (QP.≤-reflexive (eqU i)))
  su : ∀ i → P s ℚ.* u i ℚ.≤ 1ℚ
  su i = QP.≤-trans (QP.≤-reflexive (trans (sym (Q.*-assoc (P s) (P (h +ₙ j)) ℚ.∣ y i ∣))
                                           (cong (ℚ._* ℚ.∣ y i ∣) (sym (P-+ s (h +ₙ j)))))) (hy i)
  sumu≤1 : sum {d} u ℚ.≤ 1ℚ
  sumu≤1 = cancelPos (P-pos s)
    (QP.≤-trans (QP.≤-reflexive (*-distribˡ-sum {d} (P s) u))
    (QP.≤-trans (sum-count d (λ i → P s ℚ.* u i) su)
    (QP.≤-trans (ι-mono dle) (QP.≤-reflexive (trans (ι-P s) (sym (Q.*-identityʳ (P s))))))))

private
  budgetS : ∀ r h s j → ((s +ₙ h) +ₙ r ×ₙ (s +ₙ h)) +ₙ j ≡ r ×ₙ (s +ₙ h) +ₙ (s +ₙ (h +ₙ j))
  budgetS r h s j = solve 4 (λ r h s j → ((s :+ h) :+ r :* (s :+ h)) :+ j := r :* (s :+ h) :+ (s :+ (h :+ j))) refl r h s j

-- Acting by r legs of height ≤ h on tensors whose legs have dimension ≤ 2^s costs r·(s+h) in the smallness exponent.
Small-act : ∀ {es ds h s} {As : Maps es ds} → HtMaps h As → Dims s ds → ∀ {j} {T : Tensor ds} →
  (∀ is → Small (length ds ×ₙ (s +ₙ h) +ₙ j) (T is)) → ∀ js → Small j (act As T js)
Small-act []         _            d tt = d tt
Small-act {ds = d ∷ ds} {h = h} {s = s} (_∷_ {A = A} hA hAs) (dle ∷ dims) {j} {T} dT (j′ , js) =
  Small-leg {h} {j} {s} {d} {A j′} dle (hA j′)
    (λ i → Small-act hAs dims {s +ₙ (h +ₙ j)} {tail-at T i}
             (λ is → subst (λ k → Small k (T (i , is))) (budgetS (length ds) h s j) (dT (i , is))) js)

------------------------------------------------------------------------
-- Both error classes at once

private
  budgetD : ∀ r h s j → r ×ₙ (s +ₙ h) +ₙ j ≡ (r ×ₙ h +ₙ j) +ₙ r ×ₙ s
  budgetD r h s j = solve 4 (λ r h s j → r :* (s :+ h) :+ j := (r :* h :+ j) :+ r :* s) refl r h s j

-- If every entry of G is in 2^k ℤ and every entry of L has |·| ≤ 2^(-k) for k = r·(s+h) + j,
-- then act As G has entries in 2^j ℤ and act As L has |·| ≤ 2^(-j).
-- Here r = length ds, every leg dimension is ≤ 2^s, and every map entry has height ≤ h.
Err-act : ∀ {es ds h s j} {As : Maps es ds} → HtMaps h As → Dims s ds → {G L : Tensor ds} →
  (∀ is → Div2 (length ds ×ₙ (s +ₙ h) +ₙ j) (G is)) → (∀ is → Small (length ds ×ₙ (s +ₙ h) +ₙ j) (L is)) →
  ∀ js → Div2 j (act As G js) × Small j (act As L js)
Err-act {ds = ds} {h = h} {s = s} {j = j} hAs dims {G} {L} dG dL js =
  Div2-act hAs {j} {G} (λ is → Div2-weaken {length ds ×ₙ h +ₙ j} {length ds ×ₙ s} {G is}
    (subst (λ k → Div2 k (G is)) (budgetD (length ds) h s j) (dG is))) js ,
  Small-act hAs dims dL js

-- Applying a restriction to a split X = P + (G + L) splits the image.
act-split : ∀ {es ds} (As : Maps es ds) {X Pₙ G L : Tensor ds} →
  (∀ is → X is ≡ Pₙ is ℚ.+ (G is ℚ.+ L is)) → ∀ js →
  act As X js ≡ act As Pₙ js ℚ.+ (act As G js ℚ.+ act As L js)
act-split As {Pₙ = Pₙ} {G} {L} e js =
  trans (act-cong {As = As} ≋ᵐ-refl e js)
  (trans (act-+ As Pₙ (λ is → G is ℚ.+ L is) js)
         (cong (act As Pₙ js ℚ.+_) (act-+ As G L js)))

{-# OPTIONS --safe --without-K #-}
-- Smallness of m copies. Entries of `copies m T` are 0 or entries of T, and at most m of them are added
-- (`Small-copies`): if P(s+j)·|T i| ≤ 1 and m ≤ 2^s, then P j·|copies m T x| ≤ 1.
module Arithmetic.DyadicRestrictionSmallCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
import Data.Nat.Properties as NP
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Unnormalised.Base using (mkℚᵘ; *≤*; *<*)
import Data.Rational.Unnormalised.Properties as UP
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.IntegerRational using (ι; +-homo)
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc; Small)
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionCopiesDiv2 using (Sel-pres; SelMaps-left; SelMaps-right)
open import Tensor.Finite CS
open import Tensor.Legwise using (module Ops)
open Ops CS using (direct)

-- Order helpers on ℚ, reused by clients.
ι-mono : ∀ {a b} → a ≤ b → ι (ℤ.+ a) ℚ.≤ ι (ℤ.+ b)
ι-mono {a} {b} le = QP.toℚᵘ-cancel-≤ (UP.≤-respˡ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ a) 0)))
  (UP.≤-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ b) 0)))
    (*≤* (subst₂ ℤ._≤_ (sym (ZP.*-identityʳ (ℤ.+ a))) (sym (ZP.*-identityʳ (ℤ.+ b))) (ℤ.+≤+ le))))) 

mulMono : ∀ {r p q} → 0ℚ ℚ.≤ r → p ℚ.≤ q → r ℚ.* p ℚ.≤ r ℚ.* q
mulMono {r} 0≤r le = QP.*-monoˡ-≤-nonNeg r {{ℚ.nonNegative 0≤r}} le

-- P k·|q| ≤ c.
Bnd : ℕ → ℕ → ℚ → Set
Bnd k c q = P k ℚ.* ℚ.∣ q ∣ ℚ.≤ ι (ℤ.+ c)

0≤P : ∀ k → 0ℚ ℚ.≤ P k
0≤P k = subst (0ℚ ℚ.≤_) (ι-P k) (ι-mono {0} {2 ^ k} ℕ.z≤n)

0≤ι : ∀ c → 0ℚ ℚ.≤ ι (ℤ.+ c)
0≤ι c = ι-mono {0} {c} ℕ.z≤n

Bnd-0 : ∀ k c → Bnd k c 0ℚ
Bnd-0 k c = QP.≤-trans (QP.≤-reflexive (QP.*-zeroʳ (P k))) (0≤ι c)

B-+ : ∀ k {a b x y} → Bnd k a x → Bnd k b y → Bnd k (a +ₙ b) (x ℚ.+ y)
B-+ k {a} {b} {x} {y} bx by =
  QP.≤-trans (mulMono (0≤P k) (QP.∣p+q∣≤∣p∣+∣q∣ x y))
  (QP.≤-trans (QP.≤-reflexive (QP.*-distribˡ-+ (P k) ℚ.∣ x ∣ ℚ.∣ y ∣))
  (QP.≤-trans (QP.+-mono-≤ bx by) (QP.≤-reflexive (sym (+-homo (ℤ.+ a) (ℤ.+ b))))))

Bnd-copies : ∀ {k ds} m {T : Tensor ds} → (∀ is → Bnd k 1 (T is)) → ∀ is → Bnd k m (copies m T is)
Bnd-copies         zero    bT is = Bnd-0 _ 0
Bnd-copies {k} {ds} (suc m) {T} bT is =
    (B-+ k {1} {m} (Sel-pres (Bnd k 1) (Bnd-0 k 1) (SelMaps-left (zipSuc ds m)) bT is)
                   (Sel-pres (Bnd k m) (Bnd-0 k m) (SelMaps-right (zipSuc ds m)) (Bnd-copies m bT) is))

ι-pos : ∀ {a} → 0 ℕ.< a → 0ℚ ℚ.< ι (ℤ.+ a)
ι-pos {a} lt = QP.toℚᵘ-cancel-< (UP.<-respˡ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ 0) 0)))
  (UP.<-respʳ-≃ (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (mkℚᵘ (ℤ.+ a) 0)))
    (*<* (subst₂ ℤ._<_ (sym (ZP.*-identityʳ (ℤ.+ 0))) (sym (ZP.*-identityʳ (ℤ.+ a))) (ℤ.+<+ lt)))))

cancelPos : ∀ {r p q} → 0ℚ ℚ.< r → r ℚ.* p ℚ.≤ r ℚ.* q → p ℚ.≤ q
cancelPos {r} 0<r le = QP.*-cancelˡ-≤-pos r {{ℚ.positive 0<r}} le

P-pos : ∀ k → 0ℚ ℚ.< P k
P-pos k = subst (0ℚ ℚ.<_) (ι-P k) (ι-pos (NP.m^n>0 2 k))

-- m ≤ 2^s copies of entries with |·| ≤ 2^-(s+j) have |·| ≤ 2^-j.
Small-copies : ∀ {s j ds} m {T : Tensor ds} → m ≤ 2 ^ s → (∀ is → Small (s +ₙ j) (T is)) →
  ∀ is → Small j (copies m T is)
Small-copies {s} {j} m {T} mle sT is = cancelPos (P-pos s)
  (QP.≤-trans (QP.≤-reflexive (sym (trans (cong (λ w → w ℚ.* ℚ.∣ copies m T is ∣) (P-+ s j)) (QP.*-assoc (P s) (P j) ℚ.∣ copies m T is ∣))))
  (QP.≤-trans (Bnd-copies {s +ₙ j} m sT is)
  (QP.≤-trans (ι-mono mle) (QP.≤-reflexive (trans (ι-P s) (sym (QP.*-identityʳ (P s))))))))

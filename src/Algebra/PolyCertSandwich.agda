{-# OPTIONS --safe --without-K #-}
-- A cone interval carries a nonnegative multiplier as well as both
-- endpoint inequalities. This lets unrelated factors be multiplied.
module Algebra.PolyCertSandwich where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Algebra.PolyCertCone using (Cone; Nn; add; mulN; resp; nn-nat; nn-mul; nn-add; nn-resp; zero-cone)
open import Algebra.PolyCertLeaf using (cancel-+)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Level using (_⊔_)

module _ {c ℓ} (K : CommutativeRing c ℓ) {I : Set} (x : I → CommutativeRing.Carrier K)
         {Γ : CommutativeRing.Carrier K → Set (c ⊔ ℓ)} where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (x[y-z]≈xy-xz; -‿anti-homo-+)
  private
    nat = natCast commutativeSemiring
    C = Cone K x Γ
    open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (medial)

  chain : ∀ {a b d} → C (a - b) → C (b - d) → C (a - d)
  chain {a} {b} {d} p q = resp (cancel-+ K x a b d) (add p q)

  scale-gap : ∀ {a b d k} → Nn K x d k → C (a - b) → C (d * a - d * b)
  scale-gap {a} {b} {d} n p = resp (x[y-z]≈xy-xz d a b) (mulN n p)

  private
    plus-gap : ∀ {a b u v} → C (a - b) → C (u - v) → C ((a + u) - (b + v))
    plus-gap {a} {b} {u} {v} p q =
      resp (trans (medial a (- b) u (- v))
        (+-congˡ (trans (+-comm (- b) (- v)) (sym (-‿anti-homo-+ b v))))) (add p q)

    times-gap : ∀ {a b u v k j} → Nn K x a k → Nn K x v j →
                C (a - b) → C (u - v) → C (a * u - b * v)
    times-gap {a} {b} {u} {v} na nv p q = chain (scale-gap na q)
      (resp (+-cong (*-comm v a) (-‿cong (*-comm v b))) (scale-gap nv p))

  record Sandwich (l : ℕ) (a : Carrier) (u : ℕ) : Set (c ⊔ ℓ) where
    constructor wrap
    field
      mass : ℕ
      positive : Nn K x a mass
      lower : C (a - nat l)
      upper : C (nat u - a)

  change : ∀ {a b l u} → a ≈ b → Sandwich l a u → Sandwich l b u
  change e (wrap m n lo hi) = wrap m (nn-resp e n) (resp (+-congʳ e) lo) (resp (+-congˡ (-‿cong e)) hi)

  exact : ∀ k → Sandwich k (nat k) k
  exact k = wrap k (nn-nat k) z z
    where
    z : C (nat k - nat k)
    z = resp (sym (-‿inverseʳ (nat k))) (zero-cone K x)

  plus-box : ∀ {l a u m b v} → Sandwich l a u → Sandwich m b v →
             Sandwich (l +ₙ m) (a + b) (u +ₙ v)
  plus-box {l} {_} {u} {m} {_} {v} (wrap i n lo hi) (wrap j n′ lo′ hi′) =
    wrap (i +ₙ j) (nn-add n n′)
      (resp (+-congˡ (-‿cong (sym (natCast-+ commutativeSemiring l m)))) (plus-gap lo lo′))
      (resp (+-congʳ (sym (natCast-+ commutativeSemiring u v))) (plus-gap hi hi′))

  times-box : ∀ {l a u m b v} → Sandwich l a u → Sandwich m b v →
              Sandwich (l *ₙ m) (a * b) (u *ₙ v)
  times-box {l} {_} {u} {m} {_} {v} (wrap i n lo hi) (wrap j n′ lo′ hi′) =
    wrap (i *ₙ j) (nn-mul n n′)
      (resp (+-congˡ (-‿cong (sym (natCast-* commutativeSemiring l m)))) (times-gap n (nn-nat m) lo lo′))
      (resp (+-congʳ (sym (natCast-* commutativeSemiring u v))) (times-gap (nn-nat u) n′ hi hi′))

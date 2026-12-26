{-# OPTIONS --safe --without-K #-}
-- Selector matrices: a restriction by 0/1 matrices whose rows have at most one entry 1.
--
-- A matrix is a selector (`Sel`) when each row is zero or a row of the identity. Selectors are closed under
-- products and block-diagonal sums, and their entries have height 0, so a composite of any number of selectors
-- has height 0 (`HtRestricts` composition would add log₂ of the middle dimension at each step).
module Arithmetic.DyadicRestrictionCoc where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; nothing; just)
import Data.Maybe.Base as Maybe
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
import Data.Fin.Base as Fin
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts; restricts-trans)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)
open import Arithmetic.DyadicRestrictionCopies using (dsum-act)
import Matrix.Base (CommutativeSemiring.semiring CS) as MB
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (vcat; hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; fin-cases)
open import Matrix.DirectSum QP.+-*-commutativeRing using (dsum; Zm)

------------------------------------------------------------------------
-- Identity rows

I-↑ˡ-↑ˡ : ∀ {p} q (a b : Fin p) → I {p +ₙ q} (a ↑ˡ q) (b ↑ˡ q) ≡ I a b
I-↑ˡ-↑ˡ q Fin.zero    Fin.zero    = refl
I-↑ˡ-↑ˡ q Fin.zero    (Fin.suc b) = refl
I-↑ˡ-↑ˡ q (Fin.suc a) Fin.zero    = refl
I-↑ˡ-↑ˡ q (Fin.suc a) (Fin.suc b) = I-↑ˡ-↑ˡ q a b

I-↑ˡ-↑ʳ : ∀ p {q} (a : Fin p) (b : Fin q) → I {p +ₙ q} (a ↑ˡ q) (p ↑ʳ b) ≡ 0ℚ
I-↑ˡ-↑ʳ (suc p) Fin.zero    b = refl
I-↑ˡ-↑ʳ (suc p) (Fin.suc a) b = I-↑ˡ-↑ʳ p a b

I-↑ʳ-↑ˡ : ∀ p {q} (a : Fin p) (b : Fin q) → I {p +ₙ q} (p ↑ʳ b) (a ↑ˡ q) ≡ 0ℚ
I-↑ʳ-↑ˡ (suc p) Fin.zero    b = refl
I-↑ʳ-↑ˡ (suc p) (Fin.suc a) b = I-↑ʳ-↑ˡ p a b

I-↑ʳ-↑ʳ : ∀ p {q} (a b : Fin q) → I {p +ₙ q} (p ↑ʳ a) (p ↑ʳ b) ≡ I a b
I-↑ʳ-↑ʳ zero    a b = refl
I-↑ʳ-↑ʳ (suc p) a b = I-↑ʳ-↑ʳ p a b

-- The row selected by an optional index.
rowOf : ∀ {n} → Maybe (Fin n) → Fin n → ℚ
rowOf nothing  _ = 0ℚ
rowOf (just j) l = I j l

-- Every row is zero or a row of the identity.
Sel : ∀ {m n} → Matrix m n → Set
Sel {m} {n} A = ∀ i → Σ (Maybe (Fin n)) λ o → ∀ l → A i l ≡ rowOf o l

Sel-I : ∀ {n} → Sel (I {n})
Sel-I i = just i , λ l → refl

Sel-Zm : ∀ {m n} → Sel (Zm {m} {n})
Sel-Zm i = nothing , λ l → refl

Sel-cast : ∀ {m n} (f : Fin m → Fin n) → Sel (λ i l → I (f i) l)
Sel-cast f i = just (f i) , λ l → refl

Sel→Ht : ∀ {m n} {A : Matrix m n} → Sel A → HtMat 0 A
Sel→Ht sA i l with sA i
... | o , e = subst (Ht 0) (sym (e l)) (go o l)
  where
  go : ∀ {n} (o : Maybe (Fin n)) (l : Fin n) → Ht 0 (rowOf o l)
  go nothing  l = Ht-0 0
  go (just j) l = HtMat-I j l

------------------------------------------------------------------------
-- Products

private
  sum-0 : ∀ n (f : Fin n → ℚ) → (∀ l → f l ≡ 0ℚ) → MB.sum {n} f ≡ 0ℚ
  sum-0 n f z = trans (MB.sum-cong-≋ {n} z) (MB.sum-zero n)

Sel-· : ∀ {m k n} {A : Matrix m k} {B : Matrix k n} → Sel A → Sel B → Sel (A · B)
Sel-· {A = A} {B} sA sB i with sA i
... | nothing , e = nothing , λ j →
  sum-0 _ _ (λ l → trans (cong (ℚ._* B l j) (e l)) (QP.*-zeroˡ (B l j)))
... | just j0 , e with sB j0
...   | o , f = o , λ j → trans (MB.sum-cong-≋ (λ l → cong (ℚ._* B l j) (e l))) (trans (MB.delta-left j0 (λ l → B l j)) (f j))

------------------------------------------------------------------------
-- Block sums

Sel-vcat : ∀ {p q n} {A : Matrix p n} {B : Matrix q n} → Sel A → Sel B → Sel (vcat A B)
Sel-vcat {p} {q} {A = A} {B} sA sB i =
  fin-cases p q (λ i → Σ _ λ o → ∀ l → vcat A B i l ≡ rowOf o l)
    (λ a → let o , e = sA a in o , λ l → trans (vcat-↑ˡ A B a l) (e l))
    (λ b → let o , e = sB b in o , λ l → trans (vcat-↑ʳ A B b l) (e l)) i

private
  map-↑ˡ-↑ˡ : ∀ {p} q (o : Maybe (Fin p)) (k : Fin p) → rowOf (Maybe.map (_↑ˡ q) o) (k ↑ˡ q) ≡ rowOf o k
  map-↑ˡ-↑ˡ q nothing  k = refl
  map-↑ˡ-↑ˡ q (just j) k = I-↑ˡ-↑ˡ q j k

  map-↑ˡ-↑ʳ : ∀ p {q} (o : Maybe (Fin p)) (b : Fin q) → rowOf {p +ₙ q} (Maybe.map (_↑ˡ q) o) (p ↑ʳ b) ≡ 0ℚ
  map-↑ˡ-↑ʳ p nothing  b = refl
  map-↑ˡ-↑ʳ p (just j) b = I-↑ˡ-↑ʳ p j b

  map-↑ʳ-↑ˡ : ∀ p {q} (o : Maybe (Fin q)) (a : Fin p) → rowOf {p +ₙ q} (Maybe.map (p ↑ʳ_) o) (a ↑ˡ q) ≡ 0ℚ
  map-↑ʳ-↑ˡ p nothing  a = refl
  map-↑ʳ-↑ˡ p (just j) a = I-↑ʳ-↑ˡ p a j

  map-↑ʳ-↑ʳ : ∀ p {q} (o : Maybe (Fin q)) (k : Fin q) → rowOf {p +ₙ q} (Maybe.map (p ↑ʳ_) o) (p ↑ʳ k) ≡ rowOf o k
  map-↑ʳ-↑ʳ p nothing  k = refl
  map-↑ʳ-↑ʳ p (just j) k = I-↑ʳ-↑ʳ p j k

Sel-hcatˡ : ∀ {m p} q {A : Matrix m p} → Sel A → Sel (hcat A (Zm {m} {q}))
Sel-hcatˡ {p = p} q {A} sA i =
  let o , e = sA i in Maybe.map (_↑ˡ q) o ,
  λ l → fin-cases p q (λ l → hcat A (Zm {_} {q}) i l ≡ rowOf (Maybe.map (_↑ˡ q) o) l)
    (λ k → trans (hcat-↑ˡ A Zm i k) (trans (e k) (sym (map-↑ˡ-↑ˡ q o k))))
    (λ b → sym (trans (map-↑ˡ-↑ʳ p o b) (sym (hcat-↑ʳ A (Zm {_} {q}) i b)))) l

Sel-hcatʳ : ∀ {m q} p {B : Matrix m q} → Sel B → Sel (hcat (Zm {m} {p}) B)
Sel-hcatʳ {q = q} p {B} sB i =
  let o , e = sB i in Maybe.map (p ↑ʳ_) o ,
  λ l → fin-cases p q (λ l → hcat (Zm {_} {p}) B i l ≡ rowOf (Maybe.map (p ↑ʳ_) o) l)
    (λ a → sym (trans (map-↑ʳ-↑ˡ p o a) (sym (hcat-↑ˡ (Zm {_} {p}) B i a))))
    (λ k → trans (hcat-↑ʳ (Zm {_} {p}) B i k) (trans (e k) (sym (map-↑ʳ-↑ʳ p o k)))) l

Sel-dsum : ∀ {m n p q} {A : Matrix m n} {B : Matrix p q} → Sel A → Sel B → Sel (dsum A B)
Sel-dsum {m} {n} {p} {q} sA sB = Sel-vcat (Sel-hcatˡ q sA) (Sel-hcatʳ n sB)

------------------------------------------------------------------------
-- Families of selectors

data SelMaps : ∀ {es ds} → Maps es ds → Set where
  []  : SelMaps []
  _∷_ : ∀ {e d es ds} {A : Matrix e d} {As : Maps es ds} → Sel A → SelMaps As → SelMaps (A ∷ As)

SelMaps-id : ∀ ds → SelMaps (idMaps ds)
SelMaps-id []       = []
SelMaps-id (d ∷ ds) = Sel-I ∷ SelMaps-id ds

SelMaps-⊙ : ∀ {es fs ds} {As : Maps es fs} {Bs : Maps fs ds} → SelMaps As → SelMaps Bs → SelMaps (As ⊙ Bs)
SelMaps-⊙ []         []         = []
SelMaps-⊙ (a ∷ as) (b ∷ bs) = Sel-· a b ∷ SelMaps-⊙ as bs

SelMaps-dsum : ∀ {ds es fs xs ys zs} {z : Zip _+ₙ_ ds es fs} {w : Zip _+ₙ_ xs ys zs} {As : Maps xs ds} {Bs : Maps ys es} →
  SelMaps As → SelMaps Bs → SelMaps (dsumMaps z w As Bs)
SelMaps-dsum {z = end} {end} [] [] = []
SelMaps-dsum {z = leg z} {leg w} (a ∷ as) (b ∷ bs) = Sel-dsum a b ∷ SelMaps-dsum as bs

SelMaps→HtMaps : ∀ {es ds} {As : Maps es ds} → SelMaps As → HtMaps 0 As
SelMaps→HtMaps []       = []
SelMaps→HtMaps (a ∷ as) = Sel→Ht a ∷ SelMaps→HtMaps as

-- A restriction by selectors.
SelRestricts : ∀ {ds es} → Tensor ds → Tensor es → Set
SelRestricts S T = Σ (Restricts S T) λ r → SelMaps (Restricts.maps r)

SelRestricts→Ht : ∀ {ds es} {S : Tensor ds} {T : Tensor es} → SelRestricts S T → HtRestricts 0 S T
SelRestricts→Ht (r , s) = r , SelMaps→HtMaps s

SelRestricts-refl : ∀ {ds} (T : Tensor ds) → SelRestricts T T
SelRestricts-refl {ds} T = restricts (idMaps ds) (act-id ds T) , SelMaps-id ds

SelRestricts-trans : ∀ {ds es fs} {S : Tensor ds} {T : Tensor es} {U : Tensor fs} →
  SelRestricts S T → SelRestricts T U → SelRestricts S U
SelRestricts-trans (r , s) (r′ , s′) = restricts-trans r r′ , SelMaps-⊙ s′ s

-- Direct sums of selector restrictions.
SelRestricts-direct : ∀ {ds es fs xs ys zs} (z : Zip _+ₙ_ ds es fs) (w : Zip _+ₙ_ xs ys zs)
  {S : Tensor ds} {T : Tensor es} {S′ : Tensor xs} {T′ : Tensor ys} →
  SelRestricts S S′ → SelRestricts T T′ → SelRestricts (direct z S T) (direct w S′ T′)
SelRestricts-direct z w {S} {T} {S′} {T′} (restricts As p , sA) (restricts Bs q , sB) =
  restricts (dsumMaps z w As Bs) (λ x → trans (dsum-act z w As Bs S T x)
    (cong₂ ℚ._+_ (act-cong {As = left w} ≋ᵐ-refl p x) (act-cong {As = right w} ≋ᵐ-refl q x))) , SelMaps-dsum sA sB

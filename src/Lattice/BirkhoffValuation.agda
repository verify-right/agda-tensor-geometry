{-# OPTIONS --safe --without-K #-}
-- The valuation identity of a finite distributive lattice.
--
-- For a finite distributive lattice (enumerated without repetition) with a strict modular valuation v,
--   v(X) = v(⊥) + Σ_{J join-irreducible, J ≤ X} (v(J) − v(J⁻))      (`valuation-identity`).
-- Proof (peeling a maximal join-irreducible): if no join-irreducible lies below X then X = ⊥ (`Span.span`). Otherwise
-- pick J ≤ X join-irreducible of maximal valuation (`maximal`), and let Y be the join of the other join-irreducibles
-- below X. Then X = J ∨ Y, J ∧ Y = J⁻ (distributivity over the finite join, maximality of J, and J⁻ ≤ Y by
-- spanning), Y < X, and the join-irreducibles below Y are those below X other than J. The modular law gives
-- v(X) = v(Y) + v(J) − v(J⁻); induction on v.
-- Reference: G. Birkhoff, Lattice Theory, 3rd ed., AMS Colloquium Publications 25, 1967, §III.3 (valuations on
-- distributive lattices); the peeling argument is from plan/reports/distrib_lattice_qwen_study.md, checked here.
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Lattice.Valued using (Valuation; Strict)
module Lattice.BirkhoffValuation {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂)
  (⊥ : Lattice.Carrier L) (⊥-min : ∀ x → Lattice._≤_ L ⊥ x)
  (_≤?_ : ∀ x y → Dec (Lattice._≤_ L x y))
  (N : ℕ) (elem : Fin N → Lattice.Carrier L) (complete : ∀ x → Σ[ k ∈ Fin N ] Lattice._≈_ L (elem k) x)
  (distinct : ∀ i j → Lattice._≈_ L (elem i) (elem j) → i P.≡ j)
  (distrib : ∀ x y z → Lattice._≤_ L (Lattice._∧_ L x (Lattice._∨_ L y z)) (Lattice._∨_ L (Lattice._∧_ L x y) (Lattice._∧_ L x z)))
  (V : Valuation L) (strict : Strict L V) where

open Lattice L renaming (Carrier to A)
open import Lattice.JoinIrreducible L ⊥ ⊥-min _≤?_ N elem complete
open Valuation V
open Span V strict
open import Lattice.IndicatorSum using (sumI; sumI-split; sumI-empty; sumI-cong)
open import Data.Nat.Base using (zero; suc; _+_; _∸_) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Properties using () renaming (_≟_ to _≟F_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬?)
open import Relation.Nullary.Decidable.Core using (_×?_)

private
  antisym′ : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y
  antisym′ = antisym

val-≈ : ∀ {x y} → x ≈ y → val x P.≡ val y
val-≈ e = ℕP.≤-antisym (val-mono (reflexive e)) (val-mono (reflexive (Eq.sym e)))

-- Join-irreducibles below X, as a decidable predicate on indices.
Below : A → Fin N → Set ℓ₂
Below x k = JI (elem k) × (elem k ≤ x)

Below? : ∀ x k → Dec (Below x k)
Below? x k = JI? (elem k) ×? (elem k ≤? x)

-- Increment of a join-irreducible.
inc : Fin N → ℕ
inc k = val (elem k) ∸ val (lower (elem k))

-- Meet with a finite join, bounded termwise (distributivity).
meet-join-least : ∀ x n (f : Fin n → A) {q} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) z →
  (∀ k → Q k → x ∧ f k ≤ z) → x ∧ join n f Q? ≤ z
meet-join-least x zero f Q? z b = trans (x∧y≤y x ⊥) (⊥-min z)
meet-join-least x (suc n) f Q? z b with Q? Data.Fin.Base.zero
... | yes q = trans (distrib x _ _) (∨-least (b Data.Fin.Base.zero q)
                (meet-join-least x n (λ k → f (Data.Fin.Base.suc k)) (λ k → Q? (Data.Fin.Base.suc k)) z (λ k → b (Data.Fin.Base.suc k))))
... | no _ = meet-join-least x n (λ k → f (Data.Fin.Base.suc k)) (λ k → Q? (Data.Fin.Base.suc k)) z (λ k → b (Data.Fin.Base.suc k))

-- A join-irreducible below X of maximal valuation.
private
  open import Data.Fin.Base using () renaming (zero to f0; suc to fs)
  open import Data.Fin.Properties using (any?)

  argmax : ∀ n (g : Fin n → ℕ) {q} {Q : Fin n → Set q} (Q? : ∀ k → Dec (Q k)) → Σ[ k ∈ Fin n ] Q k →
    Σ[ k₀ ∈ Fin n ] (Q k₀ × (∀ k → Q k → g k ≤ₙ g k₀))
  argmax (suc n) g Q? (k , qk) with Q? f0 | any? (λ k → Q? (fs k))
  ... | yes q₀ | no none = f0 , q₀ , λ { f0 _ → ℕP.≤-refl ; (fs k′) q′ → ⊥-elim (none (k′ , q′)) }
  ... | yes q₀ | yes some with argmax n (λ k → g (fs k)) (λ k → Q? (fs k)) some
  ...   | (k₁ , q₁ , m₁) with g f0 ℕP.≤? g (fs k₁)
  ...     | yes le = fs k₁ , q₁ , λ { f0 _ → le ; (fs k′) q′ → m₁ k′ q′ }
  ...     | no gt = f0 , q₀ , λ { f0 _ → ℕP.≤-refl ; (fs k′) q′ → ℕP.≤-trans (m₁ k′ q′) (ℕP.<⇒≤ (ℕP.≰⇒> gt)) }
  argmax (suc n) g Q? (f0 , qk) | no nq₀ | _ = ⊥-elim (nq₀ qk)
  argmax (suc n) g Q? (fs k , qk) | no nq₀ | _ with argmax n (λ k → g (fs k)) (λ k → Q? (fs k)) (k , qk)
  ... | (k₁ , q₁ , m₁) = fs k₁ , q₁ , λ { f0 q′ → ⊥-elim (nq₀ q′) ; (fs k′) q′ → m₁ k′ q′ }

  <-resp : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x <L y → x′ <L y′
  <-resp ex ey (l , ng) = trans (reflexive (Eq.sym ex)) (trans l (reflexive ey)) , λ g → ng (trans (reflexive ey) (trans g (reflexive (Eq.sym ex))))

valuation-identity′ : ∀ n X → val X ≤ₙ n → val X P.≡ val ⊥ + sumI (Below? X) inc
valuation-identity′ n X bound with any? (Below? X)
... | no none = P.trans (val-≈ X≈⊥) (P.sym (P.trans (P.cong (val ⊥ +_) (sumI-empty (Below? X) inc (λ k b → none (k , b)))) (ℕP.+-identityʳ _)))
  where
  X≈⊥ : X ≈ ⊥
  X≈⊥ = antisym (trans (span X) (join-least N elem _ ⊥ (λ k b → ⊥-elim (none (k , b))))) (⊥-min X)
... | yes some = result
  where
  best = argmax N (λ k → val (elem k)) (Below? X) some
  k₀ = proj₁ best
  b₀ = proj₁ (proj₂ best)
  mx = proj₂ (proj₂ best)
  J = elem k₀

  Ypred : Fin N → Set ℓ₂
  Ypred k = Below X k × ¬ (k P.≡ k₀)
  Ypred? : ∀ k → Dec (Ypred k)
  Ypred? k = Below? X k ×? ¬? (k ≟F k₀)
  Y = join N elem Ypred?

  -- Maximality: no join-irreducible below X lies strictly above J.
  not-above : ∀ k → Below X k → J ≤ elem k → k P.≡ k₀
  not-above k bk J≤k with elem k ≤? J
  ... | yes k≤J = distinct k k₀ (antisym k≤J J≤k)
  ... | no k≰J = ⊥-elim (ℕP.<⇒≱ (val-< (J≤k , k≰J)) (mx k bk))

  Y≤X : Y ≤ X
  Y≤X = join-least N elem Ypred? X (λ k (bk , _) → proj₂ bk)

  JY≤J⁻ : J ∧ Y ≤ lower J
  JY≤J⁻ = meet-join-least J N elem Ypred? (lower J) step
    where
    step : ∀ k → Ypred k → J ∧ elem k ≤ lower J
    step k (bk , k≢) = let (m , em) = complete (J ∧ elem k) in
      trans (reflexive (Eq.sym em)) (join-upper N elem (λ j → elem j <? J) m
        (<-resp (Eq.sym em) Eq.refl (x∧y≤x J (elem k) , λ J≤ → k≢ (not-above k bk (trans J≤ (x∧y≤y J (elem k)))))))

  J⁻≤Y : lower J ≤ Y
  J⁻≤Y = join-least N elem _ Y (λ k k<J → trans (span (elem k)) (join-least N elem _ Y (λ j (jj , j≤k) →
    join-upper N elem Ypred? j ((jj , trans j≤k (trans (proj₁ k<J) (proj₂ b₀))) , λ { P.refl → proj₂ k<J j≤k }))))

  J≰Y : ¬ (J ≤ Y)
  J≰Y J≤Y = proj₁ b₀ (trans (∧-greatest refl J≤Y) JY≤J⁻)

  X≈JY : X ≈ J ∨ Y
  X≈JY = antisym (trans (span X) (join-least N elem _ (J ∨ Y) pick)) (∨-least (proj₂ b₀) Y≤X)
    where
    pick : ∀ k → Below X k → elem k ≤ J ∨ Y
    pick k bk with k ≟F k₀
    ... | yes P.refl = x≤x∨y J Y
    ... | no k≢ = trans (join-upper N elem Ypred? k (bk , k≢)) (y≤x∨y J Y)

  JY≈J⁻ : J ∧ Y ≈ lower J
  JY≈J⁻ = antisym JY≤J⁻ (∧-greatest (join-least N elem _ J (λ k k<J → proj₁ k<J)) J⁻≤Y)

  Y<X : val Y <ₙ val X
  Y<X = val-< (Y≤X , λ X≤Y → J≰Y (trans (proj₂ b₀) X≤Y))

  sumY : sumI (Below? Y) inc P.≡ sumI Ypred? inc
  sumY = sumI-cong (Below? Y) Ypred? inc
    (λ k (jk , k≤Y) → (jk , trans k≤Y Y≤X) , λ { P.refl → J≰Y k≤Y })
    (λ k (bk , k≢) → proj₁ bk , join-upper N elem Ypred? k (bk , k≢))

  sumX : sumI (Below? X) inc P.≡ inc k₀ + sumI Ypred? inc
  sumX = sumI-split (Below? X) Ypred? inc k₀
    (λ k bk → dec k bk) (λ { k (inj₁ P.refl) → b₀ ; k (inj₂ (bk , _)) → bk }) (λ (_ , ne) → ne P.refl)
    where
    dec : ∀ k → Below X k → k P.≡ k₀ ⊎ Ypred k
    dec k bk with k ≟F k₀
    ... | yes e = inj₁ e
    ... | no ne = inj₂ (bk , ne)

  IH : val Y P.≡ val ⊥ + sumI (Below? Y) inc
  IH = rec n bound
    where
    rec : ∀ n → val X ≤ₙ n → val Y P.≡ val ⊥ + sumI (Below? Y) inc
    rec zero b = ⊥-elim (ℕP.n≮0 (ℕP.<-≤-trans Y<X b))
    rec (suc n′) b = valuation-identity′ n′ Y (ℕP.≤-pred (ℕP.<-≤-trans Y<X b))

  -- v X + v J⁻ = v J + v Y.
  modX : val X + val (lower J) P.≡ val J + val Y
  modX = P.trans (P.cong₂ _+_ (val-≈ X≈JY) (P.sym (val-≈ JY≈J⁻))) (modular J Y)

  J⁻≤J : val (lower J) ≤ₙ val J
  J⁻≤J = val-mono (join-least N elem _ J (λ k k<J → proj₁ k<J))

  result : val X P.≡ val ⊥ + sumI (Below? X) inc
  result = P.trans (P.sym (ℕP.m+n∸n≡m (val X) (val (lower J))))
    (P.trans (P.cong (_∸ val (lower J)) modX)
    (P.trans (ℕP.+-∸-comm (val Y) J⁻≤J)
    (P.trans (P.cong (inc k₀ +_) (P.trans IH (P.cong (val ⊥ +_) sumY)))
    (P.trans (P.sym (ℕP.+-assoc (inc k₀) (val ⊥) _))
    (P.trans (P.cong (_+ sumI Ypred? inc) (ℕP.+-comm (inc k₀) (val ⊥)))
    (P.trans (ℕP.+-assoc (val ⊥) (inc k₀) _) (P.cong (val ⊥ +_) (P.sym sumX))))))))

valuation-identity : ∀ X → val X P.≡ val ⊥ + sumI (Below? X) inc
valuation-identity X = valuation-identity′ (val X) X ℕP.≤-refl

{-# OPTIONS --safe --without-K #-}
-- The valuated matroid of p-adic minors on a ground set.
--
-- Let c : Fin n → ℤ^(m+1) be the n columns of an (m+1)×n integer matrix. For B ⊆ Fin n (a function
-- Fin n → Bool) let word B be its increasing enumeration (`Arithmetic.SubsetWord`). Define
--     IsBasis B :  |B| = m+1  and  det(c_b : b ∈ B) ≠ 0,
--     f B       =  v_p(det(c_b : b ∈ B))       (the p-adic valuation; 0 for non-bases).
-- Theorem (`minor-exchange`): `Exchange IsBasis f` (simultaneous exchange for B₁−i+j, B₂−j+i).
-- Proof. B₁ ↭ i ∷ (B₁∖i) as lists (`word-add`), so by `Arithmetic.MinorPermutation` the minor of B₁
-- is ± D(c_i, s) for the rows s of B₁∖i, and likewise for B₂−j+i and B₁−i+j. The valuation
-- inequality `valuation-exchange` (Plücker exchange, `Arithmetic.ValuatedExchangeInequality`) yields
-- a position j in B₂ with v(D(c_j,s)) + v(D(c_i, B₂∖j)) ≤ v(D(c_i,s)) + v(D(B₂)). The signs do not
-- change valuations. If j ∈ B₁ then c_j would occur twice among the rows (c_j, s), so D(c_j, s) = 0;
-- hence j ∉ B₁. Together with `Arithmetic.ValuatedMatroidLocal.local⇒global′` this gives local
-- optimality criteria for the p-adic minor valuation.
-- Reference: Murota, Discrete Convex Analysis (SIAM 2003), §5.2 (valuated matroids; the valuation of
-- Plücker coordinates over a discrete valuation ring).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Integer.Properties as ZP
open import Matrix.Determinant ZP.+-*-commutativeRing using (Row)
module Arithmetic.ValuatedMatroidMinor (q : ℕ) (pp : Prime (suc (suc q))) {n m : ℕ} (c : Fin n → Row (suc m)) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base as V using (Vec; map; lookup; toList; fromList)
import Data.Vec.Properties as VP
open import Data.List.Base using (List; length; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; ↭-reflexive; ↭-sym) renaming (refl to ↭-refl; prep to ↭-prep; swap to ↭-swap; trans to ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length; ∈-resp-↭; drop-mid)
open import Data.Integer.Base as ℤ using (ℤ; +_; +≤+)
open import Data.Integer.Divisibility.Signed using (divides; _∣_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (_×?_; ¬?)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D)
open import Arithmetic.PluckerExchange ZP.+-*-commutativeRing using (del)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.IntegerValuation q pp using (Decomposition; decomposition; decompose; negate; negate-exponent; unique; p)
open Decomposition using (exponent′; cofactor; equation′; coprime′)
open import Arithmetic.ValuatedExchangeInequality q pp using (valuation-exchange)
open import Arithmetic.ValuatedMatroidLocal using (Subset; Exchange; swap; swap-cases; swap-at-removed; swap-at-added)
open import Arithmetic.SubsetWord using (word; word-ext; word-∈; word-add)
open import Arithmetic.MinorPermutation using (Pm; Pm-trans; Pm-neg; Pm-sym; Pm-nz; Dl; Dl-perm; Dl-repeat; vecOf)

------------------------------------------------------------------------
-- Total valuation

fvalD : (x : ℤ) → Dec (x ≡ ℤ.0ℤ) → ℕ
fvalD x (yes _) = 0
fvalD x (no nz) = exponent′ (decompose x nz)

fval : ℤ → ℕ
fval x = fvalD x (x ZP.≟ ℤ.0ℤ)

fvalD-dec : ∀ x (dc : Dec (x ≡ ℤ.0ℤ)) → ¬ x ≡ ℤ.0ℤ → (d : Decomposition x) → fvalD x dc ≡ exponent′ d
fvalD-dec x (yes z) nz d = ⊥-elim (nz z)
fvalD-dec x (no nz′) nz d = unique (decompose x nz′) d


dec-nz : ∀ {x} → Decomposition x → ¬ x ≡ ℤ.0ℤ
dec-nz (decomposition e u eq np) x0 = go (ZP.i*j≡0⇒i≡0∨j≡0 (pw p e) (trans (sym eq) x0))
  where
  p≢0 : ¬ p ≡ 0
  p≢0 ()
  go : (pw p e ≡ ℤ.0ℤ) ⊎ (u ≡ ℤ.0ℤ) → _
  go (inj₁ pe0) = p≢0 (NP.m^n≡0⇒m≡0 p e (cong ℤ.∣_∣ pe0))
  go (inj₂ u0) = np (subst (λ t → (+ p) ∣ t) (sym u0) (divides ℤ.0ℤ refl))

exp-subst : ∀ {x y} (e : x ≡ y) (d : Decomposition x) → exponent′ (subst Decomposition e d) ≡ exponent′ d
exp-subst refl d = refl

-- Decompositions up to sign keep the exponent.
dec-pm : ∀ {x y} → Pm y x → (d : Decomposition y) → Σ (Decomposition x) λ d′ → exponent′ d′ ≡ exponent′ d
dec-pm (inj₁ refl) d = d , refl
dec-pm {x} (inj₂ refl) d =
  subst Decomposition (ZP.neg-involutive x) (negate d) , trans (exp-subst (ZP.neg-involutive x) (negate d)) (negate-exponent d)

-- v(z) = exponent of any decomposition of any x = y with z = ±y.
fval-pm : ∀ {z y x} → Pm z y → x ≡ y → (d : Decomposition x) → fval z ≡ exponent′ d
fval-pm {z} {y} pm refl d with dec-pm (Pm-sym pm) d
... | d′ , ex = trans (fvalD-dec z (z ZP.≟ ℤ.0ℤ) (Pm-nz (Pm-sym pm) (dec-nz d)) d′) ex

------------------------------------------------------------------------
-- Casting between lists and vectors

subst-∷ : ∀ {k l} (e : k ≡ l) (a : Row (suc m)) (w : Vec (Row (suc m)) k) →
  subst (Vec (Row (suc m))) (cong suc e) (a V.∷ w) ≡ a V.∷ subst (Vec (Row (suc m))) e w
subst-∷ refl a w = refl

D-subst : ∀ {k l} (e : k ≡ l) (w : Vec (Row (suc m)) k) → D (subst (Vec (Row (suc m))) e w) ≡ D w
D-subst refl w = refl

sub : ∀ {d} (v : Vec (Fin n) d) (e : length (toList v) ≡ d) →
  subst (Vec (Row (suc m))) e (vecOf c (toList v)) ≡ map c v
sub V.[] refl = refl
sub (x V.∷ v) e = trans
  (cong (λ z → subst (Vec (Row (suc m))) z (c x V.∷ vecOf c (toList v))) (NP.≡-irrelevant e (cong suc e′)))
  (trans (subst-∷ e′ (c x) (vecOf c (toList v))) (cong (λ w → c x V.∷ w) (sub v e′)))
  where e′ = NP.suc-injective e

-- The determinant of the columns of a vector is Dl of its list.
D-toList : ∀ {d} (v : Vec (Fin n) d) → D (map c v) ≡ Dl c (toList v)
D-toList v = sym (trans (sym (D-subst (VP.length-toList v) (vecOf c (toList v))))
  (cong (λ w → D w) (sub v (VP.length-toList v))))

Vec-of : ∀ (xs : List (Fin n)) {k} → length xs ≡ k → Σ (Vec (Fin n) k) (λ v → toList v ≡ xs)
Vec-of Data.List.Base.[] refl = V.[] , refl
Vec-of (x Data.List.Base.∷ xs) refl = cons (Vec-of xs refl)
  where
  cons : ∀ {k} {ys : List (Fin n)} → Σ (Vec (Fin n) k) (λ v → toList v ≡ ys) →
    Σ (Vec (Fin n) (suc k)) (λ v → toList v ≡ x Data.List.Base.∷ ys)
  cons (v , e) = x V.∷ v , cong (λ w → x Data.List.Base.∷ w) e

del-perm : ∀ {k} (v : Vec (Fin n) (suc k)) (j : Fin (suc k)) → toList v ↭ lookup v j Data.List.Base.∷ toList (del v j)
del-perm (u V.∷ us) fz = ↭-refl
del-perm {suc k} (u V.∷ us) (fs j) = ↭-trans (↭-prep u (del-perm us j)) (↭-swap u (lookup us j) ↭-refl)

del-map : ∀ {k} (v : Vec (Fin n) (suc k)) (j : Fin (suc k)) → del (map c v) j ≡ map c (del v j)
del-map (u V.∷ us) fz = refl
del-map {suc k} (u V.∷ us) (fs j) = cong (λ w → c u V.∷ w) (del-map us j)

------------------------------------------------------------------------
-- Swaps of subsets and their words

rem-agree : ∀ (B : Subset n) i k → ¬ k ≡ i → B k ≡ swap B i i k
rem-agree B i k ne with swap-cases B i i k
... | inj₁ (ki , _) = ⊥-elim (ne ki)
... | inj₂ (inj₁ ((nk , ki) , _)) = ⊥-elim (nk ki)
... | inj₂ (inj₂ (_ , e)) = sym e

swap-agree : ∀ (B : Subset n) x y k → ¬ k ≡ y → swap B x y k ≡ swap B x x k
swap-agree B x y k ny with swap-cases B x y k | swap-cases B x x k
... | inj₁ (_ , e₁) | inj₁ (_ , e₂) = trans e₁ (sym e₂)
... | inj₁ (kx , _) | inj₂ (inj₁ ((nk , _) , _)) = ⊥-elim (nk kx)
... | inj₁ (kx , _) | inj₂ (inj₂ ((nk , _) , _)) = ⊥-elim (nk kx)
... | inj₂ (inj₁ ((_ , ky) , _)) | _ = ⊥-elim (ny ky)
... | inj₂ (inj₂ ((nk , _) , _)) | inj₁ (kx , _) = ⊥-elim (nk kx)
... | inj₂ (inj₂ (_ , e₁)) | inj₂ (inj₁ ((nk , kx) , _)) = ⊥-elim (nk kx)
... | inj₂ (inj₂ (_ , e₁)) | inj₂ (inj₂ (_ , e₂)) = trans e₁ (sym e₂)

remove-perm : ∀ (B : Subset n) i → B i ≡ true → word B ↭ i Data.List.Base.∷ word (swap B i i)
remove-perm B i Bi = word-add B (swap B i i) i Bi (swap-at-removed B i i) (rem-agree B i)

add-perm : ∀ (B : Subset n) i j → ¬ j ≡ i → B j ≡ false →
  word (swap B i j) ↭ j Data.List.Base.∷ word (swap B i i)
add-perm B i j nji Bj = word-add (swap B i j) (swap B i i) j (swap-at-added B i j nji)
  (trans (sym (rem-agree B i j nji)) Bj) (λ k nk → swap-agree B i j k nk)

t≢f : ¬ (true ≡ false)
t≢f ()

Pm-zero : ∀ {x} → Pm x ℤ.0ℤ → x ≡ ℤ.0ℤ
Pm-zero (inj₁ e) = e
Pm-zero (inj₂ e) = e

------------------------------------------------------------------------
-- Bases and the objective

IsBasis : Subset n → Set
IsBasis B = length (word B) ≡ suc m × ¬ Dl c (word B) ≡ ℤ.0ℤ

f : Subset n → ℤ
f B = + fval (Dl c (word B))

isBasis? : ∀ B → Dec (IsBasis B)
isBasis? B = (length (word B) NP.≟ suc m) ×? ¬? (Dl c (word B) ZP.≟ ℤ.0ℤ)

f-nonneg : ∀ B → ℤ.0ℤ ℤ.≤ f B
f-nonneg B = +≤+ z≤n

------------------------------------------------------------------------
-- The simultaneous exchange

Goal : (B₁ B₂ : Subset n) → Fin n → Set
Goal B₁ B₂ i = Σ (Fin n) λ j → B₂ j ≡ true × B₁ j ≡ false × IsBasis (swap B₁ i j) × IsBasis (swap B₂ j i) ×
  f (swap B₁ i j) ℤ.+ f (swap B₂ j i) ℤ.≤ f B₁ ℤ.+ f B₂

notTrue : ∀ b → ¬ (b ≡ true) → b ≡ false
notTrue true h = ⊥-elim (h refl)
notTrue false h = refl

exchange′ : ∀ {B₁ B₂ : Subset n} → IsBasis B₁ → IsBasis B₂ → ∀ i → B₁ i ≡ true → B₂ i ≡ false → Goal B₁ B₂ i
exchange′ {B₁} {B₂} (l₁ , nz₁) (l₂ , nz₂) i B₁i B₂i = main (Vec-of (word Q₁) lQ) (Vec-of (word B₂) l₂)
  where
  Q₁ : Subset n
  Q₁ = swap B₁ i i
  p₁ : word B₁ ↭ i ∷ word Q₁
  p₁ = remove-perm B₁ i B₁i
  lQ : length (word Q₁) ≡ m
  lQ = NP.suc-injective (trans (sym (↭-length p₁)) l₁)
  nz₁′ : ¬ Dl c (i ∷ word Q₁) ≡ ℤ.0ℤ
  nz₁′ = Pm-nz (Dl-perm c p₁) nz₁

  main : Σ (Vec (Fin n) m) (λ v → toList v ≡ word Q₁) → Σ (Vec (Fin (n)) (suc m)) (λ v → toList v ≡ word B₂) →
    Goal B₁ B₂ i
  main (sV , sE) (Bv , bE) = finish (valuation-exchange (map c sV) (c i) (map c Bv) d₁ d₂)
    where
    e1 : D (c i V.∷ map c sV) ≡ Dl c (i ∷ word Q₁)
    e1 = trans (D-toList (i V.∷ sV)) (cong (λ w → Dl c (i ∷ w)) sE)
    e2 : D (map c Bv) ≡ Dl c (word B₂)
    e2 = trans (D-toList Bv) (cong (Dl c) bE)
    d₁ : Decomposition (D (c i V.∷ map c sV))
    d₁ = decompose _ (λ z → nz₁′ (trans (sym e1) z))
    d₂ : Decomposition (D (map c Bv))
    d₂ = decompose _ (λ z → nz₂ (trans (sym e2) z))

    finish : (Σ (Fin (suc m)) λ j → Σ (Decomposition (D (lookup (map c Bv) j V.∷ map c sV))) λ d₃ →
      Σ (Decomposition (D (c i V.∷ del (map c Bv) j))) λ d₄ →
        exponent′ d₃ ℕ.+ exponent′ d₄ ℕ.≤ exponent′ d₁ ℕ.+ exponent′ d₂) → Goal B₁ B₂ i
    finish (jp , d₃ , d₄ , le) = e , B₂e , B₁e , basis₃ , basis₄ , ineq
      where
      e : Fin n
      e = lookup Bv jp
      e3 : D (lookup (map c Bv) jp V.∷ map c sV) ≡ Dl c (e ∷ word Q₁)
      e3 = trans (cong (λ r → D (r V.∷ map c sV)) (VP.lookup-map jp c Bv))
             (trans (D-toList (e V.∷ sV)) (cong (λ w → Dl c (e ∷ w)) sE))
      e4 : D (c i V.∷ del (map c Bv) jp) ≡ Dl c (i ∷ toList (del Bv jp))
      e4 = trans (cong (λ w → D (c i V.∷ w)) (del-map Bv jp)) (D-toList (i V.∷ del Bv jp))
      nz₃ : ¬ Dl c (e ∷ word Q₁) ≡ ℤ.0ℤ
      nz₃ z = dec-nz d₃ (trans e3 z)
      nz₄ : ¬ Dl c (i ∷ toList (del Bv jp)) ≡ ℤ.0ℤ
      nz₄ z = dec-nz d₄ (trans e4 z)

      pB : word B₂ ↭ e ∷ toList (del Bv jp)
      pB = ↭-trans (↭-reflexive (sym bE)) (del-perm Bv jp)
      B₂e : B₂ e ≡ true
      B₂e = word-∈ B₂ e (∈-resp-↭ (↭-sym pB) (here refl))
      Q₂ : Subset n
      Q₂ = swap B₂ e e
      q₂ : word B₂ ↭ e ∷ word Q₂
      q₂ = remove-perm B₂ e B₂e
      rl : word Q₂ ↭ toList (del Bv jp)
      rl = drop-mid [] [] (↭-trans (↭-sym q₂) pB)
      e≢i : ¬ e ≡ i
      e≢i ei = t≢f (trans (sym B₂e) (trans (cong B₂ ei) B₂i))
      i≢e : ¬ i ≡ e
      i≢e ie = e≢i (sym ie)

      -- If e were already in B₁, the rows (e, B₁∖i) would repeat the row c e.
      B₁e : B₁ e ≡ false
      B₁e = notTrue (B₁ e) dup
        where
        dup : ¬ (B₁ e ≡ true)
        dup t = nz₃ (Pm-zero (Pm-trans (Dl-perm c (↭-prep e p′)) (inj₁ (Dl-repeat c e (word (swap Q₁ e e))))))
          where
          Qe : Q₁ e ≡ true
          Qe = trans (sym (rem-agree B₁ i e e≢i)) t
          p′ : word Q₁ ↭ e ∷ word (swap Q₁ e e)
          p′ = remove-perm Q₁ e Qe

      p₃ : word (swap B₁ i e) ↭ e ∷ word Q₁
      p₃ = add-perm B₁ i e e≢i B₁e
      p₄ : word (swap B₂ e i) ↭ i ∷ word Q₂
      p₄ = add-perm B₂ e i i≢e B₂i
      pm₃ : Pm (Dl c (word (swap B₁ i e))) (Dl c (e ∷ word Q₁))
      pm₃ = Dl-perm c p₃
      pm₄ : Pm (Dl c (word (swap B₂ e i))) (Dl c (i ∷ toList (del Bv jp)))
      pm₄ = Pm-trans (Dl-perm c p₄) (Dl-perm c (↭-prep i rl))

      basis₃ : IsBasis (swap B₁ i e)
      basis₃ = trans (↭-length p₃) (cong suc lQ) , Pm-nz (Pm-sym pm₃) nz₃
      lQ₂ : length (word Q₂) ≡ m
      lQ₂ = trans (↭-length rl) (VP.length-toList (del Bv jp))
      basis₄ : IsBasis (swap B₂ e i)
      basis₄ = trans (↭-length p₄) (cong suc lQ₂) , Pm-nz (Pm-sym pm₄) nz₄

      F₁ : fval (Dl c (word B₁)) ≡ exponent′ d₁
      F₁ = fval-pm (Dl-perm c p₁) e1 d₁
      F₂ : fval (Dl c (word B₂)) ≡ exponent′ d₂
      F₂ = fval-pm (inj₁ refl) e2 d₂
      F₃ : fval (Dl c (word (swap B₁ i e))) ≡ exponent′ d₃
      F₃ = fval-pm pm₃ e3 d₃
      F₄ : fval (Dl c (word (swap B₂ e i))) ≡ exponent′ d₄
      F₄ = fval-pm pm₄ e4 d₄

      ineq : f (swap B₁ i e) ℤ.+ f (swap B₂ e i) ℤ.≤ f B₁ ℤ.+ f B₂
      ineq = E.subst₂ ℤ._≤_
        (E.cong₂ ℤ._+_ (cong +_ (sym F₃)) (cong +_ (sym F₄)))
        (E.cong₂ ℤ._+_ (cong +_ (sym F₁)) (cong +_ (sym F₂)))
        (+≤+ le)

-- The p-adic minor valuation of a matrix is a valuated matroid on its columns.
minor-exchange : Exchange IsBasis f
minor-exchange = record
  { ext = λ h → cong (λ w → + fval (Dl c w)) (word-ext h)
  ; exchange = exchange′
  }

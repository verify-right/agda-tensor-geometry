{-# OPTIONS --safe --without-K #-}
-- Entries of direct copies.  Write an index of `copies m T` as `nf a s`, with `a` the leg-wise block numbers (< m)
-- and `s` the leg-wise position in a block.  Then
--     copies-nf   copies m T (nf a s) ≡ dgv a * T s
-- where `dgv a` is 1 when all blocks agree, 0 otherwise (and m when there are no legs).
module Arithmetic.DyadicRestrictionCopiesKron where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; nothing; just; maybe′)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_; splitAt; combine; remQuot)
import Data.Fin.Properties as FP
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionOtimes2
open import Arithmetic.DyadicRestrictionCopies using (leftMat; rightMat; leftMat-↑ˡ; leftMat-↑ʳ; rightMat-↑ˡ; rightMat-↑ʳ)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (fin-cases)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts)
open import Tensor.Legwise using (Zip; end; leg; unpair; module Ops)
open Ops CS using (direct; left; right; kron)

------------------------------------------------------------------------
-- Counting

cnt : ℕ → ℚ
cnt zero    = 0ℚ
cnt (suc n) = 1ℚ ℚ.+ cnt n

cnt-+ : ∀ a b → cnt (a +ₙ b) ≡ cnt a ℚ.+ cnt b
cnt-+ zero    b = sym (QP.+-identityˡ _)
cnt-+ (suc a) b = trans (cong (1ℚ ℚ.+_) (cnt-+ a b)) (sym (QP.+-assoc 1ℚ (cnt a) (cnt b)))

cnt-* : ∀ a b → cnt (a ×ₙ b) ≡ cnt a ℚ.* cnt b
cnt-* zero    b = sym (QP.*-zeroˡ (cnt b))
cnt-* (suc a) b =
  trans (cnt-+ b (a ×ₙ b))
    (trans (cong (cnt b ℚ.+_) (cnt-* a b))
      (sym (trans (QP.*-distribʳ-+ (cnt b) 1ℚ (cnt a)) (cong (ℚ._+ (cnt a ℚ.* cnt b)) (QP.*-identityˡ (cnt b))))))

------------------------------------------------------------------------
-- Block numbers

ite : ∀ {P : Set} → Dec P → ℚ → ℚ → ℚ
ite (yes _) x y = x
ite (no _)  x y = y

-- one block number per leg
Qv : ℕ → List ℕ → Set
Qv m []       = ⊤
Qv m (d ∷ ds) = Fin m × Qv m ds

-- 1 when every block number equals a
eqQ : ∀ {m} (a : Fin m) ds → Qv m ds → ℚ
eqQ a []       tt       = 1ℚ
eqQ a (d ∷ ds) (b , bs) = ite (a FP.≟ b) (eqQ a ds bs) 0ℚ

dgv : ∀ m ds → Qv m ds → ℚ
dgv m []       tt       = cnt m
dgv m (d ∷ ds) (a , as) = eqQ a ds as

-- index of copies m from block numbers and positions
nf : ∀ m ds → Qv m ds → Index ds → Index (map (m ×ₙ_) ds)
nf m []       tt       tt       = tt
nf m (d ∷ ds) (a , as) (s , ss) = combine a s , nf m ds as ss

consQ : ∀ {m} d ds → Fin m → Maybe (Qv m ds) → Maybe (Qv m (d ∷ ds))
consQ d ds a (just v) = just (a , v)
consQ d ds a nothing  = nothing

allZ : ∀ {m} ds → Qv (suc m) ds → ℚ
allZ []       tt             = 1ℚ
allZ (d ∷ ds) (Fin.zero  , as)   = allZ ds as
allZ (d ∷ ds) (Fin.suc a , as)   = 0ℚ

-- the block numbers lowered by one, when none is zero
preQ : ∀ {m} ds → Qv (suc m) ds → Maybe (Qv m ds)
preQ []       tt             = just tt
preQ (d ∷ ds) (Fin.zero  , as)   = nothing
preQ (d ∷ ds) (Fin.suc a , as)   = consQ d ds a (preQ ds as)

eqQ-zero : ∀ {m} ds (as : Qv (suc m) ds) → eqQ Fin.zero ds as ≡ allZ ds as
eqQ-zero []       tt            = refl
eqQ-zero (d ∷ ds) (Fin.zero  , as)  = eqQ-zero ds as
eqQ-zero (d ∷ ds) (Fin.suc a , as)  = refl

ite-suc : ∀ {n} (P Q : Fin n) (r u : ℚ) → r ≡ u → ite (Fin.suc P FP.≟ Fin.suc Q) r 0ℚ ≡ ite (P FP.≟ Q) u 0ℚ
ite-suc P Q r u e with P FP.≟ Q
... | yes _ = e
... | no _  = refl

eqQ-suc : ∀ {m} (a₀ : Fin m) ds (as : Qv (suc m) ds) →
  eqQ (Fin.suc a₀) ds as ≡ maybe′ (eqQ a₀ ds) 0ℚ (preQ ds as)
eqQ-suc a₀ []       tt            = refl
eqQ-suc a₀ (d ∷ ds) (Fin.zero  , as)  = refl
eqQ-suc a₀ (d ∷ ds) (Fin.suc b , as)  = step (preQ ds as) (eqQ-suc a₀ ds as)
  where
  step : ∀ u → eqQ (Fin.suc a₀) ds as ≡ maybe′ (eqQ a₀ ds) 0ℚ u →
    ite (Fin.suc a₀ FP.≟ Fin.suc b) (eqQ (Fin.suc a₀) ds as) 0ℚ ≡ maybe′ (eqQ a₀ (d ∷ ds)) 0ℚ (consQ d ds b u)
  step (just v) e = ite-suc a₀ b _ _ e
  step nothing  e with Fin.suc a₀ FP.≟ Fin.suc b
  ... | yes _ = e
  ... | no _  = refl

maybe-consQ : ∀ {m} d ds (a : Fin m) (u : Maybe (Qv m ds)) →
  maybe′ (dgv m (d ∷ ds)) 0ℚ (consQ d ds a u) ≡ maybe′ (eqQ a ds) 0ℚ u
maybe-consQ d ds a (just v) = refl
maybe-consQ d ds a nothing  = refl

-- Copies m+1 split into the first block and the other m.
dgv-suc : ∀ m ds (a : Qv (suc m) ds) → dgv (suc m) ds a ≡ allZ ds a ℚ.+ maybe′ (dgv m ds) 0ℚ (preQ ds a)
dgv-suc m []       tt = refl
dgv-suc m (d ∷ ds) (Fin.zero , as) = trans (eqQ-zero ds as) (sym (QP.+-identityʳ _))
dgv-suc m (d ∷ ds) (Fin.suc a₀ , as) =
  trans (eqQ-suc a₀ ds as) (sym (trans (QP.+-identityˡ _) (maybe-consQ d ds a₀ (preQ ds as))))

------------------------------------------------------------------------
-- The two injections of `copies (suc m)` as partial index maps

gLleg : ∀ d e → Fin (d +ₙ e) → Maybe (Fin d)
gLleg d e i = [ just , (λ _ → nothing) ]′ (splitAt d i)

gRleg : ∀ d e → Fin (d +ₙ e) → Maybe (Fin e)
gRleg d e i = [ (λ _ → nothing) , just ]′ (splitAt d i)

gL : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Pf fs ds
gL end       = []
gL (leg {d} {e} z) = gLleg d _ ∷ gL z

gR : ∀ {ds es fs} → Zip _+ₙ_ ds es fs → Pf fs es
gR end       = []
gR (leg {d} {e} z) = gRleg d _ ∷ gR z

gLleg-↑ˡ : ∀ d e (a : Fin d) → gLleg d e (a ↑ˡ e) ≡ just a
gLleg-↑ˡ d e a rewrite FP.splitAt-↑ˡ d a e = refl

gLleg-↑ʳ : ∀ d e (b : Fin e) → gLleg d e (d ↑ʳ b) ≡ nothing
gLleg-↑ʳ d e b rewrite FP.splitAt-↑ʳ d e b = refl

gRleg-↑ˡ : ∀ d e (a : Fin d) → gRleg d e (a ↑ˡ e) ≡ nothing
gRleg-↑ˡ d e a rewrite FP.splitAt-↑ˡ d a e = refl

gRleg-↑ʳ : ∀ d e (b : Fin e) → gRleg d e (d ↑ʳ b) ≡ just b
gRleg-↑ʳ d e b rewrite FP.splitAt-↑ʳ d e b = refl

leftSel : ∀ d e (i : Fin (d +ₙ e)) (k : Fin d) → leftMat d e i k ≡ rowOf (gLleg d e i) k
leftSel d e i k = fin-cases d e (λ i → leftMat d e i k ≡ rowOf (gLleg d e i) k)
  (λ a → trans (leftMat-↑ˡ d e a k) (cong (λ o → rowOf o k) (sym (gLleg-↑ˡ d e a))))
  (λ b → trans (leftMat-↑ʳ d e b k) (cong (λ o → rowOf o k) (sym (gLleg-↑ʳ d e b)))) i

rightSel : ∀ d e (i : Fin (d +ₙ e)) (k : Fin e) → rightMat d e i k ≡ rowOf (gRleg d e i) k
rightSel d e i k = fin-cases d e (λ i → rightMat d e i k ≡ rowOf (gRleg d e i) k)
  (λ a → trans (rightMat-↑ˡ d e a k) (cong (λ o → rowOf o k) (sym (gRleg-↑ˡ d e a))))
  (λ b → trans (rightMat-↑ʳ d e b k) (cong (λ o → rowOf o k) (sym (gRleg-↑ʳ d e b)))) i

left-sel : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → left z ≋ᵐ selMaps (gL z)
left-sel end       = []
left-sel (leg {d} {e} z) = (λ i k → leftSel d _ i k) ∷ left-sel z

right-sel : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) → right z ≋ᵐ selMaps (gR z)
right-sel end       = []
right-sel (leg {d} {e} z) = (λ i k → rightSel d _ i k) ∷ right-sel z

------------------------------------------------------------------------
-- Where the injections send an index in normal form

L-sum : ∀ m ds (a : Qv (suc m) ds) (s : Index ds) →
  (gapp (gL (zipSuc ds m)) (nf (suc m) ds a s) ≡ nothing × allZ ds a ≡ 0ℚ) ⊎
  (gapp (gL (zipSuc ds m)) (nf (suc m) ds a s) ≡ just s × allZ ds a ≡ 1ℚ)
L-sum m []       tt tt = inj₂ (refl , refl)
L-sum m (d ∷ ds) (Fin.zero , as) (s₀ , ss) with L-sum m ds as ss
... | inj₁ (p , q) = inj₁ (cong₂ consM (gLleg-↑ˡ d (m ×ₙ d) s₀) p , q)
... | inj₂ (p , q) = inj₂ (cong₂ consM (gLleg-↑ˡ d (m ×ₙ d) s₀) p , q)
L-sum m (d ∷ ds) (Fin.suc a₀ , as) (s₀ , ss) =
  inj₁ (cong₂ consM (gLleg-↑ʳ d (m ×ₙ d) (combine a₀ s₀)) refl , refl)

R-sum : ∀ m ds (a : Qv (suc m) ds) (s : Index ds) →
  (gapp (gR (zipSuc ds m)) (nf (suc m) ds a s) ≡ nothing × preQ ds a ≡ nothing) ⊎
  Σ (Qv m ds) λ a′ → gapp (gR (zipSuc ds m)) (nf (suc m) ds a s) ≡ just (nf m ds a′ s) × preQ ds a ≡ just a′
R-sum m []       tt tt = inj₂ (tt , refl , refl)
R-sum m (d ∷ ds) (Fin.zero , as) (s₀ , ss) = inj₁ (cong₂ consM (gRleg-↑ˡ d (m ×ₙ d) s₀) refl , refl)
R-sum m (d ∷ ds) (Fin.suc a₀ , as) (s₀ , ss) with R-sum m ds as ss
... | inj₁ (p , q) = inj₁ (cong₂ consM (gRleg-↑ʳ d (m ×ₙ d) (combine a₀ s₀)) p , cong (consQ d ds a₀) q)
... | inj₂ (a′ , p , q) =
  inj₂ ((a₀ , a′) , cong₂ consM (gRleg-↑ʳ d (m ×ₙ d) (combine a₀ s₀)) p , cong (consQ d ds a₀) q)

------------------------------------------------------------------------
-- Entries of direct copies

copies-nf : ∀ m ds (T : Tensor ds) (a : Qv m ds) (s : Index ds) →
  copies m T (nf m ds a s) ≡ dgv m ds a ℚ.* T s
copies-nf zero    []       T tt tt = sym (QP.*-zeroˡ (T tt))
copies-nf zero    (d ∷ ds) T () s
copies-nf (suc m) ds       T a  s =
  trans (cong₂ ℚ._+_ eL eR)
    (trans (sym (QP.*-distribʳ-+ (T s) (allZ ds a) (maybe′ (dgv m ds) 0ℚ (preQ ds a))))
           (cong (ℚ._* T s) (sym (dgv-suc m ds a))))
  where
  z = zipSuc ds m
  x = nf (suc m) ds a s
  eL : act (left z) T x ≡ allZ ds a ℚ.* T s
  eL = trans (act-cong (left-sel z) (λ _ → refl) x) (trans (act-sel (gL z) T x) (sumL (L-sum m ds a s)))
    where
    sumL : _ → _
    sumL (inj₁ (p , q)) = trans (cong (maybe′ T 0ℚ) p) (sym (trans (cong (ℚ._* T s) q) (QP.*-zeroˡ (T s))))
    sumL (inj₂ (p , q)) = trans (cong (maybe′ T 0ℚ) p) (sym (trans (cong (ℚ._* T s) q) (QP.*-identityˡ (T s))))
  eR : act (right z) (copies m T) x ≡ maybe′ (dgv m ds) 0ℚ (preQ ds a) ℚ.* T s
  eR = trans (act-cong (right-sel z) (λ _ → refl) x) (trans (act-sel (gR z) (copies m T) x) (sumR (R-sum m ds a s)))
    where
    sumR : _ → _
    sumR (inj₁ (p , q)) = trans (cong (maybe′ (copies m T) 0ℚ) p)
      (sym (trans (cong (λ u → maybe′ (dgv m ds) 0ℚ u ℚ.* T s) q) (QP.*-zeroˡ (T s))))
    sumR (inj₂ (a′ , p , q)) = trans (cong (maybe′ (copies m T) 0ℚ) p)
      (trans (copies-nf m ds T a′ s) (sym (cong (λ u → maybe′ (dgv m ds) 0ℚ u ℚ.* T s) q)))

------------------------------------------------------------------------
-- Block numbers and positions of a Kronecker index.  A leg of the target of
--     copies (m·m′) (kron T T′) ⪰ kron (copies m T) (copies m′ T′)
-- has size (m·d)(m′·e); `remQuot` splits it into a leg of each factor and then into block number and position.

private
  variable
    ds es fs ds′ es′ fs′ : List ℕ

qa : ∀ m m′ → Zip _×ₙ_ ds es fs → Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′ → Index fs′ → Qv m ds
qa m m′ end end tt = tt
qa m m′ (leg {d} {e} z) (leg z′) (i , is) = proj₁ (remQuot {m} d (proj₁ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))) , qa m m′ z z′ is

sa : ∀ m m′ → Zip _×ₙ_ ds es fs → Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′ → Index fs′ → Index ds
sa m m′ end end tt = tt
sa m m′ (leg {d} {e} z) (leg z′) (i , is) = proj₂ (remQuot {m} d (proj₁ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))) , sa m m′ z z′ is

qb : ∀ m m′ → Zip _×ₙ_ ds es fs → Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′ → Index fs′ → Qv m′ es
qb m m′ end end tt = tt
qb m m′ (leg {d} {e} z) (leg z′) (i , is) = proj₁ (remQuot {m′} e (proj₂ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))) , qb m m′ z z′ is

tb : ∀ m m′ → Zip _×ₙ_ ds es fs → Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′ → Index fs′ → Index es
tb m m′ end end tt = tt
tb m m′ (leg {d} {e} z) (leg z′) (i , is) = proj₂ (remQuot {m′} e (proj₂ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))) , tb m m′ z z′ is

-- the two factors of the target index
xa-eta : ∀ m m′ (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′) (x : Index fs′) →
  proj₁ (unpair z′ x) ≡ nf m ds (qa m m′ z z′ x) (sa m m′ z z′ x)
xa-eta m m′ end end tt = refl
xa-eta m m′ (leg {d} {e} z) (leg z′) (i , is) =
  cong₂ _,_ (sym (FP.combine-remQuot {m} d (proj₁ (remQuot {m ×ₙ d} (m′ ×ₙ e) i)))) (xa-eta m m′ z z′ is)

xb-eta : ∀ m m′ (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′) (x : Index fs′) →
  proj₂ (unpair z′ x) ≡ nf m′ es (qb m m′ z z′ x) (tb m m′ z z′ x)
xb-eta m m′ end end tt = refl
xb-eta m m′ (leg {d} {e} z) (leg z′) (i , is) =
  cong₂ _,_ (sym (FP.combine-remQuot {m′} e (proj₂ (remQuot {m ×ₙ d} (m′ ×ₙ e) i)))) (xb-eta m m′ z z′ is)

-- Combined block numbers and positions: the index of the source.
cq : Zip _×ₙ_ ds es fs → ∀ {m m′} → Qv m ds → Qv m′ es → Qv (m ×ₙ m′) fs
cq end tt tt = tt
cq (leg z) (a , as) (b , bs) = combine a b , cq z as bs

rc : Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
rc end tt tt = tt
rc (leg z) (s , ss) (t , ts) = combine s t , rc z ss ts

rc-fst : ∀ (z : Zip _×ₙ_ ds es fs) s t → proj₁ (unpair z (rc z s t)) ≡ s
rc-fst end tt tt = refl
rc-fst (leg {d} {e} z) (s , ss) (t , ts) = cong₂ _,_ (cong proj₁ (FP.remQuot-combine s t)) (rc-fst z ss ts)

rc-snd : ∀ (z : Zip _×ₙ_ ds es fs) s t → proj₂ (unpair z (rc z s t)) ≡ t
rc-snd end tt tt = refl
rc-snd (leg {d} {e} z) (s , ss) (t , ts) = cong₂ _,_ (cong proj₂ (FP.remQuot-combine s t)) (rc-snd z ss ts)

ite-comb : ∀ {m m′} (a₀ c : Fin m) (b₀ d : Fin m′) (r u v : ℚ) → r ≡ u ℚ.* v →
  ite (combine a₀ b₀ FP.≟ combine c d) r 0ℚ ≡ ite (a₀ FP.≟ c) u 0ℚ ℚ.* ite (b₀ FP.≟ d) v 0ℚ
ite-comb a₀ c b₀ d r u v e with a₀ FP.≟ c | b₀ FP.≟ d | combine a₀ b₀ FP.≟ combine c d
... | yes p | yes q | yes _ = e
... | yes p | yes q | no ¬r = ⊥-elim (¬r (cong₂ combine p q))
... | yes p | no ¬q | yes r = ⊥-elim (¬q (proj₂ (FP.combine-injective a₀ b₀ c d r)))
... | yes p | no ¬q | no _  = sym (QP.*-zeroʳ u)
... | no ¬p | w     | yes r = ⊥-elim (¬p (proj₁ (FP.combine-injective a₀ b₀ c d r)))
... | no ¬p | w     | no _  = sym (QP.*-zeroˡ (ite w v 0ℚ))

eqQ-comb : ∀ (z : Zip _×ₙ_ ds es fs) {m m′} (a₀ : Fin m) (b₀ : Fin m′) (as : Qv m ds) (bs : Qv m′ es) →
  eqQ (combine a₀ b₀) fs (cq z as bs) ≡ eqQ a₀ ds as ℚ.* eqQ b₀ es bs
eqQ-comb end a₀ b₀ tt tt = sym (QP.*-identityˡ 1ℚ)
eqQ-comb (leg z) a₀ b₀ (c , as) (d , bs) = ite-comb a₀ c b₀ d _ _ _ (eqQ-comb z a₀ b₀ as bs)

dgv-comb : ∀ (z : Zip _×ₙ_ ds es fs) {m m′} (as : Qv m ds) (bs : Qv m′ es) →
  dgv (m ×ₙ m′) fs (cq z as bs) ≡ dgv m ds as ℚ.* dgv m′ es bs
dgv-comb end {m} {m′} tt tt = cnt-* m m′
dgv-comb (leg z) (a , as) (b , bs) = eqQ-comb z a b as bs

------------------------------------------------------------------------
-- The restriction

kleg : ∀ m m′ d e → Fin ((m ×ₙ d) ×ₙ (m′ ×ₙ e)) → Maybe (Fin ((m ×ₙ m′) ×ₙ (d ×ₙ e)))
kleg m m′ d e i =
  just (combine (combine (proj₁ (remQuot {m} d (proj₁ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))))
                         (proj₁ (remQuot {m′} e (proj₂ (remQuot {m ×ₙ d} (m′ ×ₙ e) i)))))
                (combine (proj₂ (remQuot {m} d (proj₁ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))))
                         (proj₂ (remQuot {m′} e (proj₂ (remQuot {m ×ₙ d} (m′ ×ₙ e) i))))))

kronPf : ∀ m m′ → Zip _×ₙ_ ds es fs → Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′ →
  Pf fs′ (map ((m ×ₙ m′) ×ₙ_) fs)
kronPf m m′ end end = []
kronPf m m′ (leg {d} {e} z) (leg z′) = kleg m m′ d e ∷ kronPf m m′ z z′

kronPf-gapp : ∀ m m′ (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′) (x : Index fs′) →
  gapp (kronPf m m′ z z′) x ≡
  just (nf (m ×ₙ m′) fs (cq z (qa m m′ z z′ x) (qb m m′ z z′ x)) (rc z (sa m m′ z z′ x) (tb m m′ z z′ x)))
kronPf-gapp m m′ end end tt = refl
kronPf-gapp m m′ (leg {d} {e} z) (leg z′) (i , is) rewrite kronPf-gapp m m′ z z′ is = refl

medialℚ : ∀ a b c d → (a ℚ.* b) ℚ.* (c ℚ.* d) ≡ (a ℚ.* c) ℚ.* (b ℚ.* d)
medialℚ = medial
  where open import Algebra.Properties.CommutativeSemigroup Q.*-commutativeSemigroup using (medial)

-- m·m′ copies of a Kronecker product restrict, by selectors, to the Kronecker product of m copies and m′ copies.
copies-kron : ∀ {ds es fs fs′} m m′ (z : Zip _×ₙ_ ds es fs) (z′ : Zip _×ₙ_ (map (m ×ₙ_) ds) (map (m′ ×ₙ_) es) fs′)
  (T : Tensor ds) (T′ : Tensor es) →
  SelRestricts (copies (m ×ₙ m′) (kron z T T′)) (kron z′ (copies m T) (copies m′ T′))
copies-kron {ds} {es} {fs} m m′ z z′ T T′ =
  restricts (selMaps (kronPf m m′ z z′)) eq , SelMaps-selMaps (kronPf m m′ z z′)
  where
  eq : act (selMaps (kronPf m m′ z z′)) (copies (m ×ₙ m′) (kron z T T′)) ≈ᵗ kron z′ (copies m T) (copies m′ T′)
  eq x =
    trans (act-sel (kronPf m m′ z z′) (copies (m ×ₙ m′) (kron z T T′)) x)
    (trans (cong (maybe′ (copies (m ×ₙ m′) (kron z T T′)) 0ℚ) (kronPf-gapp m m′ z z′ x))
    (trans (copies-nf (m ×ₙ m′) fs (kron z T T′) (cq z qA qB) (rc z sA tB))
    (trans (cong₂ ℚ._*_ (dgv-comb z qA qB) (cong₂ ℚ._*_ (cong T (rc-fst z sA tB)) (cong T′ (rc-snd z sA tB))))
    (trans (medialℚ (dgv m ds qA) (dgv m′ es qB) (T sA) (T′ tB))
    (sym (cong₂ ℚ._*_ (trans (cong (copies m T) (xa-eta m m′ z z′ x)) (copies-nf m ds T qA sA))
                      (trans (cong (copies m′ T′) (xb-eta m m′ z z′ x)) (copies-nf m′ es T′ qB tB))))))))
    where
    qA = qa m m′ z z′ x
    sA = sa m m′ z z′ x
    qB = qb m m′ z z′ x
    tB = tb m m′ z z′ x

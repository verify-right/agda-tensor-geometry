{-# OPTIONS --safe --without-K #-}
-- Evaluation of formal logarithm sums in prime-exponent vectors.
--
-- A formal logarithm sum over A (`Arithmetic.CroftonPrice.LogSum`) is a list of terms (n , c) denoting c·log₂ n.
-- `coeff n L` is the total coefficient of rank n; L ≋ L′ means equal coefficients at every rank.
-- Its value is the vector  ev [(n , c)] = c·λ(n)  (Arithmetic.PrimeVec), extended additively.
--
--   ev-++     ev (a ++ b) = ev a + ev b
--   ev-rank-1 the term (1 , c) evaluates to 0, since λ(1) = 0
--   ev-≋      L ≋ L′ ⇒ ev L = ev L′  (≋ = equal total coefficient of every rank)
--   ev-≋₁     the same if the coefficients of ranks n ≠ 1 agree: rank-1 terms are invisible.
--   ev-mul    ev [(m·n , c)] = ev [(m , c)] + ev [(n , c)]  for m, n ≥ 1.
--
-- Proof of ev-≋₁: for M above every rank, ev L (p) = Σ_{n<M} v_p(n)·coeff n L, so ev depends
-- on the coefficients only.
open import Arithmetic.OrderedAbGroup

module Arithmetic.PrimeVecEv (G : OrderedAbGroup) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as PE

open OrderedAbGroup G
open Laws G
open import Arithmetic.PrimeVec G
open import Relation.Binary.Reasoning.Setoid setoid
open import Arithmetic.PrimeExponent using (pv; pv-1; pv-mul)

ev : List (ℕ × Carrier) → Vec
ev [] = 𝟎
ev ((n , c) ∷ L) = lam c n ⊕ ev L

ev-++ : ∀ a b → ev (a ++ b) ≐ ev a ⊕ ev b
ev-++ [] b p = sym (identityˡ (ev b p))
ev-++ ((n , c) ∷ a) b p = trans (∙-cong refl (ev-++ a b p)) (sym (assoc (lam c n p) (ev a p) (ev b p)))

ev-rank-1 : ∀ c L → ev ((1 , c) ∷ L) ≐ ev L
ev-rank-1 c L p = trans (∙-cong (lam-1 c p) refl) (identityˡ (ev L p))

ev-mul : ∀ a b c → ev ((suc a ℕ.* suc b , c) ∷ []) ≐ ev ((suc a , c) ∷ []) ⊕ ev ((suc b , c) ∷ [])
ev-mul a b c p = trans (identityʳ _) (trans (lam-mul c a b p) (sym (∙-cong (identityʳ _) (identityʳ _))))

ev-singleton : ∀ n c → ev ((n , c) ∷ []) ≐ lam c n
ev-singleton n c p = identityʳ _

------------------------------------------------------------------
-- ev depends only on the coefficients

spread : ℕ → (ℕ → Carrier) → Carrier
spread zero f = ε
spread (suc M) f = spread M f ∙ f M

spread-cong : ∀ M {f g} → (∀ n → f n ≈ g n) → spread M f ≈ spread M g
spread-cong zero h = refl
spread-cong (suc M) h = ∙-cong (spread-cong M h) (h M)

spread-∙ : ∀ M f g → spread M (λ n → f n ∙ g n) ≈ spread M f ∙ spread M g
spread-∙ zero f g = sym (identityˡ ε)
spread-∙ (suc M) f g = trans (∙-cong (spread-∙ M f g) refl) (rearr _ _ _ _)

spread-ε : ∀ M {f} → (∀ n → f n ≈ ε) → spread M f ≈ ε
spread-ε zero h = refl
spread-ε (suc M) h = trans (∙-cong (spread-ε M h) (h M)) (identityʳ ε)

pickd : ∀ {r n : ℕ} → Dec (r PE.≡ n) → Carrier → Carrier
pickd (yes _) w = w
pickd (no _) _ = ε

pickd-no : ∀ {r n} (d : Dec (r PE.≡ n)) w → (r PE.≡ n → ⊥) → pickd d w ≈ ε
pickd-no (yes e) w ne = ⊥-elim (ne e)
pickd-no (no _) w ne = refl

pickd-yes : ∀ {r n} (d : Dec (r PE.≡ n)) w → r PE.≡ n → pickd d w ≈ w
pickd-yes (yes _) w e = refl
pickd-yes (no ne) w e = ⊥-elim (ne e)

-- only the term of rank r contributes
delta-below : ∀ p r w M → M ℕ.≤ r → spread M (λ n → pv p n · pickd (r NP.≟ n) w) ≈ ε
delta-below p r w zero le = refl
delta-below p r w (suc M) le = trans (∙-cong (delta-below p r w M (NP.<⇒≤ le)) (trans (·-cong (pv p M) (pickd-no (r NP.≟ M) w (λ e → NP.<-irrefl (PE.sym e) le))) (·-ε (pv p M)))) (identityʳ ε)

delta-from : ∀ p r w j → spread (j ℕ.+ suc r) (λ n → pv p n · pickd (r NP.≟ n) w) ≈ pv p r · w
delta-from p r w zero = trans (∙-cong (delta-below p r w r NP.≤-refl) (·-cong (pv p r) (pickd-yes (r NP.≟ r) w PE.refl))) (identityˡ _)
delta-from p r w (suc j) = trans (∙-cong (delta-from p r w j) (trans (·-cong (pv p _) (pickd-no (r NP.≟ (j ℕ.+ suc r)) w (λ e → NP.<-irrefl e (NP.m≤n+m (suc r) j)))) (·-ε (pv p _)))) (identityʳ _)

delta : ∀ p r w M → r ℕ.< M → spread M (λ n → pv p n · pickd (r NP.≟ n) w) ≈ pv p r · w
delta p r w M r<M = PE.subst (λ X → spread X (λ n → pv p n · pickd (r NP.≟ n) w) ≈ pv p r · w)
  (PE.trans (NP.+-comm (M ℕ.∸ suc r) (suc r)) (NP.m+[n∸m]≡n r<M)) (delta-from p r w (M ℕ.∸ suc r))

coeff : ℕ → List (ℕ × Carrier) → Carrier
coeff n [] = ε
coeff n ((r , w) ∷ L) = pickd (r NP.≟ n) w ∙ coeff n L

ev-spread : ∀ p L M → All (λ t → proj₁ t ℕ.< M) L → ev L p ≈ spread M (λ n → pv p n · coeff n L)
ev-spread p [] M [] = sym (spread-ε M (λ n → ·-ε (pv p n)))
ev-spread p ((r , w) ∷ L) M (r<M ∷ rs) = begin
  pv p r · w ∙ ev L p
    ≈⟨ ∙-cong (sym (delta p r w M r<M)) (ev-spread p L M rs) ⟩
  spread M (λ n → pv p n · pickd (r NP.≟ n) w) ∙ spread M (λ n → pv p n · coeff n L)
    ≈⟨ sym (spread-∙ M (λ n → pv p n · pickd (r NP.≟ n) w) (λ n → pv p n · coeff n L)) ⟩
  spread M (λ n → pv p n · pickd (r NP.≟ n) w ∙ pv p n · coeff n L)
    ≈⟨ spread-cong M (λ n → sym (·-∙ (pv p n) (pickd (r NP.≟ n) w) (coeff n L))) ⟩
  spread M (λ n → pv p n · coeff n ((r , w) ∷ L))
    ∎

bdr : List (ℕ × Carrier) → ℕ
bdr [] = 0
bdr ((r , w) ∷ L) = r ℕ.+ bdr L

rank< : ∀ L N → bdr L ℕ.≤ N → All (λ t → proj₁ t ℕ.< suc N) L
rank< [] N le = []
rank< ((r , w) ∷ L) N le = ℕ.s≤s (NP.≤-trans (NP.m≤m+n r (bdr L)) le) ∷ rank< L N (NP.≤-trans (NP.m≤n+m (bdr L) r) le)

rank-1-zero : ∀ p x → pv p 1 · x ≈ ε
rank-1-zero p x = ·-ℕ-cong (pv-1 p) x

coeff-case : ∀ p (L L′ : List (ℕ × Carrier)) n → (n PE.≢ 1 → coeff n L ≈ coeff n L′) → Dec (n PE.≡ 1) →
  pv p n · coeff n L ≈ pv p n · coeff n L′
coeff-case p L L′ n h (no ne) = ·-cong (pv p n) (h ne)
coeff-case p L L′ n h (yes PE.refl) = trans (rank-1-zero p _) (sym (rank-1-zero p _))

-- Rank-1 terms do not affect ev: equal coefficients at all ranks n ≠ 1 give equal vectors.
ev-≋₁ : ∀ {L L′} → (∀ n → n PE.≢ 1 → coeff n L ≈ coeff n L′) → ev L ≐ ev L′
ev-≋₁ {L} {L′} h p = begin
  ev L p ≈⟨ ev-spread p L M (rank< L (bdr L ℕ.+ bdr L′) (NP.m≤m+n (bdr L) (bdr L′))) ⟩
  spread M (λ n → pv p n · coeff n L) ≈⟨ spread-cong M (λ n → coeff-case p L L′ n (h n) (n NP.≟ 1)) ⟩
  spread M (λ n → pv p n · coeff n L′) ≈⟨ sym (ev-spread p L′ M (rank< L′ (bdr L ℕ.+ bdr L′) (NP.m≤n+m (bdr L′) (bdr L)))) ⟩
  ev L′ p ∎
  where M = suc (bdr L ℕ.+ bdr L′)

-- ev respects ≋.
ev-≋ : ∀ {L L′} → (∀ n → coeff n L ≈ coeff n L′) → ev L ≐ ev L′
ev-≋ {L} {L′} h = ev-≋₁ {L} {L′} (λ n _ → h n)

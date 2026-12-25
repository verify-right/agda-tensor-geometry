{-# OPTIONS --safe --without-K #-}
-- Weights of a Wick matching and of its block interchange.
--
-- For a kernel κ : α → α → K put κᵀ x y = - κ y x. For a matching S of l with r
-- (`Algebra.WickReverse`) with unmatched parts u (of l) and v (of r),
--
--   wS-reverse : wS κᵀ (reverse S) = (-1)^(|l||r| + |u||v|) · wS κ S.
--
-- Combined with the exchange of blocks `normal-append-swap` it gives, for the
-- term of the Wick expansion with residual u ++ v,
--
--   term-reverse : wS κᵀ (reverse S) • normal (v ++ u)
--                    = (-1)^(|l||r|) • (wS κ S • normal (u ++ v)).
--
-- `wS` is the weight `Algebra.Wick` ... `weight` of `forget S`; it is defined
-- on `Split` so that it needs no contraction relations for κᵀ.
--
-- Source: Lean `Fermion.Matching.weight_skipCol`, `weight_pairAt`,
-- `weight_reverse`, `sign_skip`, `sign_pair` (`WickReversalSign.lean`) and
-- `Fermion.wickTerm_reverse` (`WickReversalTerms.lean`) in openai_math
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickReversalSign.lean).
-- Differences: signs are `sp n`; the Lean exponent
-- `|l||r| + (|l|-e)(|r|-e)` is written `|l||r| + |u||v|` (no truncated
-- subtraction, since |u| = |l|-e and |v| = |r|-e by `length-left`,
-- `length-right`); the sign-pair/sign-skip identities are the lemmas
-- `sign-skip`, `sign-pair`, proved by parity.
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Algebra.Wick using (CentralEmbedding; module Algebra; module Deletion)
open import Algebra.WickReverse using (module Reverse)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

module Algebra.WickReverseWeight {c ℓ d m} (K : CommutativeRing c ℓ) (E : Ring d m)
                        (S : CentralEmbedding K E) {a} {α : Set a}
                        (C A : α → Ring.Carrier E)
                        (hcc : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (C x) (C y)) (Ring._*_ E (C y) (C x))) (Ring.0# E))
                        (haa : ∀ x y → Ring._≈_ E (Ring._+_ E (Ring._*_ E (A x) (A y)) (Ring._*_ E (A y) (A x))) (Ring.0# E))
                        where

private module K = CommutativeRing K
open Ring E
open CentralEmbedding S
open Algebra K E S
open Fields {α = α} C A
open Deletion {a} {α}
open Reverse {a} {α}
open import Algebra.WickSkew K E S C A hcc haa using (sp-+; normal-append-swap)
open import Data.Nat.Tactic.RingSolver as NR using ()
open import Data.Nat.Properties using (*-comm)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Ring.IntegerSolver K as RS


κᵀ : (α → α → K.Carrier) → α → α → K.Carrier
κᵀ κ x y = K.- κ y x

-- κ-weight of a matching: the weight of `forget`.
wS : (α → α → K.Carrier) → ∀ {l r u v} → Split l r u v → K.Carrier
wS κ nil = K.1#
wS κ (skip S) = wS κ S
wS κ (pair {x} {y} {l} d S) = (sp (length l) K.* (sgnΔ d K.* κ x y)) K.* wS κ S

------------------------------------------------------------------------
-- Signs

sp-dbl : ∀ n → sp (n ℕ.+ n) K.≈ K.1#
sp-dbl n = K.trans (sp-+ n n) (sp-sp n)

-- adding an even number does not change the sign
sp-even : ∀ n k → sp (n ℕ.+ (k ℕ.+ k)) K.≈ sp n
sp-even n k = K.trans (sp-+ n (k ℕ.+ k)) (K.trans (K.*-cong K.refl (sp-dbl k)) (K.*-identityʳ _))

sp-≡ : ∀ {n k} → n ≡ k → sp n K.≈ sp k
sp-≡ e = K.reflexive (P.cong sp e)

nat-skip : ∀ L U q V → suc L ℕ.* (q ℕ.+ V) ℕ.+ suc U ℕ.* V ≡ (q ℕ.+ (L ℕ.* (q ℕ.+ V) ℕ.+ U ℕ.* V)) ℕ.+ (V ℕ.+ V)
nat-skip = NR.solve-∀

sign-skip : ∀ L U R V q → R ≡ q ℕ.+ V →
  sp (suc L ℕ.* R ℕ.+ suc U ℕ.* V) K.≈ sp q K.* sp (L ℕ.* R ℕ.+ U ℕ.* V)
sign-skip L U R V q P.refl =
  K.trans (sp-≡ (nat-skip L U q V))
    (K.trans (sp-even (q ℕ.+ (L ℕ.* (q ℕ.+ V) ℕ.+ U ℕ.* V)) V) (sp-+ q (L ℕ.* (q ℕ.+ V) ℕ.+ U ℕ.* V)))

nat-pair : ∀ L U V R' → suc L ℕ.* suc R' ℕ.+ U ℕ.* V ≡ (suc R' ℕ.+ (L ℕ.* R' ℕ.+ U ℕ.* V)) ℕ.+ L
nat-pair = NR.solve-∀

-- sp T · sp L = - (sp R' · sp N)  for T = (R'+1) + N + L
sign-pair : ∀ R' N L → sp ((suc R' ℕ.+ N) ℕ.+ L) K.* sp L K.≈ K.- (sp R' K.* sp N)
sign-pair R' N L = begin
  sp ((suc R' ℕ.+ N) ℕ.+ L) K.* sp L ≈⟨ K.*-cong (sp-+ (suc R' ℕ.+ N) L) K.refl ⟩
  (sp (suc R' ℕ.+ N) K.* sp L) K.* sp L ≈⟨ K.*-assoc _ _ _ ⟩
  sp (suc R' ℕ.+ N) K.* (sp L K.* sp L) ≈⟨ K.*-cong K.refl (sp-sp L) ⟩
  sp (suc R' ℕ.+ N) K.* K.1# ≈⟨ K.*-identityʳ _ ⟩
  sp (suc R' ℕ.+ N) ≈⟨ sp-+ (suc R') N ⟩
  (K.- sp R') K.* sp N ≈⟨ RS.solve 2 (λ r n → (RS.:- r) RS.:* n RS.:= RS.:- (r RS.:* n)) K.refl _ _ ⟩
  K.- (sp R' K.* sp N) ∎
  where open import Relation.Binary.Reasoning.Setoid K.setoid

------------------------------------------------------------------------
-- Weights of the building blocks

wS-skipCol : ∀ κ x {l r u v} (S : Split l r u v) →
             wS κ (skipCol x S) K.≈ sp (edges S) K.* wS κ S
wS-skipCol κ x nil      = K.sym (K.*-identityˡ K.1#)
wS-skipCol κ x (skip S) = wS-skipCol κ x S
wS-skipCol κ x (pair {y} {z} {l} d S) =
  K.trans (K.*-cong K.refl (wS-skipCol κ x S))
    (RS.solve 5 (λ a g k s w →
        (a RS.:* ((RS.:- g) RS.:* k)) RS.:* (s RS.:* w)
          RS.:= (RS.:- s) RS.:* ((a RS.:* (g RS.:* k)) RS.:* w))
      K.refl (sp (length l)) (sgnΔ d) (κ y z) (sp (edges S)) (wS κ S))

wS-pairAt : ∀ κ x {y l r r' u v} (d : Del y r r') (S : Split r' l v u) →
            wS κ (pairAt x d S) K.≈ (sp (length r') K.* (sgnΔ d K.* κ y x)) K.* wS κ S
wS-pairAt κ x here      S = K.refl
wS-pairAt κ x {y = y} (there d) (skip {z} {r1'} S) =
  K.trans (wS-pairAt κ x d S)
    (RS.solve 4 (λ b g k w →
        (b RS.:* (g RS.:* k)) RS.:* w
          RS.:= ((RS.:- b) RS.:* ((RS.:- g) RS.:* k)) RS.:* w)
      K.refl (sp (length r1')) (sgnΔ d) (κ y x) (wS κ S))
wS-pairAt κ x {y = y} (there d) (pair {z} {w} {r1'} e S) =
  K.trans (K.*-cong K.refl (wS-pairAt κ x d S))
  (K.trans (K.*-cong (K.*-cong (sp-del d) K.refl) K.refl)
    (RS.solve 6 (λ b ge k1 gd k2 v →
        ((RS.:- b) RS.:* ((RS.:- ge) RS.:* k1)) RS.:* ((b RS.:* (gd RS.:* k2)) RS.:* v)
          RS.:= ((RS.:- b) RS.:* ((RS.:- gd) RS.:* k2)) RS.:* ((b RS.:* (ge RS.:* k1)) RS.:* v))
      K.refl (sp (length r1')) (sgnΔ e) (κ z w) (sgnΔ d) (κ y x) (wS κ S)))

wS-noCols : ∀ κ r → wS κ (noCols r) K.≈ K.1#
wS-noCols κ []      = K.refl
wS-noCols κ (z ∷ r) = wS-noCols κ r

------------------------------------------------------------------------
-- Weight of the block interchange

nat-pair' : ∀ L U V R R' → R ≡ suc R' →
  suc L ℕ.* R ℕ.+ U ℕ.* V ≡ (suc R' ℕ.+ (L ℕ.* R' ℕ.+ U ℕ.* V)) ℕ.+ L
nat-pair' L U V R R' P.refl = nat-pair L U V R'

wS-reverse : ∀ κ {l r u v} (S : Split l r u v) →
  wS (κᵀ κ) (reverse S) K.≈ sp (length l ℕ.* length r ℕ.+ length u ℕ.* length v) K.* wS κ S
wS-reverse κ (nil {r}) = K.trans (wS-noCols _ r) (K.sym (K.*-identityˡ K.1#))
wS-reverse κ (skip {x} {l} {r} {u} {v} S) =
  K.trans (wS-skipCol (κᵀ κ) x (reverse S))
  (K.trans (K.*-cong (sp-≡ (edges-reverse S)) (wS-reverse κ S))
  (K.trans (K.sym (K.*-assoc _ _ _))
    (K.*-cong (K.sym (sign-skip (length l) (length u) (length r) (length v) (edges S)
                       (length-right S))) K.refl)))
wS-reverse κ (pair {x} {y} {l} {r} {r'} {u} {v} d S) =
  K.trans (wS-pairAt (κᵀ κ) x d (reverse S))
  (K.trans (K.*-cong K.refl (wS-reverse κ S))
  (K.trans (RS.solve 5 (λ b g k sN w →
        (b RS.:* (g RS.:* (RS.:- k))) RS.:* (sN RS.:* w)
          RS.:= (RS.:- (b RS.:* sN)) RS.:* ((g RS.:* k) RS.:* w))
      K.refl (sp (length r')) (sgnΔ d) (κ x y) (sp (length l ℕ.* length r' ℕ.+ length u ℕ.* length v)) (wS κ S))
  (K.trans (K.*-cong (K.sym (sign-pair (length r') (length l ℕ.* length r' ℕ.+ length u ℕ.* length v) (length l))) K.refl)
  (K.trans (RS.solve 5 (λ sT sL g k w →
        (sT RS.:* sL) RS.:* ((g RS.:* k) RS.:* w)
          RS.:= sT RS.:* ((sL RS.:* (g RS.:* k)) RS.:* w))
      K.refl _ (sp (length l)) (sgnΔ d) (κ x y) (wS κ S))
    (K.*-cong (K.sym (sp-≡ (nat-pair' (length l) (length u) (length v) (length r) (length r') (length-del d)))) K.refl)))))

------------------------------------------------------------------------
-- Terms of the Wick expansion

open Ring E using ()
private
  nat-sym : ∀ A U V → A ℕ.+ U ℕ.* V ℕ.+ V ℕ.* U ≡ A ℕ.+ (U ℕ.* V ℕ.+ U ℕ.* V)
  nat-sym = NR.solve-∀

  sp-cancel : ∀ A U V → sp (A ℕ.+ U ℕ.* V) K.* sp (V ℕ.* U) K.≈ sp A
  sp-cancel A U V = K.trans (K.sym (sp-+ (A ℕ.+ U ℕ.* V) (V ℕ.* U)))
                      (K.trans (sp-≡ (nat-sym A U V)) (sp-even A (U ℕ.* V)))

term-reverse : ∀ κ {l r u v} (S : Split l r u v) →
  wS (κᵀ κ) (reverse S) • normal (v ++ u)
    ≈ sp (length l ℕ.* length r) • (wS κ S • normal (u ++ v))
term-reverse κ {l} {r} {u} {v} S = begin
  w' • normal (v ++ u)
    ≈⟨ •-cong K.refl (normal-append-swap v u) ⟩
  w' • (sp (length v ℕ.* length u) • normal (u ++ v))
    ≈⟨ sym (•-* _ _ _) ⟩
  (w' K.* sp (length v ℕ.* length u)) • normal (u ++ v)
    ≈⟨ •-cong (K.trans (K.*-cong (wS-reverse κ S) K.refl) (K.trans
         (RS.solve 3 (λ t w s → (t RS.:* w) RS.:* s RS.:= (t RS.:* s) RS.:* w) K.refl _ _ _)
         (K.*-cong (sp-cancel (length l ℕ.* length r) (length u) (length v)) K.refl))) refl ⟩
  (sp (length l ℕ.* length r) K.* wS κ S) • normal (u ++ v)
    ≈⟨ •-* _ _ _ ⟩
  sp (length l ℕ.* length r) • (wS κ S • normal (u ++ v)) ∎
  where
    w' = wS (κᵀ κ) (reverse S)
    open import Relation.Binary.Reasoning.Setoid setoid

{-# OPTIONS --safe --without-K #-}
-- Both round trips for the coordinate embedding `emb` of
-- Arithmetic.GroupedWordProjection.
--
--   Fin ((d + e) ^ n)  ≃  Σ (Vec Bool n) (λ w → Fin (d ^ ones w * e ^ zeros w))
--
-- `wordLeg` reads the word, `blockOf` reads the block index, and `emb` is the
-- inverse. `emb-retract` and `emb-section` are the two triangle identities.
-- `emb-injective` is the word, by `emb-word`, together with the block, by
-- `emb-section`.
--
-- WordReassembly.classify is a different, private, one-leg vector decomposition
-- and is not used.
--
-- Source. The binomial decomposition (S ⊕ T)^{⊗n} = ⊕_k ⟨C(n,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(n−k)}
-- (V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384
-- (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102; Christandl, Vrana,
-- Zuiddam, J. Amer. Math. Soc. 36 (2023), §2, https://arxiv.org/abs/1709.07851).
-- This is the inverse of `emb`, elementary, not a formal port. It is the finite
-- coordinate prerequisite of Eto, Theorem 3.5(a),
-- https://hexagonmath.org/pdf/2612.04265v1#page=10.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WordClassification {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc; _^_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Fin.Base using (Fin; combine; remQuot; splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; splitAt-↑ˡ; splitAt-↑ʳ; splitAt⁻¹-↑ˡ; splitAt⁻¹-↑ʳ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.WordCoordinates using (ones; zeros)
open import Arithmetic.WordTagDelta R using (side)
import Arithmetic.GroupedWordProjection R as G

module _ {d e : ℕ} where

  private
    -- Fix the alphabets. Inferring them from a product forces Agda to invert
    -- multiplication, which does not reduce `d ^ suc n = d * d ^ n`.
    emb : ∀ {n} (w : Vec Bool n) →
          Fin (d ^ ones w *ₙ e ^ zeros w) → Fin ((d +ₙ e) ^ n)
    emb = G.emb {d} {e}

    wordLeg : ∀ n → Fin ((d +ₙ e) ^ n) → Vec Bool n
    wordLeg = G.wordLeg {d} {e}

    wordLeg-combine : ∀ n (h : Fin (d +ₙ e)) (r : Fin ((d +ₙ e) ^ n)) →
                      wordLeg (suc n) (combine h r) ≡ side (splitAt d h) ∷ wordLeg n r
    wordLeg-combine = G.wordLeg-combine {d} {e}

    emb-word : ∀ {n} (w : Vec Bool n) x → wordLeg n (emb w x) ≡ w
    emb-word = G.emb-word {d} {e}

    Dom : ∀ {n} → Vec Bool n → Set
    Dom w = Fin (d ^ ones w *ₙ e ^ zeros w)

    fin-zero : Fin 0 → ⊥
    fin-zero ()

    ------------------------------------------------------------------------
    -- Computation rules. `emb` binds `remQuot` in a let, so the rules are
    -- propositional. Products are not reassociated. The helper matches the
    -- quotient equality, not the proof returned by `remQuot-combine`.

    emb-true : ∀ {n} (w : Vec Bool n) (k : Fin d) (s : Fin (d ^ ones w)) (r : Fin (e ^ zeros w)) →
      emb (true ∷ w) (combine {d *ₙ d ^ ones w} {e ^ zeros w} (combine {d} {d ^ ones w} k s) r)
      ≡ combine {d +ₙ e} {(d +ₙ e) ^ n} (k ↑ˡ e) (emb w (combine {d ^ ones w} {e ^ zeros w} s r))
    emb-true {n} w k s r = trans (cast-outer (remQuot-combine p0 r)) (cast-inner (remQuot-combine k s))
      where
      m = d ^ ones w
      z = e ^ zeros w
      p0 = combine {d} {m} k s
      x = combine {d *ₙ m} {z} p0 r
      cast-outer : ∀ {q} (eq : remQuot {d *ₙ m} z x ≡ q) →
        emb (true ∷ w) x ≡
        combine {d +ₙ e} {(d +ₙ e) ^ n}
          (proj₁ (remQuot {d} m (proj₁ q)) ↑ˡ e)
          (emb w (combine (proj₂ (remQuot {d} m (proj₁ q))) (proj₂ q)))
      cast-outer refl = refl
      cast-inner : ∀ {qs} (eq : remQuot {d} m p0 ≡ qs) →
        combine {d +ₙ e} {(d +ₙ e) ^ n}
          (proj₁ (remQuot {d} m p0) ↑ˡ e)
          (emb w (combine (proj₂ (remQuot {d} m p0)) r))
        ≡ combine {d +ₙ e} {(d +ₙ e) ^ n} (proj₁ qs ↑ˡ e) (emb w (combine (proj₂ qs) r))
      cast-inner refl = refl

    emb-false : ∀ {n} (w : Vec Bool n) (p : Fin (d ^ ones w)) (j : Fin e) (s : Fin (e ^ zeros w)) →
      emb (false ∷ w) (combine {d ^ ones w} {e *ₙ e ^ zeros w} p (combine {e} {e ^ zeros w} j s))
      ≡ combine {d +ₙ e} {(d +ₙ e) ^ n} (d ↑ʳ j) (emb w (combine {d ^ ones w} {e ^ zeros w} p s))
    emb-false {n} w p j s = trans (cast-outer (remQuot-combine p u0)) (cast-inner (remQuot-combine j s))
      where
      m = d ^ ones w
      z = e ^ zeros w
      u0 = combine {e} {z} j s
      x = combine {m} {e *ₙ z} p u0
      cast-outer : ∀ {q} (eq : remQuot {m} (e *ₙ z) x ≡ q) →
        emb (false ∷ w) x ≡
        combine {d +ₙ e} {(d +ₙ e) ^ n}
          (d ↑ʳ proj₁ (remQuot {e} z (proj₂ q)))
          (emb w (combine (proj₁ q) (proj₂ (remQuot {e} z (proj₂ q)))))
      cast-outer refl = refl
      cast-inner : ∀ {qs} (eq : remQuot {e} z u0 ≡ qs) →
        combine {d +ₙ e} {(d +ₙ e) ^ n}
          (d ↑ʳ proj₁ (remQuot {e} z u0))
          (emb w (combine p (proj₂ (remQuot {e} z u0))))
        ≡ combine {d +ₙ e} {(d +ₙ e) ^ n} (d ↑ʳ proj₁ qs) (emb w (combine p (proj₂ qs)))
      cast-inner refl = refl

    ------------------------------------------------------------------------
    -- Block index. Same `remQuot` as `wordLeg`. On `inj₁` insert the head
    -- by `combine (combine k _) _`. On `inj₂` insert it by `combine _ (combine j _)`.

    -- The length is an argument. `(d + e) ^ n` does not determine `n`.
    inserted : ∀ n (t : Fin ((d +ₙ e) ^ n)) (s : Fin d ⊎ Fin e) →
               Dom (wordLeg n t) →
               Dom (side s ∷ wordLeg n t)
    inserted n t (inj₁ k) b =
      combine {d *ₙ m} {z}
        (combine {d} {m} k (proj₁ (remQuot {m} z b)))
        (proj₂ (remQuot {m} z b))
      where
      w = wordLeg n t
      m = d ^ ones w
      z = e ^ zeros w
    inserted n t (inj₂ j) b =
      combine {m} {e *ₙ z}
        (proj₁ (remQuot {m} z b))
        (combine {e} {z} j (proj₂ (remQuot {m} z b)))
      where
      w = wordLeg n t
      m = d ^ ones w
      z = e ^ zeros w

    block-ins : ∀ n (h : Fin (d +ₙ e)) (t : Fin ((d +ₙ e) ^ n)) →
                Dom (wordLeg n t) →
                Dom (side (splitAt d h) ∷ wordLeg n t)
    block-ins n h t b = inserted n t (splitAt d h) b

  blockOf : ∀ n (x : Fin ((d +ₙ e) ^ n)) →
            Fin (d ^ ones (G.wordLeg {d} {e} n x) *ₙ e ^ zeros (G.wordLeg {d} {e} n x))
  blockOf zero    x = x
  blockOf (suc n) x =
    block-ins n
      (proj₁ (remQuot {d +ₙ e} ((d +ₙ e) ^ n) x))
      (proj₂ (remQuot {d +ₙ e} ((d +ₙ e) ^ n) x))
      (blockOf n (proj₂ (remQuot {d +ₙ e} ((d +ₙ e) ^ n) x)))

  emb-retract : ∀ n (x : Fin ((d +ₙ e) ^ n)) →
                G.emb {d} {e} {n} (G.wordLeg {d} {e} n x) (blockOf n x) ≡ x
  emb-retract zero    x = refl
  -- Case on copies of the alphabets, not on `d + e`.
  -- `with` on the sum is ill-typed: the sum occurs inside `wordLeg` and `^`.
  -- Both copies empty: `(0 + 0) ^ suc n = 0`. Transport the coordinate along
  -- `d ≡ 0` and `e ≡ 0`, then discharge it. A successor copy leaves the
  -- coordinate in `Fin ((d + e) ^ suc n)`, so `remQuot` runs at `d + e`.
  emb-retract (suc n) x = go d e refl refl (emb-retract n) x
    where
    IH : Set
    IH = ∀ (t : Fin ((d +ₙ e) ^ n)) → emb (wordLeg n t) (blockOf n t) ≡ t

    pos : IH → (y : Fin ((d +ₙ e) ^ suc n)) →
          emb (wordLeg (suc n) y) (blockOf (suc n) y) ≡ y
    pos ih y =
      trans (retract-ht (proj₁ rq) (proj₂ rq))
            (combine-remQuot {d +ₙ e} ((d +ₙ e) ^ n) y)
      where
      rq = remQuot {d +ₙ e} ((d +ₙ e) ^ n) y

      retract-ht : ∀ (h : Fin (d +ₙ e)) (t : Fin ((d +ₙ e) ^ n)) →
        emb (side (splitAt d h) ∷ wordLeg n t) (block-ins n h t (blockOf n t)) ≡ combine h t
      retract-ht h t = step (splitAt d h) refl
        where
        w = wordLeg n t
        b = blockOf n t
        m = d ^ ones w
        z = e ^ zeros w

        step : ∀ (u : Fin d ⊎ Fin e) → splitAt d h ≡ u →
               emb (side u ∷ w) (inserted n t u b) ≡ combine h t
        step (inj₁ k) eq =
          trans (emb-true w k (proj₁ (remQuot {m} z b)) (proj₂ (remQuot {m} z b)))
          (trans (cong (λ β → combine {d +ₙ e} {(d +ₙ e) ^ n} (k ↑ˡ e) (emb w β))
                       (combine-remQuot {m} z b))
          (trans (cong (combine {d +ₙ e} {(d +ₙ e) ^ n} (k ↑ˡ e))
                       (ih t))
                 (cong (λ hh → combine {d +ₙ e} {(d +ₙ e) ^ n} hh t)
                       (splitAt⁻¹-↑ˡ eq))))
        step (inj₂ j) eq =
          trans (emb-false w (proj₁ (remQuot {m} z b)) j (proj₂ (remQuot {m} z b)))
          (trans (cong (λ β → combine {d +ₙ e} {(d +ₙ e) ^ n} (d ↑ʳ j) (emb w β))
                       (combine-remQuot {m} z b))
          (trans (cong (combine {d +ₙ e} {(d +ₙ e) ^ n} (d ↑ʳ j))
                       (ih t))
                 (cong (λ hh → combine {d +ₙ e} {(d +ₙ e) ^ n} hh t)
                       (splitAt⁻¹-↑ʳ eq))))

    cast-base : ∀ {m d′ e′} → d ≡ d′ → e ≡ e′ →
                Fin ((d +ₙ e) ^ m) → Fin ((d′ +ₙ e′) ^ m)
    cast-base {m} eqd eqe y = subst Fin (cong (_^ m) (cong₂ _+ₙ_ eqd eqe)) y

    go : ∀ d′ e′ (eqd : d ≡ d′) (eqe : e ≡ e′) → IH →
         (y : Fin ((d +ₙ e) ^ suc n)) →
         emb (wordLeg (suc n) y) (blockOf (suc n) y) ≡ y
    go zero    zero    eqd eqe ih y = ⊥-elim (fin-zero (cast-base {suc n} eqd eqe y))
    go (suc _) e′      eqd eqe ih y = pos ih y
    go zero    (suc _) eqd eqe ih y = pos ih y

  private
    -- Right zero of multiplication. Used only to see that a false step with
    -- an empty right alphabet has no block index: `m * 0` is not `0` by the
    -- computation rule of `_*_`.
    mul-zeroʳ : ∀ n → n *ₙ 0 ≡ 0
    mul-zeroʳ zero    = refl
    mul-zeroʳ (suc n) = mul-zeroʳ n

    vtail : ∀ {n} {x y : Vec Bool n} {b} → b ∷ x ≡ b ∷ y → x ≡ y
    vtail {b = true}  refl = refl
    vtail {b = false} refl = refl

    rebuildT : ∀ {n} (w : Vec Bool n) (k : Fin d) → Dom w → Dom (true ∷ w)
    rebuildT w k β =
      combine {d *ₙ d ^ ones w} {e ^ zeros w}
        (combine {d} {d ^ ones w} k (proj₁ (remQuot {d ^ ones w} (e ^ zeros w) β)))
        (proj₂ (remQuot {d ^ ones w} (e ^ zeros w) β))

    rebuildF : ∀ {n} (w : Vec Bool n) (j : Fin e) → Dom w → Dom (false ∷ w)
    rebuildF w j β =
      combine {d ^ ones w} {e *ₙ e ^ zeros w}
        (proj₁ (remQuot {d ^ ones w} (e ^ zeros w) β))
        (combine {e} {e ^ zeros w} j (proj₂ (remQuot {d ^ ones w} (e ^ zeros w) β)))

    rebuildT-combine : ∀ {n} (w : Vec Bool n) (k : Fin d) (s : Fin (d ^ ones w)) (r : Fin (e ^ zeros w)) →
      rebuildT w k (combine {d ^ ones w} {e ^ zeros w} s r) ≡
      combine {d *ₙ d ^ ones w} {e ^ zeros w} (combine {d} {d ^ ones w} k s) r
    rebuildT-combine w k s r = cast (remQuot-combine s r)
      where
      β = combine {d ^ ones w} {e ^ zeros w} s r
      cast : ∀ {q} (eq : remQuot {d ^ ones w} (e ^ zeros w) β ≡ q) →
        rebuildT w k β ≡
        combine {d *ₙ d ^ ones w} {e ^ zeros w} (combine {d} {d ^ ones w} k (proj₁ q)) (proj₂ q)
      cast refl = refl

    rebuildF-combine : ∀ {n} (w : Vec Bool n) (p : Fin (d ^ ones w)) (j : Fin e) (s : Fin (e ^ zeros w)) →
      rebuildF w j (combine {d ^ ones w} {e ^ zeros w} p s) ≡
      combine {d ^ ones w} {e *ₙ e ^ zeros w} p (combine {e} {e ^ zeros w} j s)
    rebuildF-combine w p j s = cast (remQuot-combine p s)
      where
      β = combine {d ^ ones w} {e ^ zeros w} p s
      cast : ∀ {q} (eq : remQuot {d ^ ones w} (e ^ zeros w) β ≡ q) →
        rebuildF w j β ≡
        combine {d ^ ones w} {e *ₙ e ^ zeros w} (proj₁ q) (combine {e} {e ^ zeros w} j (proj₂ q))
      cast refl = refl

    block-nat : ∀ n {x y : Fin ((d +ₙ e) ^ n)} (eq : x ≡ y) →
                subst Dom (cong (wordLeg n) eq) (blockOf n x) ≡ blockOf n y
    block-nat n refl = refl

    -- Push a block across a known word equality. The resulting recovery proof
    -- is `trans (sym eq) pw`, so the two proofs are not identified.
    bridge-from : ∀ {n} {a b c : Vec Bool n} {xa : Dom a} {xb : Dom b}
                  (eq : a ≡ b) (br : subst Dom eq xa ≡ xb) (pw : a ≡ c) →
                  subst Dom pw xa ≡ subst Dom (trans (sym eq) pw) xb
    bridge-from refl br pw = cong (subst Dom pw) br

    subst-subst : ∀ {n} {x y z : Vec Bool n} (p : x ≡ y) {q : y ≡ z} {b : Dom x} →
                  subst Dom q (subst Dom p b) ≡ subst Dom (trans p q) b
    subst-subst refl = refl

    subst-sym-subst : ∀ {n} {x y : Vec Bool n} (p : x ≡ y) {b : Dom x} →
                      subst Dom (sym p) (subst Dom p b) ≡ b
    subst-sym-subst refl = refl

    -- `wordLeg (suc n) (combine h t)` is `wordLeg-combine`, the congruence of
    -- `remQuot-combine` below. Matching that quotient replaces the block.
    open-quot : ∀ n (y : Fin ((d +ₙ e) ^ suc n)) {q}
                (eq : remQuot {d +ₙ e} ((d +ₙ e) ^ n) y ≡ q) →
                subst Dom
                  (cong (λ q′ → side (splitAt d (proj₁ q′)) ∷ wordLeg n (proj₂ q′)) eq)
                  (blockOf (suc n) y)
                ≡ block-ins n (proj₁ q) (proj₂ q) (blockOf n (proj₂ q))
    open-quot n y refl = refl

    inserted-cong : ∀ n (t : Fin ((d +ₙ e) ^ n)) {u v : Fin d ⊎ Fin e}
                    (eq : u ≡ v) (β : Dom (wordLeg n t)) →
                    subst Dom (cong (λ s → side s ∷ wordLeg n t) eq) (inserted n t u β)
                    ≡ inserted n t v β
    inserted-cong n t refl β = refl

    inserted-true : ∀ n (t : Fin ((d +ₙ e) ^ n)) (k : Fin d) (β : Dom (wordLeg n t)) →
                    inserted n t (inj₁ k) β ≡ rebuildT (wordLeg n t) k β
    inserted-true n t k β = refl

    inserted-false : ∀ n (t : Fin ((d +ₙ e) ^ n)) (j : Fin e) (β : Dom (wordLeg n t)) →
                     inserted n t (inj₂ j) β ≡ rebuildF (wordLeg n t) j β
    inserted-false n t j β = refl

    move-cons-t : ∀ {n} {w1 w2 : Vec Bool n} (k : Fin d) {β : Dom w1}
                  (p : true ∷ w1 ≡ true ∷ w2) →
                  subst Dom p (rebuildT w1 k β) ≡ rebuildT w2 k (subst Dom (vtail p) β)
    move-cons-t k refl = refl

    move-cons-f : ∀ {n} {w1 w2 : Vec Bool n} (j : Fin e) {β : Dom w1}
                  (p : false ∷ w1 ≡ false ∷ w2) →
                  subst Dom p (rebuildF w1 j β) ≡ rebuildF w2 j (subst Dom (vtail p) β)
    move-cons-f j refl = refl

    -- Transport the section from a canonical block index to an equal one.
    transport-goal : ∀ {n} {w : Vec Bool n} {b0 b : Dom w}
                     (eq : b0 ≡ b)
                     (hyp : (pw0 : wordLeg n (emb w b0) ≡ w) →
                            subst Dom pw0 (blockOf n (emb w b0)) ≡ b0)
                     (pw : wordLeg n (emb w b) ≡ w) →
                     subst Dom pw (blockOf n (emb w b)) ≡ b
    transport-goal {n} {w} {b0} {b} eq hyp pw =
      trans (sym (step pw)) (trans (hyp pw0) eq)
      where
      eqE : emb w b0 ≡ emb w b
      eqE = cong (emb w) eq
      eqW : wordLeg n (emb w b0) ≡ wordLeg n (emb w b)
      eqW = cong (wordLeg n) eqE
      pw0 : wordLeg n (emb w b0) ≡ w
      pw0 = trans eqW pw
      step : (pw′ : wordLeg n (emb w b) ≡ w) →
             subst Dom (trans eqW pw′) (blockOf n (emb w b0)) ≡
             subst Dom pw′ (blockOf n (emb w b))
      step pw′ =
        trans (sym (subst-subst eqW))
              (cong (subst Dom pw′) (block-nat n eqE))

    -- Section at a true block that is already `combine (combine k s) r`.
    -- The induction hypothesis is an argument, so the recursive call stays
    -- on the tail word in `sectionG`.
    canon-true : ∀ {n} (w : Vec Bool n)
                 (ih : ∀ (c : Dom w) (pwT : wordLeg n (emb w c) ≡ w) →
                         subst Dom pwT (blockOf n (emb w c)) ≡ c)
                 (k : Fin d) (s : Fin (d ^ ones w)) (r : Fin (e ^ zeros w)) →
                 let b0 = combine {d *ₙ d ^ ones w} {e ^ zeros w}
                            (combine {d} {d ^ ones w} k s) r
                 in (pw : wordLeg (suc n) (emb (true ∷ w) b0) ≡ true ∷ w) →
                    subst Dom pw (blockOf (suc n) (emb (true ∷ w) b0)) ≡ b0
    canon-true {n} w ih k s r = body
      where
      m = d ^ ones w
      z = e ^ zeros w
      b0 = combine {d *ₙ m} {z} (combine {d} {m} k s) r
      tailB = combine {m} {z} s r
      t = emb w tailB
      h = k ↑ˡ e
      y = combine {d +ₙ e} {(d +ₙ e) ^ n} h t
      β = blockOf n t
      eqY : emb (true ∷ w) b0 ≡ y
      eqY = emb-true w k s r
      eq1 : wordLeg (suc n) (emb (true ∷ w) b0) ≡ wordLeg (suc n) y
      eq1 = cong (wordLeg (suc n)) eqY
      br1 : subst Dom eq1 (blockOf (suc n) (emb (true ∷ w) b0)) ≡ blockOf (suc n) y
      br1 = block-nat (suc n) eqY
      eqRQ = remQuot-combine {k = (d +ₙ e) ^ n} h t
      eq2 : wordLeg (suc n) y ≡ side (splitAt d h) ∷ wordLeg n t
      eq2 = wordLeg-combine n h t
      br2 : subst Dom eq2 (blockOf (suc n) y) ≡ block-ins n h t β
      br2 = open-quot n y eqRQ
      eq3 : side (splitAt d h) ∷ wordLeg n t ≡ true ∷ wordLeg n t
      eq3 = cong (λ s′ → side s′ ∷ wordLeg n t) (splitAt-↑ˡ d k e)
      br3 : subst Dom eq3 (inserted n t (splitAt d h) β) ≡ inserted n t (inj₁ k) β
      br3 = inserted-cong n t (splitAt-↑ˡ d k e) β
      body : (pw : wordLeg (suc n) (emb (true ∷ w) b0) ≡ true ∷ w) →
             subst Dom pw (blockOf (suc n) (emb (true ∷ w) b0)) ≡ b0
      body pw =
        let pw1 : wordLeg (suc n) y ≡ true ∷ w
            pw1 = trans (sym eq1) pw
            pw2 : side (splitAt d h) ∷ wordLeg n t ≡ true ∷ w
            pw2 = trans (sym eq2) pw1
            pw3 : true ∷ wordLeg n t ≡ true ∷ w
            pw3 = trans (sym eq3) pw2
            step1 = bridge-from eq1 br1 pw
            step2 = bridge-from eq2 br2 pw1
            step3 = bridge-from eq3 br3 pw2
            step4 : subst Dom pw3 (inserted n t (inj₁ k) β) ≡
                    rebuildT w k (subst Dom (vtail pw3) β)
            step4 =
              trans (cong (subst Dom pw3) (inserted-true n t k β))
                    (move-cons-t k pw3)
            step5 : rebuildT w k (subst Dom (vtail pw3) β) ≡ rebuildT w k tailB
            step5 = cong (rebuildT w k) (ih tailB (vtail pw3))
            step6 : rebuildT w k tailB ≡ b0
            step6 = rebuildT-combine w k s r
        in trans step1 (trans step2 (trans step3 (trans step4 (trans step5 step6))))

    canon-false : ∀ {n} (w : Vec Bool n)
                  (ih : ∀ (c : Dom w) (pwT : wordLeg n (emb w c) ≡ w) →
                          subst Dom pwT (blockOf n (emb w c)) ≡ c)
                  (p : Fin (d ^ ones w)) (j : Fin e) (s : Fin (e ^ zeros w)) →
                  let b0 = combine {d ^ ones w} {e *ₙ e ^ zeros w}
                             p (combine {e} {e ^ zeros w} j s)
                  in (pw : wordLeg (suc n) (emb (false ∷ w) b0) ≡ false ∷ w) →
                     subst Dom pw (blockOf (suc n) (emb (false ∷ w) b0)) ≡ b0
    canon-false {n} w ih p j s = body
      where
      m = d ^ ones w
      z = e ^ zeros w
      b0 = combine {m} {e *ₙ z} p (combine {e} {z} j s)
      tailB = combine {m} {z} p s
      t = emb w tailB
      h = d ↑ʳ j
      y = combine {d +ₙ e} {(d +ₙ e) ^ n} h t
      β = blockOf n t
      eqY : emb (false ∷ w) b0 ≡ y
      eqY = emb-false w p j s
      eq1 : wordLeg (suc n) (emb (false ∷ w) b0) ≡ wordLeg (suc n) y
      eq1 = cong (wordLeg (suc n)) eqY
      br1 : subst Dom eq1 (blockOf (suc n) (emb (false ∷ w) b0)) ≡ blockOf (suc n) y
      br1 = block-nat (suc n) eqY
      eqRQ = remQuot-combine {k = (d +ₙ e) ^ n} h t
      eq2 : wordLeg (suc n) y ≡ side (splitAt d h) ∷ wordLeg n t
      eq2 = wordLeg-combine n h t
      br2 : subst Dom eq2 (blockOf (suc n) y) ≡ block-ins n h t β
      br2 = open-quot n y eqRQ
      eq3 : side (splitAt d h) ∷ wordLeg n t ≡ false ∷ wordLeg n t
      eq3 = cong (λ s′ → side s′ ∷ wordLeg n t) (splitAt-↑ʳ d e j)
      br3 : subst Dom eq3 (inserted n t (splitAt d h) β) ≡ inserted n t (inj₂ j) β
      br3 = inserted-cong n t (splitAt-↑ʳ d e j) β
      body : (pw : wordLeg (suc n) (emb (false ∷ w) b0) ≡ false ∷ w) →
             subst Dom pw (blockOf (suc n) (emb (false ∷ w) b0)) ≡ b0
      body pw =
        let pw1 : wordLeg (suc n) y ≡ false ∷ w
            pw1 = trans (sym eq1) pw
            pw2 : side (splitAt d h) ∷ wordLeg n t ≡ false ∷ w
            pw2 = trans (sym eq2) pw1
            pw3 : false ∷ wordLeg n t ≡ false ∷ w
            pw3 = trans (sym eq3) pw2
            step1 = bridge-from eq1 br1 pw
            step2 = bridge-from eq2 br2 pw1
            step3 = bridge-from eq3 br3 pw2
            step4 : subst Dom pw3 (inserted n t (inj₂ j) β) ≡
                    rebuildF w j (subst Dom (vtail pw3) β)
            step4 =
              trans (cong (subst Dom pw3) (inserted-false n t j β))
                    (move-cons-f j pw3)
            step5 : rebuildF w j (subst Dom (vtail pw3) β) ≡ rebuildF w j tailB
            step5 = cong (rebuildF w j) (ih tailB (vtail pw3))
            step6 : rebuildF w j tailB ≡ b0
            step6 = rebuildF-combine w p j s
        in trans step1 (trans step2 (trans step3 (trans step4 (trans step5 step6))))

    -- A true step with empty left alphabet has no block index: the domain is
    -- `Fin (0 ^ suc _ * _) = Fin 0`. The successor branch is the ordinary
    -- `remQuot` decomposition. Split before calling `remQuot`.
    TailIH : ∀ {n} (w : Vec Bool n) → Set
    TailIH {n} w =
      ∀ (c : Dom w) (pwT : wordLeg n (emb w c) ≡ w) →
      subst Dom pwT (blockOf n (emb w c)) ≡ c

    section-true : ∀ {n} (w : Vec Bool n) (b : Dom (true ∷ w))
                   (pw : wordLeg (suc n) (emb (true ∷ w) b) ≡ true ∷ w)
                   d′ (eq : d ≡ d′) (ih : TailIH w) →
                   subst Dom pw (blockOf (suc n) (emb (true ∷ w) b)) ≡ b
    section-true w b pw zero eq ih =
      ⊥-elim (fin-zero (subst Fin (cong (λ d′ → d′ ^ suc (ones w) *ₙ e ^ zeros w) eq) b))
    section-true {n} w b pw (suc _) eq ih =
      transport-goal b0≡b (canon-true w ih k s r) pw
      where
      m = d ^ ones w
      z = e ^ zeros w
      p0 = proj₁ (remQuot {d *ₙ m} z b)
      r  = proj₂ (remQuot {d *ₙ m} z b)
      k  = proj₁ (remQuot {d} m p0)
      s  = proj₂ (remQuot {d} m p0)
      b0 = combine {d *ₙ m} {z} (combine {d} {m} k s) r
      b0≡b : b0 ≡ b
      b0≡b =
        trans (cong (λ p′ → combine {d *ₙ m} {z} p′ r) (combine-remQuot {d} m p0))
              (combine-remQuot {d *ₙ m} z b)

    section-false : ∀ {n} (w : Vec Bool n) (b : Dom (false ∷ w))
                    (pw : wordLeg (suc n) (emb (false ∷ w) b) ≡ false ∷ w)
                    e′ (eq : e ≡ e′) (ih : TailIH w) →
                    subst Dom pw (blockOf (suc n) (emb (false ∷ w) b)) ≡ b
    section-false w b pw zero eq ih =
      ⊥-elim (fin-zero
        (subst Fin (mul-zeroʳ (d ^ ones (false ∷ w)))
          (subst Fin (cong (λ e′ → d ^ ones (false ∷ w) *ₙ e′ ^ zeros (false ∷ w)) eq) b)))
    section-false {n} w b pw (suc _) eq ih =
      transport-goal b0≡b (canon-false w ih p j s) pw
      where
      m = d ^ ones w
      z = e ^ zeros w
      p  = proj₁ (remQuot {m} (e *ₙ z) b)
      rj = proj₂ (remQuot {m} (e *ₙ z) b)
      j  = proj₁ (remQuot {e} z rj)
      s  = proj₂ (remQuot {e} z rj)
      b0 = combine {m} {e *ₙ z} p (combine {e} {z} j s)
      b0≡b : b0 ≡ b
      b0≡b =
        trans (cong (λ r′ → combine {m} {e *ₙ z} p r′) (combine-remQuot {e} z rj))
              (combine-remQuot {m} (e *ₙ z) b)

    -- Every proof that `wordLeg` recovered the word. The public section
    -- instantiates the proof at `emb-word`.
    sectionG : ∀ {n} (w : Vec Bool n) (b : Dom w) (pw : wordLeg n (emb w b) ≡ w) →
               subst Dom pw (blockOf n (emb w b)) ≡ b
    sectionG [] b refl = refl
    sectionG {suc n} (true ∷ w) b pw = section-true w b pw d refl (sectionG w)
    sectionG {suc n} (false ∷ w) b pw = section-false w b pw e refl (sectionG w)

  emb-section : ∀ {n} (w : Vec Bool n) (b : Fin (d ^ ones w *ₙ e ^ zeros w)) →
                subst (λ w′ → Fin (d ^ ones w′ *ₙ e ^ zeros w′))
                      (G.emb-word {d} {e} {n} w b)
                      (blockOf n (G.emb {d} {e} {n} w b))
                ≡ b
  emb-section w b = sectionG w b (emb-word w b)

  emb-injective :
    ∀ {n} {w w′ : Vec Bool n} {b b′} →
    G.emb {d} {e} {n} w b ≡ G.emb {d} {e} {n} w′ b′ →
    Σ (w ≡ w′) (λ p →
      subst (λ w″ → Fin (d ^ ones w″ *ₙ e ^ zeros w″)) p b ≡ b′)
  emb-injective {n} {w} {w′} {b} {b′} eq = p , blocks
    where
    wb = emb-word w b
    wb′ = emb-word w′ b′
    eqW = cong (wordLeg n) eq
    q = trans eqW wb′
    p = trans (sym wb) q
    from-sec : subst Dom (sym wb) b ≡ blockOf n (emb w b)
    from-sec =
      trans (sym (cong (subst Dom (sym wb)) (emb-section w b)))
            (subst-sym-subst wb)
    stepA : subst Dom p b ≡ subst Dom q (blockOf n (emb w b))
    stepA = trans (sym (subst-subst (sym wb))) (cong (subst Dom q) from-sec)
    stepB : subst Dom q (blockOf n (emb w b)) ≡
            subst Dom wb′ (blockOf n (emb w′ b′))
    stepB = trans (sym (subst-subst eqW)) (cong (subst Dom wb′) (block-nat n eq))
    blocks : subst Dom p b ≡ b′
    blocks = trans stepA (trans stepB (emb-section w′ b′))

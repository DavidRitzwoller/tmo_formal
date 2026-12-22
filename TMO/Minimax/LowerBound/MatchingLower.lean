/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.LowerBound.MatchingModel
public import TMO.Minimax.LowerBound.MatchingMinimax
public import TMO.Minimax.LowerBound.MatchingAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The finite lower bound for the full class

Embed the matching experiment in the class of admissible laws.
Choose the first n rows of a matching on the smallest even number
of vertices at least n.
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {s n N d L : ℕ} {θ c : ℝ}

theorem matching_subfamily (f : Fin n ↪ Fin N) (R : Type*) (hN : N ≤ n + 1)
    (hs : 1 ≤ s) (hs' : s < n - 1) {S : Type*} {x : S → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hθ : 0 ≤ θ) (hl : b.c ≤ 1 - s * θ) (hu : 1 + s * θ ≤ b.C) :
    minimaxRMSE
      (fun q : MatchingPoint (Fin s) R S (Fin (d + 1)) N ↦ restrictedMatchingLaw f θ x q)
      (matchingTarget f θ x) ≤ minimaxRisk b n d s := by
  let M : MatchingPoint (Fin s) R S (Fin (d + 1)) N → Model b n d s :=
    matchingModel f hN hs hs' hx hθ hl hu
  exact minimax_subfamily M

/-- The lower bound before substituting the logarithmic order.
The likelihood and covariance conditions follow from the same amplitude. -/
theorem matching_lower (hs : 1 ≤ s) (hs' : s < n - 1) (hd : 0 < d) (hL : 1 ≤ L)
    (hc : 0 < c) (hc' : c ≤ 1 / 32) (hl : b.c ≤ 1 - c) (hu : 1 + c ≤ b.C)
    (ha : ∀ N ≥ n, matchingDistance N (d + 1) s L
      (matchingAmplitude c s d / (1 / 2)) ≤ 1 / 4)
    (he : 16 * (L : ℝ) ^ 4 / s ≤ 1 / 8) :
    ENNReal.ofReal (c * min (s / √d) 1 / (64 * (L : ℝ) ^ 2)) ≤ minimaxRisk b n d s := by
  let r := (n + 1) / 2
  let N := r + r
  have hn : 2 ≤ n := by omega
  have hnN : n ≤ N := by unfold N r; omega
  have hN : N ≤ n + 1 := by unfold N r; omega
  let f : Fin n ↪ Fin N := ⟨Fin.castLE hnN, Fin.castLE_injective _⟩
  have : Nonempty (Pairing (Fin r) (Fin N)) :=
    ⟨Fintype.equivOfCardEq (by simp [N])⟩
  have hθ := matchingAmplitude_pos hc hs hd
  have hw := matchingAmplitude_mass hc.le hs d
  obtain ⟨ht,hd'⟩ := matchingAmplitude_likelihood hc hc' hs hd
  have h := matching_minimax f (Fin r) (Fin (d + 1)) hn hN hs hL hθ
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) ht
    (by rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; exact hd')
    (by rw [Fintype.card_fin]; exact ha N hnN) he
  rw [← matchingAmplitude_eq c hs d]
  exact h.trans (matching_subfamily f (Fin r) hN hs hs'
    (fun i : Fin (L + 1) ↦ lobatto_mem L i) hθ.le (by linarith) (by linarith))

end TMO

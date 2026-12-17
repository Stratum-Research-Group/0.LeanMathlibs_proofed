import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Excellent.Descent.LiftOptimal
import LargeCharacteristic.Excellent.Descent.Denominator
import LargeCharacteristic.Excellent.Descent.LiftParts
import LargeCharacteristic.Excellent.Descent.Completion
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem exists_lift (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    (hdesc : DescentAt g O) :
    ∃ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ),
      IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  classical
  have hD : IsClassDD (Completion O) := isClassDD_completion p hO
  have : CharP O p := charP_of_injective_ringHom (algebraMap k O).injective p
  have : CharP (Completion O) p :=
    charP_of_injective_ringHom ((algebraMap O (Completion O)).comp (algebraMap k O)).injective p
  have : CharP (ResidueField (Completion O)) p :=
    charP_of_injective_ringHom ((residue (Completion O)).comp
      ((algebraMap O (Completion O)).comp (algebraMap k O))).injective p
  have hdimN : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim O p]
    exact lt_of_le_of_lt hO.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))
  obtain ⟨m, e, f, x₀, Y₀, u₀, w, hL₀⟩ := invariantLift_exists_of_isClassDD hD g hg hdimN
  obtain ⟨x, Y, u, hx, hY, hu⟩ := invariantLift_exists_approx g hg hO hdesc x₀ Y₀ u₀ w hL₀
  exact ⟨m, e, f, x, Y, u, w, invariantLift_of_completion g hg hO x Y u w
    (invariantLift_of_sub_mem hD g hg hdimN x₀ _ Y₀ _ u₀ _ w hL₀ hx hY hu)⟩

theorem psi_eq_inv_of_lift (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    (hdesc : DescentAt g O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w) :
    ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = inv g O := by
  classical
  obtain ⟨F, σ, -, hFw, -, hpsi⟩ := exists_optimal_weightedProjection_of_lift g hg hO x Y u w hL
  obtain ⟨hw0, -, -, hdim, -⟩ := hL
  have hef : e + f ≤ d + 1 := by
    have h2 := hO.dim_le
    rw [hdim] at h2
    exact_mod_cast h2
  have hw : F.w = Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ) ∘ σ := funext fun s => by
    rw [hFw s]
    rfl
  rw [← hpsi, hw, Gauge.psi_comp_equiv, Gauge.psi_sum_elim_zero]
  · intro j
    exact_mod_cast (hw0 j).1.le
  · simp only [Fintype.card_fin]
    omega

theorem den_spec (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    (hdesc : DescentAt g O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w) (j : Fin e) :
    ∃ z : ℤ, (den g (inv g O) : ℚ) * w j = z := by
  exact den_spec_of_psi_eq g hO x Y u w hL (psi_eq_inv_of_lift g hg hO hdesc x Y u w hL) j

end Descent

end LargeCharacteristic.Excellent

end

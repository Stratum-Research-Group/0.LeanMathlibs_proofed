import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleAutomorphisms
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P]

lemma norm_psi_C (G : GlobalFrame p j P) (l : P) : ‖G.ψ (algebraMap P G.O l)‖ = ‖l‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O l : G.O) : series j P) = C l := by rw [← SeriesComposition.algebraMap_powerSeries]; rfl
  rw [this, supNorm_C]

lemma isBounded_taylor (G : GlobalFrame p j P) (x : G.E) : IsBounded (G.taylor x) := ⟨‖x‖, fun I => G.taylor_le x I⟩

theorem exists_partner_eq [CharP P p] (G : GlobalFrame p j P) (β : Fin j → G.O)
    {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H)
    (d : ℝ) (hd : d < 1) (hPt : partner G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ e : Fin j → H, e ≠ 0 ∧ (∀ m, ‖e m‖ ≤ d) ∧
      ∀ x, evalAt e (map T₁ (G.taylor (G.ψ (β x)))) = T₁ (G.ψ (β x)) := by
  haveI : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  obtain ⟨⟨hiso, -, hcβ⟩, hdist⟩ := hPt
  have hS : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (hiso x).1
  have hd0 : 0 ≤ d := by
    have h1 := hdist 1
    simpa using h1
  obtain ⟨ha, hT⟩ := DerivationExpansions.eq_expansion G.taylor_le hS G.taylor_coeff G.opb G.taylor_unit T₂ (fun x => (hiso x).2.le)
    hd0 hd hdist
  have hu1 : ∀ m, ‖G.ψ (G.u m)‖ ≤ 1 := (G.opb.2 (fun _ => 0) (fun _ => 0)).2
  refine ⟨fun m => T₂ (G.ψ (G.u m)) - T₁ (G.ψ (G.u m)), fun h0 => ?_, fun m =>
    (hdist _).trans (by simpa using mul_le_mul_of_nonneg_left (hu1 m) hd0), fun x => ?_⟩
  · refine hne (RingHom.ext fun x => ?_)
    rw [DFunLike.congr_fun hT x, DerivationExpansions.expansion_apply, h0, evalAt_zero, constantCoeff_map, G.taylor_coeff]
  · rw [hcβ x, DFunLike.congr_fun hT (G.ψ (β x)), DerivationExpansions.expansion_apply]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension

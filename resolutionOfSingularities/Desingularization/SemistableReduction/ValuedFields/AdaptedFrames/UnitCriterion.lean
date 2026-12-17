import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.JacobianMatrix
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

theorem isUnit_of_residue_ne_zero {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hGlobalFrame : GlobalFrames.ExistsGlobalFrame k p) : transitionMap k p := by
  intro K P _ _ _ _ _ _ v η j U hv
  obtain ⟨Gf⟩ := hGlobalFrame j P U.big
  have hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r := U.big.onto
  have := charP_fieldExtension U
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hu1 : ∀ i, ‖U.u i‖ ≤ 1 := fun i => (U.opb.2 (fun _ => 0) (fun _ => 0)).2 i
  set θ₁ : U.K' →+* Gf.E := (unitChartMap U Gf).comp U.taylorExpansion with hθ₁def
  have hθ₁ : ∀ a, ‖θ₁ a‖ = ‖a‖ := fun a => by
    simp only [θ₁, RingHom.comp_apply]; rw [norm_psi_unit, supNorm_taylor]; rfl
  have hred : ∀ c c' : U.O, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c : series j P) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c' : series j P) →
      restrictScalars (unitChartMap U Gf (c + c')) = restrictScalars (unitChartMap U Gf c) + restrictScalars (unitChartMap U Gf c') ∧
      restrictScalars (unitChartMap U Gf (c * c')) = restrictScalars (unitChartMap U Gf c) * restrictScalars (unitChartMap U Gf c') ∧
      (restrictScalars (unitChartMap U Gf c) = 0 ↔ supNorm (c : series j P) < 1) := fun c c' hc hc' =>
    ⟨by rw [map_add, residue_add (isIntegral_psi_unit U Gf hc) (isIntegral_psi_unit U Gf hc')],
     by rw [map_mul, residue_mul (isIntegral_psi_unit U Gf hc) (isIntegral_psi_unit U Gf hc')],
     by rw [residue_eq_zero_iff (isIntegral_psi_unit U Gf hc), norm_psi_unit]⟩
  refine ⟨residue Gf.E, inferInstance, fun c => restrictScalars (unitChartMap U Gf c), residueMap θ₁ hθ₁, hred,
    fun a => by rw [residueMap_residue]; rfl, ⟨fun i => restrictScalars (U.u i), isBasis_map U.opb, ?_, ?_⟩, ?_⟩
  · have := isBasis_of_generator Gf hbig (fun l => Subalgebra.inclusion (integers_le U Gf) (U.taylorExpansion (U.u l)))
      (fun l => isIntegral_taylor U (hu1 l)) (jacobian_eq_taylor U)
    convert this using 2 with i
    rw [residueMap_comp θ₁ hθ₁ (hu1 i)]; rfl
  · intro h H σ hiso hact
    have hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖ := fun x => hiso.1 x
    set T := translationSquared U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 with hTdef
    set θ₂ : U.K' →+* Gf.E := (unitChartMap U Gf).comp T with hθ₂def
    have hθ₂ : ∀ a, ‖θ₂ a‖ = ‖a‖ := fun a => by
      simp only [θ₂, RingHom.comp_apply]; rw [norm_psi_unit, hTdef, supNorm_taylorTwo hact hh]; rfl
    refine ⟨residueMap θ₂ hθ₂, translationHom hact hh, ?_, ?_, ?_, blockTriangular_theta hact hh, isIntegral_theta hact hh, diag_theta hact hh,
      fun a => hom_X hact hh a⟩
    · have hTint : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (T (U.u l) : series j P) := fun l =>
        isIntegral_of_supNorm ((U.O_eq _).1 (T _).2) (by rw [hTdef, supNorm_taylorTwo hact hh]; exact hu1 l)
      have hJ : ‖constantCoeff (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation.jacobian fun l => (T (U.u l) : series j P)).det‖ = 1 := by
        have e : (fun l => (T (U.u l) : series j P)) = fun l => C ((h : P →+* P) (U.u l)) + σ l :=
          funext fun l => by rw [hTdef]; exact taylorTwo_unit l
        rw [e, jacobianMatrix_shift]; exact hact.2.2.1.2
      have := isBasis_of_generator Gf hbig (fun l => Subalgebra.inclusion (integers_le U Gf) (T (U.u l))) hTint hJ
      convert this using 2 with i
      rw [residueMap_comp θ₂ hθ₂ (hu1 i)]; rfl
    · intro a c hc
      rw [smul_taylor hact hh] at hc
      have hc' := integralEmbedding_injective U hc
      rw [residueMap_residue, hc']
      rfl
    · intro a
      exact ⟨T a, (smul_taylor hact hh a).symm, supNorm_taylorTwo hact hh a⟩
  · intro G hG Gb hGb
    exact lastCoeff_eq U (red := fun c => restrictScalars (unitChartMap U Gf c)) hred (residueMap θ₁ hθ₁) (fun a => by rw [residueMap_residue]; rfl) G hG Gb hGb

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame

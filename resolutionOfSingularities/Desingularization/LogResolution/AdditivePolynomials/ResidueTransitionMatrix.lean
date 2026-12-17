import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.TaylorJacobian
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

theorem existsResidueTransitionMatrix_of_gaussFieldExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hGaussFieldExists : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) : ExistsResidueTransitionMatrix k p := by
  intro K P _ _ _ _ _ _ v η j U hv
  obtain ⟨Gf⟩ := hGaussFieldExists j P U.big
  have hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r := U.big.onto
  have := charP_coeffField U
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hu1 : ∀ i, ‖U.u i‖ ≤ 1 := fun i => (U.opb.2 (fun _ => 0) (fun _ => 0)).2 i
  set θ₁ : U.K' →+* Gf.E := (psiRestrict U Gf).comp U.taylor with hθ₁def
  have hθ₁ : ∀ a, ‖θ₁ a‖ = ‖a‖ := fun a => by
    simp only [θ₁, RingHom.comp_apply]; rw [norm_psiRestrict, supNorm_taylor]; rfl
  have hred : ∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
      residue (psiRestrict U Gf (c + c')) = residue (psiRestrict U Gf c) + residue (psiRestrict U Gf c') ∧
      residue (psiRestrict U Gf (c * c')) = residue (psiRestrict U Gf c) * residue (psiRestrict U Gf c') ∧
      (residue (psiRestrict U Gf c) = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1) := fun c c' hc hc' =>
    ⟨by rw [map_add, residue_add (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc) (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc')],
     by rw [map_mul, residue_mul (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc) (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc')],
     by rw [residue_eq_zero_iff (norm_psiRestrict_le_one_of_hasIntegralCoeffs U Gf hc), norm_psiRestrict]⟩
  refine ⟨Desingularization.NonarchimedeanAnalysis.NormResidueField Gf.E, inferInstance, fun c => residue (psiRestrict U Gf c), residueMap θ₁ hθ₁, hred,
    fun a => by rw [residueMap_residue_valuationSubring]; rfl, ⟨fun i => residue (U.u i), isPBasis_residue U.opb, ?_, ?_⟩, ?_⟩
  · have := isPBasis_residue_of_norm_det_jacobian_eq_one Gf hbig (fun l => Subalgebra.inclusion (boundedSeries_le_boundedSubalgebra U Gf) (U.taylor (U.u l)))
      (fun l => hasIntegralCoeffs_taylor U (hu1 l)) (norm_constantCoeff_det_jacobian_taylor U)
    convert this using 2 with i
    rw [residueMap_residue θ₁ hθ₁ (hu1 i)]; rfl
  · intro h H σ hiso hact
    have hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖ := fun x => hiso.1 x
    set T := twistedTaylor U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 with hTdef
    set θ₂ : U.K' →+* Gf.E := (psiRestrict U Gf).comp T with hθ₂def
    have hθ₂ : ∀ a, ‖θ₂ a‖ = ‖a‖ := fun a => by
      simp only [θ₂, RingHom.comp_apply]; rw [norm_psiRestrict, hTdef, supNorm_twistedTaylor hact hh]; rfl
    refine ⟨residueMap θ₂ hθ₂, transitionMatrix hact hh, ?_, ?_, ?_, isLowerTriangular_transitionMatrix hact hh, hasIntegralCoeffs_transitionMatrix hact hh, transitionMatrix_diag hact hh,
      fun a => apply_ofAdjoinRange_coordAffine hact hh a⟩
    · have hTint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (T (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun l =>
        hasIntegralCoeffs_of_supNorm_le_one ((U.O_eq _).1 (T _).2) (by rw [hTdef, supNorm_twistedTaylor hact hh]; exact hu1 l)
      have hJ : ‖constantCoeff (Desingularization.LogResolution.AnalyticFrames.TwistedTaylor.jacobian fun l => (T (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det‖ = 1 := by
        have e : (fun l => (T (U.u l) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun l => C ((h : P →+* P) (U.u l)) + σ l :=
          funext fun l => by rw [hTdef]; exact twistedTaylor_baseCoords l
        rw [e, jacobian_C_add]; exact hact.2.2.1.2
      have := isPBasis_residue_of_norm_det_jacobian_eq_one Gf hbig (fun l => Subalgebra.inclusion (boundedSeries_le_boundedSubalgebra U Gf) (T (U.u l))) hTint hJ
      convert this using 2 with i
      rw [residueMap_residue θ₂ hθ₂ (hu1 i)]; rfl
    · intro a c hc
      rw [apply_ofBoundedSeries_taylor hact hh] at hc
      have hc' := ofBoundedSeries_injective U hc
      rw [residueMap_residue_valuationSubring, hc']
      rfl
    · intro a
      exact ⟨T a, (apply_ofBoundedSeries_taylor hact hh a).symm, supNorm_twistedTaylor hact hh a⟩
  · intro G hG Gb hGb
    exact norm_eval₂_frame_lt_one_iff_mem_map U (red := fun c => residue (psiRestrict U Gf c)) hred (residueMap θ₁ hθ₁)
      (fun a => by rw [residueMap_residue_valuationSubring]; rfl) G hG Gb hGb

end Desingularization.LogResolution.AnalyticFrames

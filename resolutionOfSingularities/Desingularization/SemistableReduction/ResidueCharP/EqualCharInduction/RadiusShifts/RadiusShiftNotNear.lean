import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ShiftRadiusOverHahnField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
noncomputable section

open Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem existsRadiusShiftNotNear_of_largeCompleteAmbientField (hLargeCompleteAmbientField : LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) : ExistsRadiusShiftNotNear.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K hValFieldFinite hMonomialLocalUniformization hFull C j
  obtain ⟨hB, -⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  have hDiv := hDv kk gr κ p hrk hH
  haveI : IsAlgClosed (RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  haveI : IsAlgClosed gr.Eb := hB.ground.1
  have hg : ValuationCharts.GroundFields.IsGround gr.Eb (RealHahnSeriesField κ) (normValuation (RealHahnSeriesField κ)) := hB.ground
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (RealHahnSeriesField κ) (normValuation (RealHahnSeriesField κ)) := Or.inr hB.ground
  have hS := ValuationCharts.GroundFields.existsUniquePointWithCoordinates_of_isGround hg
  have hEF := ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hg hDiv
  have hCor := ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hg hDiv
  have hSTD := ValuationCharts.GroundFields.chartHasStandardPresentation hg
  obtain ⟨hind, θ, G, hstd⟩ := hSTD K C
  have hy0 : C.y j ≠ 0 := hind.ne_zero (Sum.inr (Sum.inl j))
  have htr : Algebra.trdeg gr.Eb K < Cardinal.aleph0 := by
    rw [← C.dim_eq]; exact Cardinal.natCast_lt_aleph0
  have hgauss : ∀ s : ℝ, 0 < s → s < 1 → ∃ u, IsGaussPointOneVar K u s := fun s hs _ => by
    obtain ⟨b, hb⟩ := hB.gauss K htr 1 (fun _ => ⟨s, hs.le⟩) (fun _ => hs)
    have e : ![b 0] = b := by funext i; fin_cases i; rfl
    rw [← e] at hb
    exact ⟨b 0, isGaussPointOneVar_of_isGaussTuple hb⟩
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw K hValFieldFinite.1 hw
  have hV := powerNormOneUpToMonomial_of_bddAbove hA.1 C
  have hRs := residueAlgebraicOverResidueCoords_of_bddAbove hA.2.1 C
  obtain ⟨r, hr0, hr1, hgood, hnn⟩ :=
    exists_isGoodShiftDisc_not_forall_norm_shiftedPoint_sub_le (j := j) hS hstd hy0 hEF hCor hSTD hMonomialLocalUniformization hFull hgauss hV hRs
  refine ⟨⟨r, hr0.le⟩, hr0, hr1, ?_, ?_⟩
  · intro P b hP hb
    have hPn : ∀ z : K, ‖P z‖ = ‖(z : RealHahnSeriesField κ)‖ := fun z => congrArg (fun x : ℝ≥0 => (x : ℝ)) (hP z)
    obtain ⟨j', hj', hjP⟩ := hB.ext K htr P hPn
    set b' := j'.symm b with hb'def
    have hb' : ‖b'‖ ≤ r := by
      rw [norm_symm_of_isometry hj']; exact_mod_cast hb
    have hb1 : ‖b'‖ < 1 := hb'.trans_lt hr1
    set Q₀ := shiftedPoint C hS j b'
    have hgood' : ∀ g : C.R, (g : RealHahnSeriesField κ) ≠ 0 → ‖Q₀ g - g‖ < ‖(g : RealHahnSeriesField κ)‖ := fun g hg => hgood b' hb' g hg
    have hinj : Function.Injective Q₀ := (injective_iff_map_eq_zero Q₀).2 fun g hg0 => by
      by_contra hne
      have h1 := hgood' g fun h => hne (Subtype.ext h)
      rw [hg0, zero_sub, norm_neg] at h1
      exact lt_irrefl _ h1
    obtain ⟨Q₀', hQ₀'⟩ := exists_algHom_extend_of_injective C Q₀ hinj
    refine ⟨(j' : RealHahnSeriesField κ →ₐ[gr.Eb] RealHahnSeriesField κ).comp Q₀', ⟨fun f hf => ?_, fun i f hf => ?_⟩, fun f hf => ?_⟩
    · change ‖j' (Q₀' f) - P f‖ < 1
      rw [← hjP f, ← map_sub, hj']
      have := hQ₀' ⟨f, hf⟩
      rw [this]
      exact norm_shiftedPoint_sub_lt_one hb1 _
    · change j' (Q₀' f) = P f + _
      have hfR : (f : RealHahnSeriesField κ) ∈ C.R := by rw [hf]; exact coord_mem_ring C i
      have := hQ₀' ⟨f, hfR⟩
      rw [this, (isShiftedPoint_shiftedPoint hb1).1 i ⟨f, hfR⟩ hf, shiftedCoord, map_add, ← hjP f, hf]
      split_ifs <;> (try simp [b'])
    · change ‖j' (Q₀' f) - P f‖ < ‖P f‖
      rw [← hjP f, ← map_sub, hj', hj']
      exact norm_sub_self_lt_norm_of_restrict_ring hgood' hQ₀' f (fun h => hf (Subtype.ext h))
  · intro P b Q hP hG hShift hNear
    have hPn : ∀ z : K, ‖P z‖ = ‖(z : RealHahnSeriesField κ)‖ := fun z => congrArg (fun x : ℝ≥0 => (x : ℝ)) (hP z)
    obtain ⟨j', hj', hjP⟩ := hB.ext K htr P hPn
    set b' := j'.symm b with hb'def
    have hu : IsGaussPointOneVar K b' r := isGaussPointOneVar_of_isGaussTuple (isGaussTuple_symm_of_isometry hj' hjP hG)
    have hb1 : ‖b'‖ < 1 := by rw [hu.1]; exact hr1
    let ι : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (RealHahnSeriesField κ))] K :=
      { toFun := (fun f => ⟨f, mem_field_of_mem_ring C f.2⟩), map_one' := rfl, map_mul' := (fun _ _ => rfl),
        map_zero' := rfl, map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) }
    let Q₁ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (RealHahnSeriesField κ))] RealHahnSeriesField κ :=
      ((((j'.symm : RealHahnSeriesField κ ≃ₐ[gr.Eb] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[gr.Eb] RealHahnSeriesField κ).comp Q).restrictScalars
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (RealHahnSeriesField κ)))).comp ι
    have hsymm : ∀ f : C.R, j'.symm (P ⟨f, mem_field_of_mem_ring C f.2⟩) = f := fun f => by
      rw [← hjP, AlgEquiv.symm_apply_apply]
    have hQ₁ : IsShiftedPoint C j b' Q₁ := by
      refine ⟨fun i f hf => ?_, fun f => ?_⟩
      · change j'.symm (Q ⟨f, mem_field_of_mem_ring C f.2⟩) = shiftedCoord C j b' i
        rw [hShift.2 i ⟨f, mem_field_of_mem_ring C f.2⟩ hf, map_add, hsymm, shiftedCoord, hf]
        split_ifs <;> (try simp [b'])
      · change ‖j'.symm (Q ⟨f, mem_field_of_mem_ring C f.2⟩) - f‖ < 1
        have e : ‖j'.symm (Q ⟨f, mem_field_of_mem_ring C f.2⟩) - f‖ = ‖Q ⟨f, mem_field_of_mem_ring C f.2⟩ - P ⟨f, mem_field_of_mem_ring C f.2⟩‖ := by
          rw [← norm_symm_of_isometry hj' (Q ⟨f, mem_field_of_mem_ring C f.2⟩ - P ⟨f, mem_field_of_mem_ring C f.2⟩), map_sub, hsymm f]
        rw [e]
        exact hShift.1 ⟨f, mem_field_of_mem_ring C f.2⟩ f.2
    have hQ₁eq := eq_shiftedPoint_of_isShiftedPoint (hS := hS) hb1 hQ₁
    obtain ⟨θ₀, hθ₀, hθb⟩ := hNear
    refine hnn b' hu θ₀ hθ₀ fun n => ?_
    rw [← hQ₁eq]
    change ‖j'.symm (Q ⟨n, mem_field_of_mem_ring C n.2⟩) - n‖ ≤ θ₀ * ‖(n : RealHahnSeriesField κ)‖
    have e : ‖j'.symm (Q ⟨n, mem_field_of_mem_ring C n.2⟩) - n‖ = ‖Q ⟨n, mem_field_of_mem_ring C n.2⟩ - P ⟨n, mem_field_of_mem_ring C n.2⟩‖ := by
      rw [← norm_symm_of_isometry hj' (Q ⟨n, mem_field_of_mem_ring C n.2⟩ - P ⟨n, mem_field_of_mem_ring C n.2⟩), map_sub, hsymm n]
    rw [e, ← hPn ⟨n, mem_field_of_mem_ring C n.2⟩]
    exact hθb _

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation

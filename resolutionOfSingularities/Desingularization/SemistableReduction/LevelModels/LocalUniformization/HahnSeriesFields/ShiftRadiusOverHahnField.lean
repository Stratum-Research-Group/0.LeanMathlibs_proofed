import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GoodShiftDisc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamiliesOverValuedGround
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
noncomputable section

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K}

theorem norm_sub_self_lt_norm_of_restrict_ring {Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)] Ω} (hgood : ∀ g : C.R, (g : Ω) ≠ 0 → ‖Q g - g‖ < ‖(g : Ω)‖)
    {Q' : K →ₐ[k] Ω} (hQ' : ∀ f : C.R, Q' ⟨f, mem_field_of_mem_ring C f.2⟩ = Q f) (z : K) (hz : (z : Ω) ≠ 0) :
    ‖Q' z - z‖ < ‖(z : Ω)‖ := by
  obtain ⟨g, h, e⟩ := exists_eq_div C z
  have h0 : (h : Ω) ≠ 0 := fun h0 => hz (by rw [e, h0, div_zero])
  have g0 : (g : Ω) ≠ 0 := fun g0 => hz (by rw [e, g0, zero_div])
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.2 g0
  have hhp : 0 < ‖(h : Ω)‖ := norm_pos_iff.2 h0
  have hzK : z * ⟨h, mem_field_of_mem_ring C h.2⟩ = ⟨g, mem_field_of_mem_ring C g.2⟩ :=
    Subtype.ext (by change (z : Ω) * h = g; rw [e, div_mul_cancel₀ _ h0])
  have h1 := congrArg Q' hzK
  rw [map_mul, hQ', hQ'] at h1
  have hQh : Q h ≠ 0 := fun e' => by
    have := hgood h h0; rw [e', zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hQz : Q' z = Q g / Q h := by rw [← h1, mul_div_cancel_right₀ _ hQh]
  set θ := max (‖Q g - g‖ / ‖(g : Ω)‖) (‖Q h - h‖ / ‖(h : Ω)‖)
  have hθ1 : θ < 1 := max_lt ((div_lt_one hgp).2 (hgood g g0)) ((div_lt_one hhp).2 (hgood h h0))
  have hθ0 : 0 ≤ θ := le_max_of_le_left (by positivity)
  have hg' : ‖Q g - g‖ ≤ θ * ‖(g : Ω)‖ := by
    rw [← div_le_iff₀ hgp]; exact le_max_left _ _
  have hh' : ‖Q h - h‖ ≤ θ * ‖(h : Ω)‖ := by
    rw [← div_le_iff₀ hhp]; exact le_max_right _ _
  rw [hQz, e]
  refine (norm_div_sub_div_le_mul hθ0 hθ1 h0 hg' hh').trans_lt ?_
  have : 0 < ‖(g : Ω) / h‖ := by rw [norm_div]; positivity
  nlinarith

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem norm_symm_of_isometry {j' : Ω ≃ₐ[k] Ω} (hj : ∀ z, ‖j' z‖ = ‖z‖) (x : Ω) : ‖j'.symm x‖ = ‖x‖ := by
  rw [← hj (j'.symm x), AlgEquiv.apply_symm_apply]

theorem isGaussTuple_symm_of_isometry {j' : Ω ≃ₐ[k] Ω} (hj : ∀ z, ‖j' z‖ = ‖z‖) {P : K →ₐ[k] Ω}
    (hP : ∀ z : K, j' z = P z) {b : Ω} {r : ℝ≥0}
    (hG : ValuationAtlases.IsGaussTuple (ValuationAtlases.normValuation Ω) P ![b] (fun _ => r)) :
    ValuationAtlases.IsGaussTuple (ValuationAtlases.normValuation Ω) K.val ![j'.symm b] (fun _ => r) := by
  have hcomp : ((j' : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (K.val : K →+* Ω) = (P : K →+* Ω) :=
    RingHom.ext fun z => hP z
  have hg : (fun i => j' (![j'.symm b] i)) = ![b] := by
    funext i; fin_cases i; simp
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · fin_cases i
    have := hG.1 0
    simp only [Matrix.cons_val_fin_one] at this ⊢
    rw [← this]
    apply NNReal.coe_injective
    rw [coe_normValuation, coe_normValuation, norm_symm_of_isometry hj]
  · have h1 := hG.2 p d
    have e1 := MvPolynomial.eval₂_comp_left ((j' : Ω →ₐ[k] Ω) : Ω →+* Ω) (K.val : K →+* Ω)
      ![j'.symm b] p
    have hg' : (((j' : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ ![j'.symm b]) = ![b] := hg
    rw [hcomp, hg'] at e1
    have e2 : ValuationAtlases.normValuation Ω (P (p.coeff d)) = ValuationAtlases.normValuation Ω (K.val (p.coeff d)) := by
      apply NNReal.coe_injective; rw [coe_normValuation, coe_normValuation, ← hP, hj]; rfl
    have e3 : ValuationAtlases.normValuation Ω (MvPolynomial.eval₂ (P : K →+* Ω) ![b] p) =
        ValuationAtlases.normValuation Ω (MvPolynomial.eval₂ (K.val : K →+* Ω) ![j'.symm b] p) := by
      apply NNReal.coe_injective; rw [coe_normValuation, coe_normValuation, ← e1]; exact hj _
    rwa [e2, e3] at h1

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem existsShiftRadiusOverValuedGround_of_hahnField (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) : ExistsShiftRadiusOverValuedGround.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K hValuedFunctionField hMonomialLocalUniformization hFull C j
  obtain ⟨hB, -⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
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
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw K hValuedFunctionField.1 hw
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

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

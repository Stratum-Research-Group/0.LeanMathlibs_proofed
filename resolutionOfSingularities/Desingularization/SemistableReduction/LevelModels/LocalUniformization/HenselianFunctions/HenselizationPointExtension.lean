import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationHenselianFunction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionIdentity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace LocalHenselianPoints
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω}

theorem eq_of_isHenselianFunction_of_eq_algebraMap [CompleteSpace Ω] [IsAlgClosed Ω] (C : ValuationChart (normValuation Ω) K) [IsIntegrallyClosed C.R]
    {f g : (C.R →+* Ω) → Ω} (hf : IsHenselianFunction (normLtOneIdeal C.R) f) (hg : IsHenselianFunction (normLtOneIdeal C.R) g)
    (h : f (algebraMap C.R Ω) = g (algebraMap C.R Ω)) (π : C.R →+* Ω) (hπ : IsAdmissiblePoint (normLtOneIdeal C.R) π) : f π = g π := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hR := norm_le_one_of_mem_chart_ring C
  have hd : IsHenselianFunction (normLtOneIdeal C.R) (fun π => f π + - g π) := ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_add ha (IsHenselianFunction.isHenselianFunctionWithResidue_neg hb)⟩
  have := henselianFunctionIdentity_forall_completeAlgClosed henselianFunction_properties C.R Ω (normLtOneIdeal C.R) inferInstance inferInstance (normLtOneIdeal_isPrime hR) _ hd
    (algebraMap C.R Ω) (isAdmissiblePoint_of_norm_le_one _ (fun f => hR _ f.2) (fun _ h => h)) Subtype.val_injective
    (by rw [h, add_neg_cancel]) π hπ
  rwa [← sub_eq_add_neg, sub_eq_zero] at this

end LocalHenselianPoints

theorem chartPointsExtendToHenselization_of_isGround {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) :
    ChartPointsExtendToHenselization k Ω := by
  classical
  intro K C S hle hS
  have hN : ChartRingsNormal k Ω (normValuation Ω) := ValuationCharts.GroundFields.chartRingsNormal hw
  have hR := LocalHenselianPoints.norm_le_one_of_mem_chart_ring C
  have : IsIntegrallyClosed C.R := AdjoinedChartRings.isIntegrallyClosed_ring_of_isIntegral_mem C (hN K C)
  have hz : ∀ z : S, (z : Ω) ∈ localHenselization (normValuation Ω) C.R := fun z => by rw [← hS]; exact z.2
  have hlS : localHenselization (normValuation Ω) C.R ⊆ S := fun x hx => by rw [← hS] at hx; exact hx
  choose F z₀ hF hFι hFpt using fun z : S => LocalHenselianPoints.exists_isHenselianFunctionWithResidue_of_mem_localHenselization C (hz z)
  set ι : C.R →+* Ω := algebraMap C.R Ω with hι
  have hadm : IsAdmissiblePoint (LocalHenselianPoints.normLtOneIdeal C.R) ι := LocalHenselianPoints.isAdmissiblePoint_of_norm_le_one ι (fun f => hR _ f.2) (fun _ h => h)
  have hval : ∀ π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S ![] π' → ∀ z : S,
      F z ((π'.comp (Subalgebra.inclusion hle) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C.R →+* Ω) = π' z :=
    fun π' hπ' z => hFpt z S hle hlS z.2 π' hπ'
  have hnear : ∀ z : S, ‖(z : Ω) - z₀ z‖ < 1 := fun z => by
    have := (IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF z) ι hadm).1
    rwa [hFι z] at this
  have hsame : ∀ (z : S) (g : (C.R →+* Ω) → Ω), IsHenselianFunction (LocalHenselianPoints.normLtOneIdeal C.R) g → g ι = z →
      ∀ π, IsAdmissiblePoint (LocalHenselianPoints.normLtOneIdeal C.R) π → F z π = g π := fun z g hg hgz π hπ =>
    LocalHenselianPoints.eq_of_isHenselianFunction_of_eq_algebraMap C ⟨_, hF z⟩ hg (by rw [hFι z, hgz]) π hπ
  refine ⟨fun π hπ => ?_, fun π' hπ' ρ' hρ' hcl f => ?_, fun z =>
    ⟨F z, z₀ z, hnear z, hF z, fun π' hπ' => hval π' hπ' z⟩⟩
  · have hπa : IsAdmissiblePoint (LocalHenselianPoints.normLtOneIdeal C.R) (π : C.R →+* Ω) :=
      LocalHenselianPoints.isAdmissiblePoint_of_norm_le_one _ (fun f => (hπ.1 f).1) (fun f hf => (hπ.1 f).2 hf)
    let π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
      { toFun := fun z => F z π
        map_one' := hsame 1 (fun π => π 1) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply 1⟩ (by simp) _ hπa |>.trans (map_one _)
        map_mul' := fun a b => hsame (a * b) (fun π => F a π * F b π) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_mul (hF a) (hF b)⟩
          (by simp only [hFι]; rfl) _ hπa
        map_zero' := hsame 0 (fun π => π 0) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply 0⟩ (by simp) _ hπa |>.trans (map_zero _)
        map_add' := fun a b => hsame (a + b) (fun π => F a π + F b π) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_add (hF a) (hF b)⟩
          (by simp only [hFι]; rfl) _ hπa
        commutes' := fun c => (hsame _ (fun π' => π' (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R c)) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ rfl _ hπa).trans
          (π.commutes c) }
    have hext : π'.comp (Subalgebra.inclusion hle) = π := by
      ext f
      exact hsame _ (fun π' => π' f) ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply f⟩ rfl _ hπa
    have hpt : IsCentredPoint S ![] π' := by
      refine ⟨fun f => ⟨(IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) _ hπa).2, fun hf => ?_⟩, fun i => Fin.elim0 i⟩
      have h1 := (IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) _ hπa).1
      have h2 : ‖(π : C.R →+* Ω) (z₀ f)‖ < 1 := by
        refine (hπ.1 _).2 ?_
        have := hnear f
        rw [norm_sub_rev] at this
        exact LocalHenselianPoints.norm_lt_one_of_norm_sub_lt_one hf this
      exact LocalHenselianPoints.norm_lt_one_of_norm_sub_lt_one h2 h1
    refine ⟨π', ⟨hpt, hext⟩, fun ρ' ⟨hρ, hρe⟩ => ?_⟩
    ext z
    rw [← hval ρ' hρ z, hρe]
    rfl
  · set π := ((π'.comp (Subalgebra.inclusion hle) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C.R →+* Ω)
    set ρ := ((ρ'.comp (Subalgebra.inclusion hle) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C.R →+* Ω)
    have h1 := (IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) ρ (LocalHenselianPoints.isAdmissiblePoint_comp_inclusion hle ρ' hρ')).1
    have h2 := (IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) π (LocalHenselianPoints.isAdmissiblePoint_comp_inclusion hle π' hπ')).1
    have h3 : ‖ρ (z₀ f) - π (z₀ f)‖ < 1 := hcl (z₀ f)
    rw [hval ρ' hρ' f] at h1
    rw [hval π' hπ' f] at h2
    have e : ρ' f - π' f = (ρ' f - ρ (z₀ f)) + ((ρ (z₀ f) - π (z₀ f)) + -(π' f - π (z₀ f))) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 ?_)
    rwa [norm_neg]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

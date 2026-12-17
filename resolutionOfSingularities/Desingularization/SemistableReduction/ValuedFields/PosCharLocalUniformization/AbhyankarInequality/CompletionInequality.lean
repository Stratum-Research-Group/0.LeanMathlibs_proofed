import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality

theorem comap_restrict {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (K : IntermediateField k Ω) : (Desingularization.SemistableReduction.RegularModels.restrict w K).comap (algebraMap k K) = w.comap (algebraMap k Ω) :=
  Valuation.ext fun _ => rfl

theorem inv_mem_of_not_mem_completion (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    SemistableChartLocalUniformization.InvariantPreservedByChart k Ω w := by
  intro K hK
  have hv : ∀ a : k, Desingularization.SemistableReduction.RegularModels.restrict w K (algebraMap k K a) = w.comap (algebraMap k Ω) a :=
    fun a => rfl
  have := hK.1
  obtain ⟨r, s, c, h1, h2, h3, hr, hs⟩ := abhyankar_inequality hv
  refine ⟨r, s, c, h1, h2, h3, fun S => ?_⟩
  have er : S.r = r := by
    rw [S.r_eq, hr]
    simp only [Desingularization.SemistableReduction.RegularModels.rationalRank, Desingularization.SemistableReduction.RegularModels.IsValueIndependent, comap_restrict]
  have es : S.s = s := by
    rw [S.s_eq, hs]
    simp only [Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree, Desingularization.SemistableReduction.RegularModels.IsResidueAlgIndependent, comap_restrict]
  have hd := S.dim_eq
  rw [trdeg_eq h3] at hd
  have hd' : S.r + S.c + S.s = r + s + c := by exact_mod_cast hd
  exact ⟨er, by omega, es⟩

theorem affine_mem_completion (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    SemistableChartLocalUniformization.IsAffineInChart k Ω w := by
  intro K A hfg hle hfr
  let φ : K →ₐ[Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w] Ω := IsScalarTower.toAlgHom (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) K Ω
  have hφ : ∀ f : K, φ f = (f : Ω) := fun _ => rfl
  refine ⟨A.map φ, ⟨hfg.map φ, ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩, fun g => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hle f hf
  · obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := A) (⟨f, hf⟩ : K)
    refine ⟨φ a, ⟨a, a.2, rfl⟩, φ b, ⟨b, b.2, rfl⟩, ?_⟩
    have e' := congrArg (fun z : K => (z : Ω)) e
    simp only [IntermediateField.coe_div] at e'
    rw [← e']
    rfl
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact div_mem a.2 b.2
  · exact Subalgebra.mem_map

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality

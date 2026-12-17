import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.LocalHenselizationValues
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace LocalHenselianPoint
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω}

theorem eq_of_isHenselianFunction_of_eq_algebraMap [CompleteSpace Ω] [IsAlgClosed Ω] (C : MonomialChart (normValuation Ω) K) [IsIntegrallyClosed C.R]
    {f g : (C.R →+* Ω) → Ω} (hf : Desingularization.HenselianFunctions.IsHenselianFunction (normLtOneIdeal C.R) f) (hg : Desingularization.HenselianFunctions.IsHenselianFunction (normLtOneIdeal C.R) g)
    (h : f (algebraMap C.R Ω) = g (algebraMap C.R Ω)) (π : C.R →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal C.R) π) : f π = g π := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hR := norm_le_one_of_mem_localRing C
  have hd : Desingularization.HenselianFunctions.IsHenselianFunction (normLtOneIdeal C.R) (fun π => f π + - g π) := ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add ha (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg hb)⟩
  have := henselianFunctionIdentityPrinciple_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms C.R Ω (normLtOneIdeal C.R) inferInstance inferInstance (normLtOneIdeal_isPrime hR) _ hd
    (algebraMap C.R Ω) (isAdmissible_of_norm_le_one _ (fun f => hR _ f.2) (fun _ h => h)) Subtype.val_injective
    (by rw [h, add_neg_cancel]) π hπ
  rwa [← sub_eq_add_neg, sub_eq_zero] at this

end LocalHenselianPoint

theorem pointsExtendToHenselization {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) :
    PointsExtendToHenselization k Ω := by
  classical
  intro K C S hle hS
  have hN : ChartsIntegrallyClosed k Ω (normValuation Ω) := Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw
  have hR := LocalHenselianPoint.norm_le_one_of_mem_localRing C
  have : IsIntegrallyClosed C.R := AdjoinChartSubalgebras.isIntegrallyClosed_localRing_of_isIntegral_mem C (hN K C)
  have hz : ∀ z : S, (z : Ω) ∈ localHenselization (normValuation Ω) C.R := fun z => by rw [← hS]; exact z.2
  have hlS : localHenselization (normValuation Ω) C.R ⊆ S := fun x hx => by rw [← hS] at hx; exact hx
  choose F z₀ hF hFι hFpt using fun z : S => LocalHenselianPoint.exists_isHenselianFunctionWithResidue_of_mem_localHenselization C (hz z)
  set ι : C.R →+* Ω := algebraMap C.R Ω with hι
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (LocalHenselianPoint.normLtOneIdeal C.R) ι := LocalHenselianPoint.isAdmissible_of_norm_le_one ι (fun f => hR _ f.2) (fun _ h => h)
  have hval : ∀ π' : S →ₐ[k] Ω, IsCentredPoint S ![] π' → ∀ z : S,
      F z ((π'.comp (Subalgebra.inclusion hle) : C.R →ₐ[k] Ω) : C.R →+* Ω) = π' z :=
    fun π' hπ' z => hFpt z S hle hlS z.2 π' hπ'
  have hnear : ∀ z : S, ‖(z : Ω) - z₀ z‖ < 1 := fun z => by
    have := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF z) ι hadm).1
    rwa [hFι z] at this
  have hsame : ∀ (z : S) (g : (C.R →+* Ω) → Ω), Desingularization.HenselianFunctions.IsHenselianFunction (LocalHenselianPoint.normLtOneIdeal C.R) g → g ι = z →
      ∀ π, Desingularization.HenselianFunctions.IsAdmissible (LocalHenselianPoint.normLtOneIdeal C.R) π → F z π = g π := fun z g hg hgz π hπ =>
    LocalHenselianPoint.eq_of_isHenselianFunction_of_eq_algebraMap C ⟨_, hF z⟩ hg (by rw [hFι z, hgz]) π hπ
  refine ⟨fun π hπ => ?_, fun π' hπ' ρ' hρ' hcl f => ?_, fun z =>
    ⟨F z, z₀ z, hnear z, hF z, fun π' hπ' => hval π' hπ' z⟩⟩
  · have hπa : Desingularization.HenselianFunctions.IsAdmissible (LocalHenselianPoint.normLtOneIdeal C.R) (π : C.R →+* Ω) :=
      LocalHenselianPoint.isAdmissible_of_norm_le_one _ (fun f => (hπ.1 f).1) (fun f hf => (hπ.1 f).2 hf)
    let π' : S →ₐ[k] Ω :=
      { toFun := fun z => F z π
        map_one' := hsame 1 (fun π => π 1) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 1⟩ (by simp) _ hπa |>.trans (map_one _)
        map_mul' := fun a b => hsame (a * b) (fun π => F a π * F b π) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (hF a) (hF b)⟩
          (by simp only [hFι]; rfl) _ hπa
        map_zero' := hsame 0 (fun π => π 0) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 0⟩ (by simp) _ hπa |>.trans (map_zero _)
        map_add' := fun a b => hsame (a + b) (fun π => F a π + F b π) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add (hF a) (hF b)⟩
          (by simp only [hFι]; rfl) _ hπa
        commutes' := fun c => (hsame _ (fun π' => π' (algebraMap k C.R c)) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ rfl _ hπa).trans
          (π.commutes c) }
    have hext : π'.comp (Subalgebra.inclusion hle) = π := by
      ext f
      exact hsame _ (fun π' => π' f) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply f⟩ rfl _ hπa
    have hpt : IsCentredPoint S ![] π' := by
      refine ⟨fun f => ⟨(Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) _ hπa).2, fun hf => ?_⟩, fun i => Fin.elim0 i⟩
      have h1 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) _ hπa).1
      have h2 : ‖(π : C.R →+* Ω) (z₀ f)‖ < 1 := by
        refine (hπ.1 _).2 ?_
        have := hnear f
        rw [norm_sub_rev] at this
        exact LocalHenselianPoint.norm_lt_one_of_norm_sub_lt_one hf this
      exact LocalHenselianPoint.norm_lt_one_of_norm_sub_lt_one h2 h1
    refine ⟨π', ⟨hpt, hext⟩, fun ρ' ⟨hρ, hρe⟩ => ?_⟩
    ext z
    rw [← hval ρ' hρ z, hρe]
    rfl
  · set π := ((π'.comp (Subalgebra.inclusion hle) : C.R →ₐ[k] Ω) : C.R →+* Ω)
    set ρ := ((ρ'.comp (Subalgebra.inclusion hle) : C.R →ₐ[k] Ω) : C.R →+* Ω)
    have h1 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) ρ (LocalHenselianPoint.isAdmissible_restrict_of_isCentredPoint hle ρ' hρ')).1
    have h2 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hF f) π (LocalHenselianPoint.isAdmissible_restrict_of_isCentredPoint hle π' hπ')).1
    have h3 : ‖ρ (z₀ f) - π (z₀ f)‖ < 1 := hcl (z₀ f)
    rw [hval ρ' hρ' f] at h1
    rw [hval π' hπ' f] at h2
    have e : ρ' f - π' f = (ρ' f - ρ (z₀ f)) + ((ρ (z₀ f) - π (z₀ f)) + -(π' f - π (z₀ f))) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h3 ?_)
    rwa [norm_neg]

end Desingularization.SemistableReduction.FormalFlows

import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorOfIdealsInNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorBlowupIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
universe u

theorem radiusTorsorOpenInBlowupOfTorsorIdeal_of_valuativeCriterion (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hVT : ValuativeCriterion k)
    (hIc : IntegralClosureProperties k) (hP : ValuativePointProperties k) (hI : IdealSheafProperties k) (hG : GradingProperties k) (hnf : NormalizationFinite k) : RadiusTorsorOpenInBlowupOfTorsorIdeal k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ l X' Nn Dd r T G'' a d b M I₀ hr hprin hN hD hNi hDi hND hmon hd hn
    htr hadj hdeg hT1 hIi hIinv hImono hIopen hMi hMm hMe
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  have : FaithfulSMul k K'' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K')
  have hindw := FrameOverBase.algebraicIndependent_snoc X'.v T X'.indep htr
  have hgenw := FrameOverBase.adjoin_range_snoc_eq_top X'.v T X'.gen hadj
  have hT0 : T ≠ 0 := RadiusTorsor.ne_zero_of_transcendental htr
  have hv0 : ∀ i, algebraMap K' K'' (X'.v i) ≠ 0 := fun i => (map_ne_zero _).2 (X'.indep.ne_zero i)
  have h0'' : ∀ f : K, algebraMap K K'' f ∈ G''.pc 0 := by
    intro f
    have h := hdeg 0 _ (X'.deg0 f)
    rwa [FrameOverBase.snoc_zero_zero, ← IsScalarTower.algebraMap_apply] at h
  have hvh : ∀ i, IsHomogeneous G'' (algebraMap K' K'' (X'.v i)) := fun i => ⟨_, hdeg _ _ (X'.degv i)⟩
  have hTh : IsHomogeneous G'' T := ⟨_, hT1⟩
  have hwh : ∀ i, IsHomogeneous G'' ((Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K'') i) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hTh
    · simpa using hvh i
  have hmemC : ∀ (P : Subalgebra k K) {S₀ : Set K'} {SM : Set K}, S₀ ⊆ polynomialChart P X'.v → SM ⊆ P →
      {f | ∃ a ∈ algebraMap K' K'' '' S₀, ∃ c ∈ ({T ^ (r * d) * ∏ i, algebraMap K' K'' (X'.v i) ^ (-b i).toNat} ∪
        (fun f => f * ∏ i, algebraMap K' K'' (X'.v i) ^ (b i).toNat) '' (algebraMap K K'' '' SM)), f = a * c} ⊆
        polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K'') := by
    intro P S₀ SM hS₀ hMEqSpanSM
    have hTC : T ∈ polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K'') :=
      Algebra.subset_adjoin (Or.inr ⟨Fin.last l, by simp⟩)
    have hvC : ∀ i, algebraMap K' K'' (X'.v i) ∈
        polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T : Fin (l + 1) → K'') :=
      fun i => Algebra.subset_adjoin (Or.inr ⟨i.castSucc, by simp⟩)
    rintro _ ⟨_, ⟨s, hs, rfl⟩, c, hc, rfl⟩
    refine mul_mem (algebraMap_mem_polynomialChart_snoc P X'.v T (hS₀ hs)) ?_
    rcases hc with hc | ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    · rw [Set.mem_singleton_iff.1 hc]
      exact mul_mem (pow_mem hTC _) (prod_mem fun i _ => pow_mem (hvC i) _)
    · exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨m, hMEqSpanSM hm, rfl⟩)) (prod_mem fun i _ => pow_mem (hvC i) _)
  have hx0 : T ^ (r * d) * ∏ i, algebraMap K' K'' (X'.v i) ^ (-b i).toNat ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hT0) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv0 i))
  refine ⟨hI.loc ?_, hI.inv_loc ?_, ?_, ?_⟩
  · rintro R ⟨P, hPc, hPX, hRs⟩
    have hCl := isNormalAffineChart_polynomialChart hPc X'.indep X'.gen
    have hClY : spec (polynomialChart P X'.v) ⊆ prodAffineSpace F₀.X X'.v := fun R' hR' => ⟨P, hPc, hPX, hR'⟩
    obtain ⟨S₀, -, hS₀A, ⟨f₀, hf₀S, hf₀0⟩, hS₀⟩ := hIi _ hCl hClY
    obtain ⟨SM, -, hSMP, -, hMEqSpanSM⟩ := hMi P hPc hPX
    refine ⟨_, _, isNormalAffineChart_polynomialChart hPc hindw hgenw, hRs, ⟨hmemC P hS₀A hSMP, fun R' hR' =>
      radiusTorsorBlowupIdeal_eq_spanIn hB hV F₀ X'.v T (r * d) b M I₀ hPc hPX hS₀ hMEqSpanSM hR'⟩, ?_⟩
    exact ⟨_, ⟨_, ⟨f₀, hf₀S, rfl⟩, _, Or.inl rfl, rfl⟩, mul_ne_zero ((map_ne_zero _).2 hf₀0) hx0⟩
  · rintro R ⟨P, hPc, hPX, hRs⟩
    have hCl := isNormalAffineChart_polynomialChart hPc X'.indep X'.gen
    have hClY : spec (polynomialChart P X'.v) ⊆ prodAffineSpace F₀.X X'.v := fun R' hR' => ⟨P, hPc, hPX, hR'⟩
    have hClI : X'.F.G.IsHomogeneous (polynomialChart P X'.v) := isHomogeneous_polynomialChart hG X'.deg0 P X'.v (fun i => ⟨_, X'.degv i⟩)
    obtain ⟨S₀, hS₀A, hS₀h, hS₀⟩ := hIinv _ hCl hClI hClY
    obtain ⟨SM, -, hSMP, -, hMEqSpanSM⟩ := hMi P hPc hPX
    refine ⟨_, _, isNormalAffineChart_polynomialChart hPc hindw hgenw, isHomogeneous_polynomialChart hG h0'' P _ hwh, hRs,
      ⟨hmemC P hS₀A hSMP, fun R' hR' => radiusTorsorBlowupIdeal_eq_spanIn hB hV F₀ X'.v T (r * d) b M I₀ hPc hPX hS₀ hMEqSpanSM hR'⟩, ?_⟩
    rintro _ ⟨_, ⟨s, hs, rfl⟩, c, hc, rfl⟩
    obtain ⟨m, hm⟩ := hS₀h s hs
    refine isHomogeneous_mul ⟨_, hdeg _ _ hm⟩ ?_
    rcases hc with hc | ⟨_, ⟨f, -, rfl⟩, rfl⟩
    · rw [Set.mem_singleton_iff.1 hc]
      exact isHomogeneous_mul (isHomogeneous_pow hTh _) (isHomogeneous_prod _ _ fun i => isHomogeneous_pow (hvh i) _)
    · exact isHomogeneous_mul ⟨0, h0'' f⟩ (isHomogeneous_prod _ _ fun i => isHomogeneous_pow (hvh i) _)
  · intro R' hR'
    exact mem_normalizedBlowup_of_mem_radiusTorsorOfIdeals hB hV hVT hIc hP F₀ X' Nn Dd r T a d b M I₀ hr hprin hND hmon hd hn hT0 hIopen.1 hMe hR'
  · rintro R' ⟨A, m₁, m₂, hRadiusTorsorChartData, hs⟩
    obtain ⟨hA, -, hAX, -, -, -, -, hgen⟩ := id hRadiusTorsorChartData
    have htop : (⊤ : Subalgebra k K') ∈ spec A := hB.top hA.2.1
    obtain ⟨⟨n₁, hn₁, hN₁⟩, ⟨n₂, hn₂, hN₂⟩⟩ := hmon ⊤ (hAX htop)
    have hm₁0 : m₁ ≠ 0 := RadiusTorsor.ne_zero_of_spanIn_eq hn₁.2.1 hN₁ (hgen ⊤ htop).1
    have hm₂0 : m₂ ≠ 0 := RadiusTorsor.ne_zero_of_spanIn_eq hn₂.2.1 hN₂ (hgen ⊤ htop).2
    have hq : m₁ / m₂ ∈ A := hB.mem_local.2 fun R hR => RadiusTorsor.div_mem_of_mem_spanIn hm₂0 (by
      rw [← (hgen R hR).2]; apply hND R (hAX hR); rw [(hgen R hR).1]; exact Submodule.subset_span rfl)
    exact ⟨_, RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hA hm₁0 hm₂0 hr hq hadj, hs,
      fun R'' hR'' => ⟨A, m₁, m₂, hRadiusTorsorChartData, hR''⟩⟩
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

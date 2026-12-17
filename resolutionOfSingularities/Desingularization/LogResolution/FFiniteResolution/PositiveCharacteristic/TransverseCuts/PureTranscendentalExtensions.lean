import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.GaussExtensionCharts
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ExistsIndependentGaussLift
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_sumElim_of_isPureTranscendentalBy (i : K →ₐ[k] K') {ι σ : Type} (v : ι → K') (x : σ → K) (hv : IsPureTranscendentalBy i v) (hs : GeneratesOverPthPowers k x) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) v) := by
  obtain ⟨hp, -, hgen⟩ := hs
  have hpe : ringExpChar K' = ringExpChar K :=
    (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).symm
  set q := ringExpChar K' with hq
  set S : Subring K' := Subring.closure
    ({y | ∃ g ∈ (⊤ : Subalgebra k K'), y = g ^ q} ∪ Set.range (Sum.elim (fun a => i (x a)) v)) with hS
  have hiK : ∀ f : K, i f ∈ S := by
    intro f
    have hle : Subring.closure ({y | ∃ g ∈ (⊤ : Subalgebra k K), y = g ^ ringExpChar K} ∪ Set.range x) ≤
        S.comap i.toRingHom := by
      rw [Subring.closure_le]
      rintro y (⟨g, -, rfl⟩ | ⟨a, rfl⟩)
      · show i (g ^ ringExpChar K) ∈ S
        rw [map_pow, ← hpe]
        exact Subring.subset_closure (Or.inl ⟨i g, Algebra.mem_top, rfl⟩)
      · exact Subring.subset_closure (Or.inr ⟨Sum.inl a, rfl⟩)
    exact hle (hgen f Algebra.mem_top)
  have hq1 : 1 ≤ q := by rw [hpe]; exact hp.le
  have hinv : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    by_cases h0 : s = 0
    · rw [h0, inv_zero]; exact S.zero_mem
    · have e : s⁻¹ = s ^ (q - 1) * s⁻¹ ^ q := by
        obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
        rw [hn, Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
      rw [e]
      exact S.mul_mem (S.pow_mem hs _) (Subring.subset_closure (Or.inl ⟨s⁻¹, Algebra.mem_top, rfl⟩))
  let F : Subfield K' := { S with inv_mem' := hinv }
  let L : IntermediateField k K' := F.toIntermediateField fun c => by
    show algebraMap k K' c ∈ S
    rw [← i.commutes c]
    exact hiK _
  have htop : (⊤ : IntermediateField k K') ≤ L := by
    rw [← hv.2, adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact hiK f
    · exact Subring.subset_closure (Or.inr ⟨Sum.inr a, rfl⟩)
  refine ⟨by rw [← hq, hpe]; exact hp, fun _ _ => Algebra.mem_top, fun g _ => ?_⟩
  exact htop (IntermediateField.mem_top : g ∈ (⊤ : IntermediateField k K'))

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ExistsIndependentGaussLift

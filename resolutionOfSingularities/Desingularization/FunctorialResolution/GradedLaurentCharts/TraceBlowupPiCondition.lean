import Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupDivisors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictSpanComparison
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformComparison
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPiCondition
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_pi_clause {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    (hzGR : ∀ i, zG i ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) (hπR : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hπZ : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ((∀ h : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P))
    (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime]
    (hQh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) Q) :
    (∀ h : (single (nπ + n) (cπ * c) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n, (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) ∈ Q) ↔
      ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) c n zG i) ≤ Q := by
  classical
  have hPh := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_comap_chartInclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q hQh
  have hprod : (single (nπ + n) (cπ * c) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single nπ cπ * single n c := by
    rw [single_mul_single]
  have hmemC : (single (nπ + n) (cπ * c) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n := by
    rw [hprod]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hπR) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR)
  have e : (⟨_, hmemC⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart ⟨_, hπR⟩ * ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ :=
    Subtype.ext (by simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_val, MulMemClass.coe_mul]; exact hprod)
  have hRπ := hπZ (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n)))) hPh
  constructor
  · intro h
    have h1 := h hmemC
    rw [e] at h1
    by_cases hzQ : (⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) ∈ Q
    · refine ⟨Fin.last s, ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_singleton _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR), Ideal.span_le, Set.singleton_subset_iff]
      exact hzQ
    · have hπQ : (⟨_, hπR⟩ : R) ∈ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart) := by
        rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
        · exact h2
        · exact absurd h2 hzQ
      obtain ⟨i, hi⟩ := hRπ.mp (fun _ => hπQ)
      refine ⟨i.castSucc, ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc]
      exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_strictTransformSet_le_iff _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR) hzQ (hzGR i)).mpr hi
  · intro hex h
    have e' : (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart ⟨_, hπR⟩ * ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ := e
    rw [e']
    obtain ⟨i, hi⟩ := hex
    induction i using Fin.lastCases with
    | last =>
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_last, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_singleton _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR), Ideal.span_le,
        Set.singleton_subset_iff] at hi
      exact Q.mul_mem_left _ hi
    | cast j =>
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.blowupDivisors_castSucc] at hi
      have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_le_comap_of_strictTransform_le Q (hzGR j) hi
      exact Q.mul_mem_right _ ((hRπ.mpr ⟨j, h2⟩) hπR)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPiCondition

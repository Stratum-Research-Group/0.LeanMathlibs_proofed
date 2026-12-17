import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NormalizationCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveHomogeneousClosedSubspace
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  {j : ℕ} {F : EquivariantBoundaryVariety k K j} {η' : Subalgebra k K} (ρ' : η' →ₐ[k] K') (Q : QuasiProjectiveSections F)

theorem mem_specializationImage {A : Subalgebra k K} {x : K'} : x ∈ specializationImage η' ρ' A ↔ ∃ y : η', (y : K) ∈ A ∧ ρ' y = x := by
  simp [specializationImage, Subalgebra.mem_map, Subalgebra.mem_comap]

def ChartIndex (η' : Subalgebra k K) (Q : QuasiProjectiveSections F) : Type := {i : Fin (Q.M + 1) // ∀ l, Q.s l / Q.s i ∈ η'}

noncomputable def affineChart (i : Fin (Q.M + 1)) : Subalgebra k K := Classical.choose (Q.aff i)

theorem affineChart_isNormalAffineChart_isHomogeneous_spec (i : Fin (Q.M + 1)) : IsNormalAffineChart (affineChart Q i) ∧ F.G.IsHomogeneous (affineChart Q i) ∧
    spec (affineChart Q i) = {R | R ∈ F.X ∧ ∀ l, Q.s l / Q.s i ∈ R} := Classical.choose_spec (Q.aff i)

theorem affineChart_le (hB : ChartAxioms k) (hη : η' ∈ F.X) (i : ChartIndex η' Q) : affineChart Q i.1 ≤ η' := by
  have h : η' ∈ spec (affineChart Q i.1) := by rw [(affineChart_isNormalAffineChart_isHomogeneous_spec Q i.1).2.2]; exact ⟨hη, i.2⟩
  exact ((hB.spec_iff).1 h).2.1

theorem sections_div_mem_affineChart (hB : ChartAxioms k) (i l : Fin (Q.M + 1)) : Q.s l / Q.s i ∈ affineChart Q i :=
  (hB.mem_local).2 fun R hR => by rw [(affineChart_isNormalAffineChart_isHomogeneous_spec Q i).2.2] at hR; exact hR.2 l

theorem exists_pow_ratio_mul_mem_affineChart (hB : ChartAxioms k) (a b : Fin (Q.M + 1)) :
    ∀ y ∈ affineChart Q a, ∃ n : ℕ, (Q.s a / Q.s b) ^ n * y ∈ affineChart Q b := by
  intro y hy
  have hf := sections_div_mem_affineChart Q hB b a
  have hf0 : Q.s a / Q.s b ≠ 0 := div_ne_zero (Q.ne a) (Q.ne b)
  refine ((hB.mem_away hf hf0).1 ((hB.mem_local).2 fun R hR => ?_))
  rw [(hB.away_chart (affineChart_isNormalAffineChart_isHomogeneous_spec Q b).1 hf hf0).2] at hR
  obtain ⟨hRb, hU⟩ := hR
  rw [(affineChart_isNormalAffineChart_isHomogeneous_spec Q b).2.2] at hRb
  have hRa : R ∈ spec (affineChart Q a) := by
    rw [(affineChart_isNormalAffineChart_isHomogeneous_spec Q a).2.2]
    refine ⟨hRb.1, fun l => ?_⟩
    have : Q.s l / Q.s a = (Q.s l / Q.s b) * (Q.s a / Q.s b)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (Q.s b) (Q.s a), mul_div_mul_right _ _ (Q.ne b)]
    rw [this]; exact R.mul_mem (hRb.2 l) hU.2.2
  exact ((hB.spec_iff).1 hRa).2.1 hy

theorem apply_ne_zero_of_isUnitIn (hker : ∀ x : η', ρ' x = 0 ↔ ¬ IsUnitIn η' (x : K)) {x : η'} (hx : IsUnitIn η' (x : K)) : ρ' x ≠ 0 :=
  fun h => ((hker x).1 h) hx

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace

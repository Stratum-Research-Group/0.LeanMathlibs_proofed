import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem isPureTranscendentalBasis_of_isOneVariableCube [Desingularization.PerfectBaseField k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    (h : IsOneVariableCube A B i T N) : IsPureTranscendentalBasis i ![T] := by
  refine ⟨?_, ?_⟩
  · have := h.indep.comp (fun _ : Fin 1 => ()) (fun a b _ => Subsingleton.elim a b)
    convert this using 1
    funext a; fin_cases a; rfl
  · rw [← h.gen]; congr 2; ext x; simp

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_map_iff (i : K →ₐ[k] K') {y : Subalgebra k K} {x : K} : i x ∈ y.map i ↔ x ∈ y := by
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [i.toRingHom.injective h] at ha
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) : BirationalAlgebra.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rw [Subalgebra.mem_comap] at hx
  rcases hz (i x) hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨(Subalgebra.mem_comap _ _ _).2 h1, fun h => h2 (by simp [h]), ?_⟩
    rw [Subalgebra.mem_comap, map_inv₀]; exact h3
  · right
    refine ⟨(Subalgebra.mem_comap _ _ _).2 (by simpa using h1), fun h => h2 (by rw [← map_one i, ← map_sub, h, map_zero]), ?_⟩
    rw [Subalgebra.mem_comap, map_inv₀, map_sub, map_one]; exact h3

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (h : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) y := by
  refine ⟨fun x hx => h.1 ((map_mem_map_iff i).2 hx), fun x hx => ⟨h.1 ((map_mem_map_iff i).2 hx.1), fun hu => ?_⟩⟩
  have hn : i x ∈ Desingularization.LogRegularModels.nonUnits (y.map i) := by
    refine ⟨(map_mem_map_iff i).2 hx.1, fun hu' => hx.2 ⟨hx.1, fun h0 => hu'.2.1 (by simp [h0]), ?_⟩⟩
    have := hu'.2.2
    rw [← map_inv₀, map_mem_map_iff] at this
    exact this
  have hn' := h.2 hn
  refine hn'.2 ⟨hn'.1, fun h0 => hu.2.1 ?_, ?_⟩
  · exact (map_eq_zero i).1 h0
  · have := hu.2.2
    rw [Subalgebra.mem_comap, map_inv₀] at this
    exact this

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : BirationalAlgebra.IsLocalSubalgebra R :=
  (hB.spec_iff.1 h).1

theorem mem_spec_of_dominates (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (i : K →ₐ[k] K') {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {Ay : Subalgebra k K} (hAyW : Desingularization.LogRegularModels.spec Ay ⊆ W) {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) (hle : Ay.map i ≤ z)
    {y : Subalgebra k K} (hy : y ∈ W) (hdom : Desingularization.LogRegularModels.Dominates z (y.map i)) : y ∈ Desingularization.LogRegularModels.spec Ay := by
  obtain ⟨R, ⟨hR, hRd⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hz) (fun x hx => hle ((map_mem_map_iff i).2 hx))
  have := hVar.dom_eq hW (hAyW hR) hy (isLocalSubalgebra_comap i hz) hRd (dominates_comap_of_dominates_map i hdom)
  rwa [← this]

theorem mem_spanIn_one_iff {R : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {1} ↔ x ∈ R := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [Algebra.smul_def]
  · intro hx; exact ⟨⟨x, hx⟩, by simp [Algebra.smul_def]⟩
end
end Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily

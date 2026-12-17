import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isAlgIndepGenerators_of_cube [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    (h : IsCubeOneVariable A B i T N) : IsAlgIndepGenerators i ![T] := by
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
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) : BirationalSubalgebras.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rw [Subalgebra.mem_comap] at hx
  rcases hz (i x) hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨(Subalgebra.mem_comap _ _ _).2 h1, fun h => h2 (by simp [h]), ?_⟩
    rw [Subalgebra.mem_comap, map_inv₀]
    exact h3
  · right
    refine ⟨(Subalgebra.mem_comap _ _ _).2 (by simpa using h1),
      fun h => h2 (by rw [← map_one i, ← map_sub, h, map_zero]), ?_⟩
    rw [Subalgebra.mem_comap, map_inv₀, map_sub, map_one]
    exact h3

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (h : Dominates z (y.map i)) :
    Dominates (z.comap i) y := by
  refine ⟨fun x hx => h.1 ((map_mem_map_iff i).2 hx),
    fun x hx => ⟨h.1 ((map_mem_map_iff i).2 hx.1), fun hu => ?_⟩⟩
  have hn : i x ∈ nonUnitsIn (y.map i) := by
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

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : BirationalSubalgebras.IsLocalSubalgebra R :=
  (hB.spec_iff.1 h).1

theorem mem_spec_of_dominates_map (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (i : K →ₐ[k] K') {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {Ay : Subalgebra k K} (hAyW : spec Ay ⊆ W) {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hle : Ay.map i ≤ z)
    {y : Subalgebra k K} (hy : y ∈ W) (hdom : Dominates z (y.map i)) : y ∈ spec Ay := by
  obtain ⟨R, ⟨hR, hRd⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hz) (fun x hx => hle ((map_mem_map_iff i).2 hx))
  have := hVar.dom_eq hW (hAyW hR) hy (isLocalSubalgebra_comap i hz) hRd (dominates_comap_of_dominates_map i hdom)
  rwa [← this]

theorem mem_spanIn_singleton_one_iff {R : Subalgebra k K} {x : K} : x ∈ spanIn R {1} ↔ x ∈ R := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [Algebra.smul_def]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Algebra.smul_def]⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily

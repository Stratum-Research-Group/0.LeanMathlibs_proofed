import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.TaylorRadiusFormula
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra k K) : Desingularization.LogRegularModels.Dominates a a := ⟨le_rfl, le_rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i f) ↔ Desingularization.LogRegularModels.IsUnitIn R f := by
  have inj : Function.Injective i := i.toRingHom.injective
  have mem : ∀ g, i g ∈ R.map i ↔ g ∈ R := fun g =>
    ⟨fun h => by obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h; rw [← inj e]; exact hx,
     fun h => Subalgebra.mem_map.2 ⟨g, h, rfl⟩⟩
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [mem, ← map_inv₀, mem]
  simp only [ne_eq, map_eq_zero_iff i inj]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R : Subalgebra k K') {f : K} (hf : f ∈ R.comap i) :
    Desingularization.LogRegularModels.IsUnitIn (R.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn R (i f) := by
  have inj : Function.Injective i := i.toRingHom.injective
  unfold Desingularization.LogRegularModels.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff i inj]

theorem dominates_map (i : K →ₐ[k] K') {R S : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R S) :
    Desingularization.LogRegularModels.Dominates (R.map i) (S.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hu⟩
  obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hx
  have : s ∈ Desingularization.LogRegularModels.nonUnits S := ⟨hs, fun h' => hu ((isUnitIn_map_iff i S s).2 h')⟩
  obtain ⟨h1, h2⟩ := h.2 this
  exact ⟨Subalgebra.mem_map.2 ⟨s, h1, rfl⟩, fun h' => h2 ((isUnitIn_map_iff i R s).1 h')⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) :
    Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun f hf => h.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩), ?_⟩
  rintro f ⟨hf, hu⟩
  have hm : i f ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun h' => hu ((isUnitIn_map_iff i R f).1 h')⟩
  obtain ⟨h1, h2⟩ := h.2 hm
  exact ⟨h1, fun h' => h2 ((isUnitIn_comap_iff i R' h1).1 h')⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalAlgebra.IsLocalSubalgebra R') : BirationalAlgebra.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  have hx1 : (1 : K) - x ∈ R'.comap i := sub_mem (one_mem _) hx
  rcases h (i x) hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i R' hx).2 a)
  · refine Or.inr ((isUnitIn_comap_iff i R' hx1).2 ?_)
    simpa using a

theorem hasCenter_of_comap_of_dominates {i : K →ₐ[k] K'} {w' : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hr : w.R = w'.R.comap i ∧ ∀ f, w.v f = w'.v (i f))
    {z' : Subalgebra k K'} {y : Subalgebra k K} (hc : w'.HasCenter z') (hd : Desingularization.LogRegularModels.Dominates z' (y.map i)) : w.HasCenter y := by
  have hmap : ∀ f ∈ y, i f ∈ z' := fun f hf => hd.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hc.1 (hmap f hf)
  · rw [hr.2 f]
    refine ⟨(hc.2 _ (hmap f hf)).1, ?_⟩
    rw [(hc.2 _ (hmap f hf)).2]
    constructor
    · intro h hu
      exact h (hd.1 ((isUnitIn_map_iff i y f).2 hu).2.2 |> fun hinv => ⟨hmap f hf, ((isUnitIn_map_iff i y f).2 hu).2.1, hinv⟩)
    · intro h hu
      obtain ⟨-, h2⟩ := hd.2 ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun h' => h ((isUnitIn_map_iff i y f).1 h')⟩
      exact h2 hu
end

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes

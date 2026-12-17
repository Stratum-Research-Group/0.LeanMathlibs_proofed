import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogCoordinatesAtCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra vk.integer K) : Dominates a a := ⟨le_rfl, le_rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f) ↔ IsUnitIn R f := by
  have inj : Function.Injective i := i.toRingHom.injective
  have mem : ∀ g, i g ∈ R.map (i.restrictScalars vk.integer) ↔ g ∈ R := fun g =>
    ⟨fun h => by obtain ⟨x, hx, e⟩ := Subalgebra.mem_map.1 h; rw [← inj e]; exact hx,
     fun h => Subalgebra.mem_map.2 ⟨g, h, rfl⟩⟩
  unfold IsUnitIn
  rw [mem, ← map_inv₀, mem]
  simp only [ne_eq, map_eq_zero_iff i inj]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K') {f : K} (hf : f ∈ R.comap (i.restrictScalars vk.integer)) :
    IsUnitIn (R.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn R (i f) := by
  have inj : Function.Injective i := i.toRingHom.injective
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, ne_eq, map_eq_zero_iff i inj]

theorem dominates_map (i : K →ₐ[k] K') {R S : Subalgebra vk.integer K} (h : Dominates R S) :
    Dominates (R.map (i.restrictScalars vk.integer)) (S.map (i.restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hu⟩
  obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hx
  have : s ∈ nonunitsIn S := ⟨hs, fun h' => hu ((isUnitIn_map_iff i S s).2 h')⟩
  obtain ⟨h1, h2⟩ := h.2 this
  exact ⟨Subalgebra.mem_map.2 ⟨s, h1, rfl⟩, fun h' => h2 ((isUnitIn_map_iff i R s).1 h')⟩

theorem dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates R' (R.map (i.restrictScalars vk.integer))) :
    Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun f hf => h.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩), ?_⟩
  rintro f ⟨hf, hu⟩
  have hm : i f ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) :=
    ⟨Subalgebra.mem_map.2 ⟨f, hf, rfl⟩, fun h' => hu ((isUnitIn_map_iff i R f).1 h')⟩
  obtain ⟨h1, h2⟩ := h.2 hm
  exact ⟨h1, fun h' => h2 ((isUnitIn_comap_iff i R' h1).1 h')⟩

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra R') : CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  have hx1 : (1 : K) - x ∈ R'.comap (i.restrictScalars vk.integer) := sub_mem (one_mem _) hx
  rcases h (i x) hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i R' hx).2 a)
  · refine Or.inr ((isUnitIn_comap_iff i R' hx1).2 ?_)
    simpa using a

theorem hasCenter_of_restriction {i : K →ₐ[k] K'} {w' : SeminormPoint vk K'} {w : SeminormPoint vk K} (hr : w.R = w'.R.comap (i.restrictScalars vk.integer) ∧ ∀ f, w.v f = w'.v (i f))
    {z' : Subalgebra vk.integer K'} {y : Subalgebra vk.integer K} (hc : w'.HasCenter z') (hd : Dominates z' (y.map (i.restrictScalars vk.integer))) : w.HasCenter y := by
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

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers

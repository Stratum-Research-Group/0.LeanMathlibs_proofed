import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isOpenSubspace_self {V W : ModelSpace vk K} (h : IsOpenSubspace V W) : IsOpenSubspace V V := ⟨subset_rfl, h.2⟩

theorem isOpenSubspace_spec {A : Subalgebra vk.integer K} (hA : IsAffineChart A) : IsOpenSubspace (spec A) (spec A) :=
  ⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem isCoherentIdealSheaf_of_subset {V W : ModelSpace vk K} {J : IdealSheaf vk K} (h : IsCoherentIdealSheaf W J) (hVW : V ⊆ W) : IsCoherentIdealSheaf V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem idealNorm_congr {W : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint vk K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [h R hR], rfl⟩

theorem isCosupportedIn_self (hi : IdealSheafProperties vk) {V : ModelSpace vk K} {P : IdealSheaf vk K} (hV : IsOpenSubspace V V) (hP : IsCoherentIdealSheaf V P) :
    IsCosupportedIn V P P := by
  intro R hR f hf
  obtain ⟨h1, h2, -⟩ := hi.at_pt hV hP hR
  exact ⟨h1 hf, 1, by rw [pow_one, h2]; exact hf⟩

theorem idealNorm_lt_one_of_subset_nonunitsIn (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) {V : ModelSpace vk K} {I : IdealSheaf vk K} {w : SeminormPoint vk K} {x}
    (hV : IsOpenSubspace V V) (hVv : IsSeparatedVariety V) (hI : IsCoherentIdealSheaf V I) (hx : x ∈ V) (cx : w.HasCenter x)
    (hIx : I x ⊆ nonunitsIn x) : idealNorm V I w < 1 := by
  obtain ⟨h1, -, T, hT, ⟨f0, hf0, -⟩, hTe⟩ := hi.at_pt hV hI hx
  have hTSubsetIdeal : T ⊆ I x := by
    rw [hTe]
    exact Submodule.subset_span
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm hVv hx cx hT ⟨f0, hf0⟩ (hTSubsetIdeal.trans h1) hTe
  rw [e]
  have hg' := hIx (hTSubsetIdeal hg)
  exact ((cx.2 g hg'.1).2).2 hg'.2

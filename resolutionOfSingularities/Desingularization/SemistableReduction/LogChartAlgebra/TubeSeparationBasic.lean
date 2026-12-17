import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self_of_isOpenIn {V W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsOpenSubspace V W) : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, h.2⟩

theorem isOpenIn_spec_self {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.spec A) (Desingularization.LogRegularModels.spec A) :=
  ⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem isIdealSheaf_of_subset {V W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hVW : V ⊆ W) : Desingularization.LogRegularModels.IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem idealNorm_congr {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    Desingularization.LogRegularModels.idealNorm W I w = Desingularization.LogRegularModels.idealNorm W J w := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [h R hR], rfl⟩

theorem isCosupportedIn_self (hi : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} {P : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsOpenSubspace V V) (hP : Desingularization.LogRegularModels.IsCoherentIdeal V P) :
    Desingularization.LogRegularModels.IsCosupportedIn V P P := by
  intro R hR f hf
  obtain ⟨h1, h2, -⟩ := hi.at_pt hV hP hR
  exact ⟨h1 hf, 1, by rw [pow_one, h2]; exact hf⟩

theorem idealNorm_lt_one_of_subset_nonunits (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) {V : Desingularization.LogRegularModels.Model k K} {I : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {x}
    (hV : Desingularization.LogRegularModels.IsOpenSubspace V V) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hI : Desingularization.LogRegularModels.IsCoherentIdeal V I) (hx : x ∈ V) (cx : w.HasCenter x)
    (hIx : I x ⊆ Desingularization.LogRegularModels.nonUnits x) : Desingularization.LogRegularModels.idealNorm V I w < 1 := by
  obtain ⟨h1, -, T, hT, ⟨f0, hf0, -⟩, hTe⟩ := hi.at_pt hV hI hx
  have hTSubsetIdeal : T ⊆ I x := by
    rw [hTe]
    exact Submodule.subset_span
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm hVv hx cx hT ⟨f0, hf0⟩ (hTSubsetIdeal.trans h1) hTe
  rw [e]
  have hg' := hIx (hTSubsetIdeal hg)
  exact ((cx.2 g hg'.1).2).2 hg'.2

end Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms

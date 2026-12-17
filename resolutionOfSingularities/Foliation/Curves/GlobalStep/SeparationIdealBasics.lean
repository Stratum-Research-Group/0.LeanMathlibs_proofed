import Foliation.Curves.GlobalStep.GradedVarietyWithBoundaryDefs
import Foliation.Curves.GlobalStep.InvariantSpaceIdeals
import Foliation.Curves.GlobalStep.NormalizedBlowupVariety
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed

open scoped BigOperators
namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self_of_isOpenIn {V W : Model k K} (h : IsOpenSubspace V W) : IsOpenSubspace V V := ⟨subset_rfl, h.2⟩

theorem isOpenIn_spec_self {A : Subalgebra k K} (hA : IsAffineChart A) : IsOpenSubspace (spec A) (spec A) :=
  ⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem isCoherentIdeal_of_subset {V W : Model k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hVW : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p

theorem inorm_congr_of_forall_mem_eq {W : Model k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm; congr 1; ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩; exact ⟨R, hR, c, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩; exact ⟨R, hR, c, f, by rwa [h R hR], rfl⟩

theorem isCosupportedIn_self_of_idls (hi : CoherentIdealProperties k) {V : Model k K} {P : IdealSheaf k K} (hV : IsOpenSubspace V V) (hP : IsCoherentIdeal V P) :
    IsCosupportedIn V P P := by
  intro R hR f hf
  obtain ⟨h1, h2, -⟩ := hi.at_pt hV hP hR
  exact ⟨h1 hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem inorm_lt_one_of_subset_nonUnits (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) {V : Model k K} {I : IdealSheaf k K} {w : SeminormPoint k K} {x}
    (hV : IsOpenSubspace V V) (hVv : IsNormalVariety V) (hI : IsCoherentIdeal V I) (hx : x ∈ V) (cx : w.HasCenter x)
    (hIx : I x ⊆ nonUnits x) : idealNorm V I w < 1 := by
  obtain ⟨h1, -, T, hT, ⟨f0, hf0, -⟩, hTe⟩ := hi.at_pt hV hI hx
  have hTI : T ⊆ I x := by rw [hTe]; exact Submodule.subset_span
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm hVv hx cx hT ⟨f0, hf0⟩ (hTI.trans h1) hTe
  rw [e]
  have hg' := hIx (hTI hg)
  exact ((cx.2 g hg'.1).2).2 hg'.2

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self_of_isOpenIn {V W : BirationalSpace k K} (h : IsOpenIn V W) : IsOpenIn V V := ⟨subset_rfl, h.2⟩

theorem isOpenIn_spec_of_isAffineChart {A : Subalgebra k K} (hA : IsAffineChart A) : IsOpenIn (spec A) (spec A) :=
  ⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem isCoherentIdeal_of_subset {V W : BirationalSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hVW : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hVW)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem idealNorm_congr {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rwa [h R hR], rfl⟩

theorem isCosupportedIn_self (hi : IdealSheafProperties k) {V : BirationalSpace k K} {P : IdealSheaf k K} (hV : IsOpenIn V V) (hP : IsCoherentIdeal V P) :
    IsCosupportedIn V P P := by
  intro R hR f hf
  obtain ⟨h1, h2, -⟩ := hi.at_pt hV hP hR
  exact ⟨h1 hf, 1, by rw [pow_one, h2]; exact hf⟩

theorem idealNorm_lt_one_of_subset_nonUnitsIn (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) {V : BirationalSpace k K} {I : IdealSheaf k K} {w : SeminormPoint k K} {x}
    (hV : IsOpenIn V V) (hVv : IsNormalSeparatedVariety V) (hI : IsCoherentIdeal V I) (hx : x ∈ V) (cx : w.HasCenterOn x)
    (hIx : I x ⊆ nonUnitsIn x) : idealNorm V I w < 1 := by
  obtain ⟨h1, -, T, hT, ⟨f0, hf0, -⟩, hTe⟩ := hi.at_pt hV hI hx
  have hTSubIdeal : T ⊆ I x := by
    rw [hTe]
    exact Submodule.subset_span
  obtain ⟨⟨g, hg, e⟩, -⟩ := hp.norm hVv hx cx hT ⟨f0, hf0⟩ (hTSubIdeal.trans h1) hTe
  rw [e]
  have hg' := hIx (hTSubIdeal hg)
  exact ((cx.2 g hg'.1).2).2 hg'.2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube

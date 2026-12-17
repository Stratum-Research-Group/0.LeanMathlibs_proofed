import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem powIdeal_zero (π : IdealSheaf k K) : powIdeal π 0 = fun R : Subalgebra k K => (R : Set K) := by
  funext R
  ext x
  simp only [powIdeal, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem idealNorm_eq_sSup_of_unique_center {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hR : R ∈ W) (c : w.HasCenterOn R)
    (u : ∀ R' ∈ W, w.HasCenterOn R' → R' = R) : idealNorm W J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', h', c', f, hf, rfl⟩
    obtain rfl := u R' h' c'
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem sSup_image_toFun_mono {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {I J : Set K} (hSubset : I ⊆ J)
    (hJ : J ⊆ R) (hne : I.Nonempty) : sSup (w.v '' I) ≤ sSup (w.v '' J) :=
  csSup_le_csSup ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1⟩ (hne.image _)
    (Set.image_mono hSubset)

theorem sSup_image_toFun_le_one {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {J : Set K} (hJ : J ⊆ R)
    (hne : J.Nonempty) : sSup (w.v '' J) ≤ 1 :=
  csSup_le (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1)

theorem le_sSup_image_toFun {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {J : Set K} (hJ : J ⊆ R) {f : K}
    (hf : f ∈ J) : w.v f ≤ sSup (w.v '' J) :=
  le_csSup ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact (c.2 g (hJ hg)).1⟩ ⟨f, hf, rfl⟩

theorem isMonomialIdeal_congr {π π' J : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) :
    IsMonomialIdeal π J R ↔ IsMonomialIdeal π' J R := by
  unfold IsMonomialIdeal monomials
  rw [e]

theorem isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : IsLogRegular π R ↔ IsLogRegular π' R := by
  unfold IsLogRegular
  rw [e]

theorem isSimpleNormalCrossingsAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : IsSimpleNormalCrossingsAt π R ↔ IsSimpleNormalCrossingsAt π' R := by
  unfold IsSimpleNormalCrossingsAt
  rw [e]

theorem continuous_idealNorm_of_isCosupportedIn {j : ℕ} (F : TorusVarietyWithBoundary k K j) {σ : IdealSheaf k K} (h1 : IsCoherentIdeal F.X σ) (h2 : IsCosupportedIn F.X σ F.π) :
    @Continuous _ _ F.normTopology _ (idealNorm F.X σ) :=
  continuous_iInf_dom (i := ⟨σ, h1, h2⟩) continuous_induced_dom

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

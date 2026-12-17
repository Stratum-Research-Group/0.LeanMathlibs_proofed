import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem powIdeal_zero (π : Desingularization.LogRegularModels.IdealSheaf k K) : powIdeal π 0 = fun R : Subalgebra k K => (R : Set K) := by
  funext R; ext x
  simp only [powIdeal, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem idealNorm_eq_sSup_of_hasCenter {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hR : R ∈ W) (c : w.HasCenter R)
    (u : ∀ R' ∈ W, w.HasCenter R' → R' = R) : Desingularization.LogRegularModels.idealNorm W J w = sSup (w.v '' J R) := by
  unfold Desingularization.LogRegularModels.idealNorm; congr 1; ext t; constructor
  · rintro ⟨R', h', c', f, hf, rfl⟩; obtain rfl := u R' h' c'; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨R, hR, c, f, hf, rfl⟩

theorem sSup_image_toFun_mono {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenter R) {I J : Set K} (hSubset : I ⊆ J)
    (hJ : J ⊆ R) (hne : I.Nonempty) : sSup (w.v '' I) ≤ sSup (w.v '' J) :=
  csSup_le_csSup ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1⟩ (hne.image _) (Set.image_mono hSubset)

theorem sSup_image_toFun_le_one {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenter R) {J : Set K} (hJ : J ⊆ R)
    (hne : J.Nonempty) : sSup (w.v '' J) ≤ 1 :=
  csSup_le (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1)

theorem le_sSup_image_toFun {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenter R) {J : Set K} (hJ : J ⊆ R) {f : K}
    (hf : f ∈ J) : w.v f ≤ sSup (w.v '' J) :=
  le_csSup ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1⟩ ⟨f, hf, rfl⟩

theorem isMonomialIdeal_congr {π π' J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π J R ↔ Desingularization.LogRegularModels.IsMonomialIdeal π' J R := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal Desingularization.LogRegularModels.monomials; rw [e]

theorem isLogRegular_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : Desingularization.LogRegularModels.IsLogRegular π R ↔ Desingularization.LogRegularModels.IsLogRegular π' R := by
  unfold Desingularization.LogRegularModels.IsLogRegular; rw [e]

theorem isRegularWithNormalCrossings_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R ↔ Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings; rw [e]

theorem continuous_idealNorm {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {σ : Desingularization.LogRegularModels.IdealSheaf k K} (h1 : Desingularization.LogRegularModels.IsCoherentIdeal F.X σ) (h2 : Desingularization.LogRegularModels.IsCosupportedIn F.X σ F.π) :
    @Continuous _ _ F.normTopology _ (Desingularization.LogRegularModels.idealNorm F.X σ) :=
  continuous_iInf_dom (i := ⟨σ, h1, h2⟩) continuous_induced_dom

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel

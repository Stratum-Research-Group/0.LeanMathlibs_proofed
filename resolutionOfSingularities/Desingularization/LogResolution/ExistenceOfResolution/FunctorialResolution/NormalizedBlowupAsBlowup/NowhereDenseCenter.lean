import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.zeroLocus_nowhereDense_in_center {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusNowhereDenseInCenter.{u} p := by
  intro E
  have hred : IsReduced E.I.subscheme := E.red
  set ι := E.I.subschemeι with hι
  have hZc : IsClosed {z : E.I.subscheme | ι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}} :=
    (E.EE.zeroLocus_isClosed _).preimage ι.continuous
  rw [hZc.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨W', hW'o, hW'⟩ := (ι.isEmbedding.isInducing.isOpen_iff).1 isOpen_interior
  have hzW : ι z ∈ W' := by
    have : z ∈ ι ⁻¹' W' := by rw [hW']; exact hz
    exact this
  obtain ⟨_, ⟨V, hV, rfl⟩, hzU, hUW⟩ :=
    E.EE.isBasis_affineOpens.exists_subset_of_mem_open hzW hW'o
  let U : E.EE.affineOpens := ⟨V, hV⟩
  set t : Γ(E.EE, U.1) := E.EE.presheaf.map (homOfLE le_top).op E.T with ht
  have hbo : E.I.subscheme.basicOpen (ι.app U.1 t) = ⊥ := by
    rw [← Scheme.preimage_basicOpen]
    ext y
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
      TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyU : ι y ∈ W' := hUW (E.EE.basicOpen_le t hy)
    have hyZ : y ∈ interior {z : E.I.subscheme | ι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}} := by
      rw [← hW']; exact hyU
    have h1 := interior_subset hyZ
    simp only [Set.mem_ofPred_eq, Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff,
      forall_eq] at h1
    apply h1
    rw [ht, Scheme.basicOpen_res] at hy
    exact hy.2
  have h0 : ι.app U.1 t = 0 := (basicOpen_eq_bot_iff _).1 hbo
  have hmem : t ∈ E.I.ideal U := by
    rw [← Scheme.IdealSheafData.ker_subschemeι_app]
    exact h0
  have h1 : (1 : Γ(E.EE, U.1)) ∈ E.I.ideal U :=
    E.torsionFree U 1 (by rw [mul_one]; exact hmem)
  have hsupp : ι z ∈ (E.I.support : Set E.EE) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  have := (Scheme.IdealSheafData.mem_supportSet_iff).1 hsupp U
  rw [Scheme.mem_zeroLocus_iff] at this
  exact this 1 h1 (by rw [Scheme.basicOpen_one]; exact hzU)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter

import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenLocusAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupTowerGerm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Set
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isCentredAt_of_mem_normSphere {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) : ∃ R ∈ F.X, w.IsCentredAt R := by
  obtain ⟨⟨-, -, R, hR, hc⟩, -⟩ := hw
  exact ⟨R, hR, hc⟩

theorem subset_of_isCoherentIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J) : ∀ R0 ∈ F.X, J R0 ⊆ R0 :=
  fun _ h => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.EmptyNormSphere.subset_of_isCoherentIdeal F.var hJ h

theorem isSeenMonomiallyAt_unitIdeal_iff {j : ℕ} (F : EquivariantBoundaryVariety k K j) (s : IdealSheaf k K) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) :
    IsSeenMonomiallyAt F s unitIdeal w ↔ ∃ R ∈ blowupLogRegularLocus F s, w.IsCentredAt R := by
  constructor
  · rintro ⟨R, hR, hc, -⟩
    exact ⟨R, hR, hc⟩
  · rintro ⟨R, hR, hc⟩
    have hπ : ∀ R0 ∈ F.X, F.π R0 ⊆ R0 := subset_of_isCoherentIdeal F F.idl
    obtain ⟨R0, hR0, hc0⟩ := exists_isCentredAt_of_mem_normSphere F hw
    refine ⟨R, hR, hc, {1}, ?_, ?_, ?_⟩
    · intro m hm
      simp only [Finset.coe_singleton, mem_singleton_iff] at hm
      subst hm
      refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨EmptyNormSphere.pullback_subset hπ R hf, 1, ?_⟩⟩
      rw [pow_one]
      exact EmptyNormSphere.mem_spanIn_singleton_one (EmptyNormSphere.pullback_subset hπ R hf)
    · intro f hf
      simp only [Finset.coe_singleton]
      exact EmptyNormSphere.mem_spanIn_singleton_one (EmptyNormSphere.pullback_one_subset R hf)
    · intro m hm
      rw [Finset.mem_singleton] at hm
      subst hm
      exact EmptyNormSphere.toFun_le_idealNorm EmptyNormSphere.coe_subset_self hR0 hc0 R0.one_mem

theorem isSeenMonomiallyAt_unitIdeal_of_isSeenMonomiallyAt {j : ℕ} (F : EquivariantBoundaryVariety k K j) (s J : IdealSheaf k K) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (h : IsSeenMonomiallyAt F s J w) :
    IsSeenMonomiallyAt F s unitIdeal w := by
  obtain ⟨R, hR, hc, -⟩ := h
  exact (isSeenMonomiallyAt_unitIdeal_iff F s hw).2 ⟨R, hR, hc⟩

theorem eq_of_isCentredAt_of_mem_blowupLogRegularLocus (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    {w : LocalSeminorm k K} {R R' : Subalgebra k K} (hR : R ∈ blowupLogRegularLocus F s) (hR' : R' ∈ blowupLogRegularLocus F s) (hc : w.IsCentredAt R)
    (hc' : w.IsCentredAt R') : R = R' :=
  hP.cen_uniq (hM.var (⟨s, hs, rfl⟩ : F.IsBlowupModel (normalizedBlowup F.X s))).1 hR.1 hR'.1 hc hc'

theorem isSeenMonomiallyAt_self_of_unitIdeal (hM : ModelProperties k) (hN : NormalizedBlowupIsVariety k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (s : IdealSheaf k K)
    (hs : F.IsAdmissibleIdeal F.X s) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (h : IsSeenMonomiallyAt F s unitIdeal w) : IsSeenMonomiallyAt F s s w := by
  obtain ⟨R, hR, hc⟩ := (isSeenMonomiallyAt_unitIdeal_iff F s hw).1 h
  obtain ⟨g, hg⟩ := (hN K j F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R hR.1
  have hmod : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  have hW := (hM.var hmod).1
  have hQ := hM.pullbackIdealQuasiCoherent K j F _ _ s hmod (isOpenSubspace_self hW) hs
  have hg0 := ne_zero_of_eq_spanIn_singleton hW hQ.1 hR.1 hg
  have hsX := subset_of_isCoherentIdeal F hs.1
  have hgJ : g ∈ pullback F.X s R := by
    rw [hg]
    exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨R, hR, hc, {g}, ?_, ?_, ?_⟩
  · intro m hm
    simp only [Finset.coe_singleton, mem_singleton_iff] at hm
    subst hm
    refine ⟨EmptyNormSphere.pullback_subset hsX R hgJ, hg0, ?_⟩
    intro f hf
    have := hQ.2.2 R hR.1 hf
    rw [hg] at this
    exact radicalIn_spanIn_singleton_subset this
  · rw [hg]
    simp
  · intro m hm
    rw [Finset.mem_singleton] at hm
    subst hm
    exact EmptyNormSphere.toFun_le_idealNorm_of_mem_pullback F hsX hc hgJ

theorem idealNorm_mul_add_pow_and_le_one (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {a b : IdealSheaf k K} (ha : IsCoherentIdeal F.X a) (hb : IsCoherentIdeal F.X b)
    {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) : idealNorm F.X (idealMul a b) w = idealNorm F.X a w * idealNorm F.X b w ∧
      idealNorm F.X (idealAdd a b) w = max (idealNorm F.X a w) (idealNorm F.X b w) ∧
      (∀ n, idealNorm F.X (idealPow a n) w = idealNorm F.X a w ^ n) ∧ idealNorm F.X a w ≤ 1 :=
  let h := hP.norm_ops F.var ha hb (exists_isCentredAt_of_mem_normSphere F hw)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

theorem isCoherentIdeal_unitIdeal (hi : IdealSheafProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) : IsCoherentIdeal F.X unitIdeal :=
  (hi.ops F.idl F.idl).2.2.2.2

theorem idealNorm_unitIdeal_of_mem_normSphere (hi : IdealSheafProperties k) (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) :
    idealNorm F.X unitIdeal w = 1 := by
  obtain ⟨R, hR, hc⟩ := exists_isCentredAt_of_mem_normSphere F hw
  exact ((hP.norm_ops F.var (isCoherentIdeal_unitIdeal hi F) (isCoherentIdeal_unitIdeal hi F) (exists_isCentredAt_of_mem_normSphere F hw)).2.2.2.2.2.2 R hR hc).2 R.one_mem

theorem idealNorm_pos_of_isAdmissibleIdeal (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : LocalSeminorm k K}
    (hw : w ∈ F.normSphere) : 0 < idealNorm F.X J w :=
  hM.pos (hM.self F).1 (isOpenSubspace_self F.var) hJ.1 hJ.2.2 hw.1
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms

import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsSeminormCentredWithCharNorm
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R₀ : Subalgebra k K} (hc : w.IsCentredAt R) (hd : Dominates R R₀) :
    w.IsCentredAt R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

theorem isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR' := hR
  rw [e] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hc A hA, hRA, ?_⟩
  rw [e]
  exact Set.subset_biUnion_of_mem hA

theorem isChartPoint_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hc A hA, hRA⟩

end ExistsSeminormCentredWithCharNorm

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithCharNorm in
theorem existsSeminormCentredWithBoundaryNorm_of_valuativeCriterion (k : Type u) [CommRing k] (hVT : ValuativeCriterion k) (hPF : ValuativePointProperties k) (hI : IdealSheafProperties k) : ExistsSeminormCentredWithBoundaryNorm k := by
  intro K _ _ _ jj F W R hW hRW ⟨R₀, hR₀X, hdom⟩ h1
  obtain ⟨w, hwR, hwc⟩ := hVT.ex (isChartPoint_of_mem hW hRW)
  have hc0 : w.IsCentredAt R₀ := isCentredAt_of_dominates hwc hdom
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, hf0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self F.var) F.idl hR₀X
  have hTπ : T ⊆ F.π R₀ := by
    intro t ht
    rw [hT]
    exact Submodule.subset_span ht
  have hTR : T ⊆ R₀ := fun t ht => hsub (hTπ ht)
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hPF.norm F.var hR₀X hc0 hTf ⟨f0, hf0T⟩ hTR hT
  refine ⟨w, hwR, hwc, ?_, ?_⟩
  · have hpos : 0 < w.v f0 := by
      rcases (w.nonneg f0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hmem : f0 ∈ w.R := by rw [hwR]; trivial
        have := (w.supp f0 hmem).1 h.symm
        apply this
        refine ⟨hmem, hf0, ?_⟩
        rw [hwR]; trivial
    exact lt_of_lt_of_le hpos (hle f0 (hTπ hf0T))
  · rw [hg]
    have hgR : g ∈ R := hdom.1 (hTR hgT)
    refine (((hwc.2 g hgR).1).lt_of_ne ?_)
    intro heq
    have hnu : ¬ ¬ IsUnitIn R g := fun hn => (lt_irrefl (1 : ℝ)) (heq ▸ ((hwc.2 g hgR).2.2 hn))
    have hu : IsUnitIn R g := not_not.1 hnu
    apply h1
    have hgP : g ∈ pullback F.X F.π R := Submodule.subset_span ⟨R₀, hR₀X, hdom, hTπ hgT⟩
    have hsm := Submodule.smul_mem (Submodule.span R {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'})
      (⟨g⁻¹, hu.2.2⟩ : R) hgP
    have e : ((⟨g⁻¹, hu.2.2⟩ : R) • g) = (1 : K) := by
      show g⁻¹ * g = 1
      exact inv_mul_cancel₀ hu.2.1
    rw [e] at hsm
    exact hsm

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

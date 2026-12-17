import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace IntegralClosureIdealNorm
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem idealNorm_eq_zero_of_not_isCentredAt {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} (h : ¬ ∃ R ∈ W, w.IsCentredAt R) :
    idealNorm W J w = 0 := by
  unfold idealNorm
  have : {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f} = (∅ : Set ℝ) := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨R, hR, hc, -⟩; exact h ⟨R, hR, hc⟩
  rw [this, Real.sSup_empty]
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealNorm_mul_add_integralClosureIdeal (hp : ValuativePointProperties k) {W : PointSpace k K} {I J : IdealSheaf k K} (w : LocalSeminorm k K) (hW : IsNormalVariety W)
    (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) :
    idealNorm W (idealMul I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (idealAdd I J) w = max (idealNorm W I w) (idealNorm W J w) ∧ idealNorm W (integralClosureIdeal I) w = idealNorm W I w := by
  by_cases hc : ∃ R ∈ W, w.IsCentredAt R
  · obtain ⟨h1, h2, -, h4, -⟩ := hp.norm_ops hW hI hJ hc
    exact ⟨h1, h2, h4⟩
  · simp only [idealNorm_eq_zero_of_not_isCentredAt hc, mul_zero, max_self, and_self]

theorem isOpenSubspace_self (hv : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem isCosupportedIn_integralClosureIdeal (hc : IntegralClosureProperties k) {W : PointSpace k K} {J π : IdealSheaf k K} (h : IsCosupportedIn W J π) :
    IsCosupportedIn W (integralClosureIdeal J) π := by
  intro R hR f hf
  obtain ⟨hfR, n, hn⟩ := h R hR hf
  refine ⟨hfR, n, ?_⟩
  have h1 : spanIn R (J R) ⊆ spanIn R (integralClosureIdeal J R) := by
    apply Submodule.span_mono
    intro x hx
    exact (hc.span (R := R) (I := J R)).2.2.1 (Submodule.subset_span hx)
  exact h1 hn

theorem exists_finite_subset_of_subset_spanIn {R : Subalgebra k K} {T G : Set K} (hTf : T.Finite) (hTG : T ⊆ spanIn R G) :
    ∃ T' ⊆ G, T'.Finite ∧ T ⊆ spanIn R T' := by
  have : ∀ t ∈ T, ∃ s : Finset K, (↑s : Set K) ⊆ G ∧ t ∈ Submodule.span R (↑s : Set K) :=
    fun t ht => Submodule.mem_span_finite_of_mem_span (hTG ht)
  choose! s hsG hts using this
  refine ⟨⋃ t ∈ T, (↑(s t) : Set K), ?_, hTf.biUnion (fun t _ => (s t).finite_toSet), ?_⟩
  · exact Set.iUnion₂_subset (fun t ht => hsG t ht)
  · intro t ht
    exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := fun t => (↑(s t) : Set K)) ht) (hts t ht)

theorem idealNorm_eq_of_isMonomialIdealAt (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) {W U : PointSpace k K} {π m : IdealSheaf k K} (hWv : IsNormalVariety W)
    (hU : IsOpenSubspace U W) (hm : IsCoherentIdeal U m) (hM : ∀ R ∈ U, IsMonomialIdealAt π m R) {R : Subalgebra k K} (hR : R ∈ U)
    {w w' : LocalSeminorm k K} (hc : w.IsCentredAt R) (hc' : w'.IsCentredAt R) (hv : ∀ g ∈ boundaryMonoid π R, w'.v g = w.v g) :
    idealNorm U m w' = idealNorm U m w := by
  have hUo : IsOpenSubspace U U := ⟨subset_rfl, hU.2⟩
  obtain ⟨-, hsp, T, hTf, ⟨f0, hf0T, hf0⟩, hT⟩ := hi.at_pt hUo hm hR
  have hTG : T ⊆ spanIn R (m R ∩ boundaryMonoid π R) := by
    rw [← hM R hR, hT]; exact Submodule.subset_span
  obtain ⟨T', hT'G, hT'f, hTT'⟩ := exists_finite_subset_of_subset_spanIn hTf hTG
  have heq : m R = spanIn R T' := by
    apply Set.Subset.antisymm
    · rw [hT]; exact Submodule.span_le.mpr hTT'
    · rw [← hsp]; exact Submodule.span_mono (fun x hx => (hT'G hx).1)
  have hne : T'.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have : f0 ∈ m R := by rw [hT]; exact Submodule.subset_span hf0T
    rw [heq, h0] at this
    simp [spanIn] at this
    exact hf0 this
  have hT'R : T' ⊆ R := fun x hx => (hT'G hx).2.1
  have hRW : R ∈ W := hU.1 hR
  rw [hp.norm_res hWv hU.1 ⟨R, hR, hc⟩, hp.norm_res hWv hU.1 ⟨R, hR, hc'⟩]
  obtain ⟨⟨g, hg, hge⟩, hle⟩ := hp.norm (J := m) hWv hRW hc hT'f hne hT'R heq
  obtain ⟨⟨g', hg', hge'⟩, hle'⟩ := hp.norm (J := m) hWv hRW hc' hT'f hne hT'R heq
  have hgm : ∀ x ∈ T', x ∈ m R := fun x hx => (hT'G hx).1
  apply le_antisymm
  · rw [hge', hv g' (hT'G hg').2]; exact hle g' (hgm g' hg')
  · rw [hge, ← hv g (hT'G hg).2]; exact hle' g (hgm g hg)
end
end IntegralClosureIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

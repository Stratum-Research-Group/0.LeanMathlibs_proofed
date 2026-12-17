import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeTorsorLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorusGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupComm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R R') (h2 : Dominates R' R'') : Dominates R R'' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  have hle : Submodule.span R S ≤ Submodule.span R T := Submodule.span_le.2 h
  exact hle hx

theorem spanIn_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.spanIn_mono_subalgebra h S

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  spanIn_subset_of_subset_spanIn (h.trans subset_spanIn)

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.spanIn_spanIn_of_le h S

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = x :=
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.mem_spanIn_singleton

theorem exists_isUnitIn_eq_mul_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (h : spanIn R {x} = spanIn R {y}) :
    ∃ e, IsUnitIn R e ∧ y = e * x := by
  have hy : y ∈ spanIn R {x} := by rw [h]; exact subset_spanIn rfl
  have hx' : x ∈ spanIn R {y} := by rw [← h]; exact subset_spanIn rfl
  obtain ⟨c, hc⟩ := mem_spanIn_singleton.1 hy
  obtain ⟨d, hd⟩ := mem_spanIn_singleton.1 hx'
  have hdc : (d : K) * c = 1 := by
    have hxx : x = (d : K) * c * x := by rw [mul_assoc, hc, hd]
    have h2 : ((d : K) * c - 1) * x = 0 := by rw [sub_mul, one_mul, ← hxx, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 hx
  have hc0 : (c : K) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdc
    exact zero_ne_one hdc
  refine ⟨c, ⟨c.2, hc0, ?_⟩, hc.symm⟩
  have hinv : (c : K)⁻¹ = d := (eq_inv_of_mul_eq_one_left hdc).symm
  rw [hinv]
  exact d.2

theorem mem_of_pow_mem [FaithfulSMul k K] {R : Subalgebra k K} (hR : IsNormal R) {n : ℕ} (hn : 0 < n) {x : K}
    (h : x ^ n ∈ R) : x ∈ R := by
  refine hR x ⟨Polynomial.X ^ n - Polynomial.C (⟨x ^ n, h⟩ : R), Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp

theorem isLocalSubalgebra_isNormal_isChartPoint_of_mem [FaithfulSMul k K] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R ∧ IsNormal R ∧ IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hv.pt hW hR
  obtain ⟨h1, h2, -⟩ := hb.pt ⟨A, hA, hRA⟩
  exact ⟨h1, h2, ⟨A, hA, hRA⟩⟩

theorem eq_of_dominates [FaithfulSMul k K] (hv : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R R' : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (hl : IsLocalSubalgebra R') (hd : Dominates R' R) : R = R' :=
  hv.dom_eq hW hR hR' hl hd (dominates_refl R')

theorem normalizedBlowup_liesOver {W : PointSpace k K} {J : IdealSheaf k K} : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup W J) W := by
  rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
  exact ⟨R, hR, hd⟩

theorem liesOver_trans {W₁ W₂ W₃ : PointSpace k K} (h1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W₁ W₂) (h2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W₂ W₃) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W₁ W₃ := by
  intro R hR
  obtain ⟨R', hR', hd⟩ := h1 R hR
  obtain ⟨R'', hR'', hd'⟩ := h2 R' hR'
  exact ⟨R'', hR'', dominates_trans hd hd'⟩

theorem mem_boundaryMonoid_of_le {πp πc : IdealSheaf k K} {R Rc : Subalgebra k K} (hle : Rc ≤ R)
    (hπ : πp R ⊆ spanIn R (πc Rc)) {x : K} (hx : x ∈ boundaryMonoid πc Rc) : x ∈ boundaryMonoid πp R := by
  obtain ⟨hxR, hx0, hrad⟩ := hx
  refine ⟨hle hxR, hx0, hπ.trans ?_⟩
  have h1 : πc Rc ⊆ radicalIn R {x} := hrad.trans (NumeratorDenominatorIdeals.radicalIn_mono hle)
  exact CubeExtension.spanIn_subset_radicalIn h1

theorem isMonomialIdealAt_pullback [FaithfulSMul k K] (hI : IdealSheafProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {J πp πc : IdealSheaf k K}
    {R Rc : Subalgebra k K} (hRc : Rc ∈ W) (hl : IsLocalSubalgebra R) (hd : Dominates R Rc) (hJ : IsMonomialIdealAt πc J Rc)
    (hπ : πp R ⊆ spanIn R (πc Rc)) : IsMonomialIdealAt πp (pullback W J) R := by
  have e : pullback W J R = spanIn R (J Rc ∩ boundaryMonoid πc Rc) := by
    rw [hI.pull_at hW hRc hl hd]
    conv_lhs => rw [hJ]
    exact spanIn_spanIn_of_le hd.1 _
  unfold IsMonomialIdealAt
  apply Set.Subset.antisymm
  · rw [e]
    refine spanIn_mono (fun x hx => ⟨?_, mem_boundaryMonoid_of_le hd.1 hπ hx.2⟩)
    exact subset_spanIn hx
  · conv_rhs => rw [e]
    refine spanIn_subset_of_subset_spanIn (fun x hx => ?_)
    have hx1 := hx.1
    rw [e] at hx1
    exact hx1

theorem normalizedBlowup_pullback_liesOver [FaithfulSMul k K] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupCalculus k) {W W' : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hJ : IsCoherentIdeal W J)
    (hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W' W) : IsCoherentIdeal W' (pullback W J) ∧ IsNormalVariety (normalizedBlowup W' (pullback W J)) ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup W' (pullback W J)) (normalizedBlowup W J) := by
  have hJ' : IsCoherentIdeal W' (pullback W J) := (hI.pull_idl hW (NumeratorDenominatorIdeals.isOpenSubspace_self hv hW') hov hJ).1
  obtain ⟨hvar, -, hpr, -⟩ := hN.var hW' hJ'
  refine ⟨hJ', hvar, ?_⟩
  have hov2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup W' (pullback W J)) W := liesOver_trans normalizedBlowup_liesOver hov
  refine (hN2.over_iff hW hJ (fun R hR => (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hvar hR).2.2) hov2).1 (fun R hR => ?_)
  obtain ⟨R', hR', hd⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup W' (pullback W J)) W') R hR
  obtain ⟨g, hg⟩ := hpr R hR
  exact ⟨g, (hI.pull_pull hW hW' hov (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hvar hR).1 ⟨R', hR', hd⟩).symm.trans hg⟩

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm

import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Patching.NormalizationLocalization
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
namespace Desingularization.SemistableReduction.Cubes.LogBlowupPoint
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates S R) {b : K} (hb : b ∈ R) (hu : Desingularization.LogRegularModels.IsUnitIn S b) : Desingularization.LogRegularModels.IsUnitIn R b := by
  by_contra h; exact (hd.2 ⟨hb, h⟩).2 hu

theorem monomials_subset_of_dominates {π : Desingularization.LogRegularModels.IdealSheaf k K} {x y : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates x y) (hπ : π x ⊆ Desingularization.LogRegularModels.spanIn x (π y)) :
    Desingularization.LogRegularModels.monomials π y ⊆ Desingularization.LogRegularModels.monomials π x := by
  rintro m ⟨hm, hm0, hr⟩
  refine ⟨hd.1 hm, hm0, fun f hf => spanIn_subset_radical ?_ (hπ hf)⟩
  exact fun g hg => radical_subset_of_le hd.1 _ (hr hg)

variable (L : LocalAlgebraInputs k)
include L

theorem eq_of_mem_spec_of_dominates {R S : Subalgebra k K} (hs : S ∈ Desingularization.LogRegularModels.spec R) (hd : Desingularization.LogRegularModels.Dominates S R) : S = R := by
  have h := (L.base.spec_iff.1 hs).2
  refine le_antisymm (fun z hz => ?_) hd.1
  obtain ⟨a, ha, b, hb, u, rfl⟩ := h.2 z hz
  have u' := isUnitIn_of_dominates hd hb u
  rw [div_eq_mul_inv]; exact mul_mem ha u'.2.2

theorem isLogBlowupPoint_refl {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) : IsLogBlowupPoint π R R := by
  obtain ⟨h1, h2, -⟩ := L.base.pt hR
  refine ⟨⟨le_rfl, subset_rfl⟩, ∅, Set.finite_empty, by simp, ?_⟩
  rw [Set.union_empty, Algebra.adjoin_eq, normalization_eq_self L.base h2]
  exact L.base.self h1

theorem isPoint_of_mem_normalizedBlowup {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup X J) :
    IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := L.var.pt (L.normalizedBlowupChartDescription.var hX hJ).1 hR
  exact ⟨A, hA, hRA⟩

theorem dominates_of_mem_normalizedBlowup {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R'} (hR : R ∈ X)
    (hc : w.HasCenter R) (hc' : w.HasCenter R') (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup X J) : Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R1, h1, -, -, -, -, -, -, hd⟩ := hR'
  obtain rfl := L.valuation_point.cen_uniq hX h1 hR (hasCenter_of_dominates hc' hd) hc
  exact hd

theorem isLogBlowupPoint_of_dominates {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' W : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}
    {y y' x x' : Subalgebra k K} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s') (hW : F.IsAdmissibleIdeal F.X W)
    (hw : w ∈ F.tube F.X) (cy : IsCenterOnNormalizedBlowup F s w y) (cy' : IsCenterOnNormalizedBlowup F s' w y') (cx : IsCenterOnNormalizedBlowup F W w x) (cx' : IsCenterOnNormalizedBlowup F (mulIdeal W s') w x')
    (hLogBlowupPoint : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) y y') (hxy : Desingularization.LogRegularModels.Dominates x y) : IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) x x' := by
  have hX := F.var
  have hB := L.base
  have m1 := (L.nbl2.mul hX hW.1 hs'.1).1
  have m2 := (L.nbl2.mul hX hs'.1 hW.1)
  have hx'1 : x' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X W) (Desingularization.LogRegularModels.pullback F.X s') := m1 ▸ cx'.1
  have hx'2 : x' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X s') (Desingularization.LogRegularModels.pullback F.X W) := by rw [← m2.1, m2.2]; exact cx'.1
  have vW := (L.normalizedBlowupChartDescription.var hX hW.1)
  have vs' := (L.normalizedBlowupChartDescription.var hX hs'.1)
  have dx'x : Desingularization.LogRegularModels.Dominates x' x := dominates_of_mem_normalizedBlowup L vW.1 cx.1 cx.2 cx'.2 hx'1
  have dx'y' : Desingularization.LogRegularModels.Dominates x' y' := dominates_of_mem_normalizedBlowup L vs'.1 cy'.1 cy'.2 cx'.2 hx'2
  have ptx' : IsPoint x' := isPoint_of_mem_normalizedBlowup L hX (L.idls.ops hW.1 hs'.1).1 cx'.1
  have ptx : IsPoint x := isPoint_of_mem_normalizedBlowup L hX hW.1 cx.1
  have pty' : IsPoint y' := isPoint_of_mem_normalizedBlowup L hX hs'.1 cy'.1
  obtain ⟨lx', nx', -⟩ := hB.pt ptx'
  obtain ⟨lx, -⟩ := hB.pt ptx
  obtain ⟨ly', -⟩ := hB.pt pty'
  obtain ⟨dy'y, E, hEf, hEm, hy'E⟩ := hLogBlowupPoint
  obtain ⟨y0, hy0, -, -, -, -, -, -, dyy0⟩ := cy.1
  have dxy0 := dominates_trans hxy dyy0
  have dy'y0 := dominates_trans dy'y dyy0
  have hmono : Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) y ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) x := by
    refine monomials_subset_of_dominates hxy ?_
    rw [L.idls.pull_at hX hy0 lx dxy0]
    refine Submodule.span_mono (fun f hf => ?_)
    exact Submodule.subset_span ⟨y0, hy0, dyy0, hf⟩
  set By := Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((y : Set K) ∪ E)) with hBy
  set B := Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((x : Set K) ∪ E)) with hBdef
  have hyl := (hB.spec_iff.1 hy'E).2
  have hEy' : E ⊆ y' := fun e he => hyl.1 (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
  have hBx' : B ≤ x' := by
    refine normalization_le hB (Algebra.adjoin_le ?_) nx'
    rintro z (hz | hz)
    · exact dx'x.1 hz
    · exact dx'y'.1 (hEy' hz)
  obtain ⟨Lp, ⟨hLs, hLd⟩, -⟩ := hB.centre lx' hBx'
  obtain ⟨lL, hLoc⟩ := hB.spec_iff.1 hLs
  have nL : IsNormal Lp := isNormal_of_isLocalizationOf hB L.icl hLoc (isNormal_normalization hB _)
  have hxB : x ≤ B := fun z hz => le_normalization _ (Algebra.subset_adjoin (Or.inl hz))
  have hxL : x ≤ Lp := hxB.trans hLoc.1
  have hByB : By ≤ B := normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _ hxy.1))
  have hy'L : y' ≤ Lp := by
    intro z hz
    obtain ⟨a, ha, b, hb, u, rfl⟩ := hyl.2 z hz
    have u' := isUnitIn_of_dominates hLd (hLoc.1 (hByB hb)) (isUnitIn_of_le dx'y'.1 u)
    rw [div_eq_mul_inv]; exact mul_mem (hLoc.1 (hByB ha)) u'.2.2
  obtain ⟨R1, hR1, j0, hj0, hj00, A, hA, hx'A, hd1⟩ := hx'2
  obtain rfl : R1 = y' := L.valuation_point.cen_uniq vs'.1 hR1 cy'.1 (hasCenter_of_dominates cx'.2 hd1) cy'.2
  obtain ⟨g, hg⟩ := vW.2.2.1 x cx.1
  have hpx : Desingularization.LogRegularModels.pullback F.X W x = Desingularization.LogRegularModels.spanIn x (W y0) := L.idls.pull_at hX hy0 lx dxy0
  have hpy : Desingularization.LogRegularModels.pullback F.X W R1 = Desingularization.LogRegularModels.spanIn R1 (W y0) := L.idls.pull_at hX hy0 ly' dy'y0
  have hWg : ∀ f ∈ W y0, ∃ r ∈ x, f = r * g := fun f hf =>
    mem_spanIn_singleton_iff.1 (hg ▸ hpx ▸ subset_spanIn x _ hf)
  have hC : ∀ f ∈ Desingularization.LogRegularModels.spanIn R1 (W y0), f / g ∈ Lp := by
    intro f hf
    change f ∈ Submodule.span R1 (W y0) at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨r, hr, rfl⟩ := hWg f hf
      by_cases h0 : g = 0
      · rw [h0, mul_zero, zero_div]; exact zero_mem _
      · rw [mul_div_cancel_right₀ _ h0]; exact hxL hr
    | zero => rw [zero_div]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
    | smul r a _ ha =>
      show (r : K) * a / g ∈ Lp
      rw [mul_div_assoc]; exact mul_mem (hy'L r.2) ha
  have hg0 : g ≠ 0 := by
    intro h0
    apply hj00
    have : Submodule.span R1 (W y0) = ⊥ := by
      rw [Submodule.span_eq_bot]
      intro f hf
      obtain ⟨r, -, rfl⟩ := hWg f hf
      rw [h0, mul_zero]
    have hj : j0 ∈ Submodule.span R1 (W y0) := by
      have := hj0; rw [hpy] at this; exact this
    rw [this] at hj
    exact hj
  have hAx' : A ≤ x' := (hB.spec_iff.1 (hA ▸ hx'A)).2.1
  have hjx' : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X W R1, f / j0 ∈ x' := fun f hf =>
    hAx' (hA ▸ le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hgj : g ∈ Desingularization.LogRegularModels.spanIn x' {j0} := by
    have h1 : g ∈ Desingularization.LogRegularModels.spanIn x (W y0) := hpx ▸ hg ▸ subset_spanIn x {g} rfl
    have h2 := spanIn_subset_of_le dx'x.1 _ h1
    refine Submodule.span_le.2 (fun f hf => ?_) h2
    refine mem_spanIn_singleton_iff.2 ⟨f / j0, hjx' f (hpy ▸ subset_spanIn R1 _ hf), ?_⟩
    rw [div_mul_cancel₀ _ hj00]
  obtain ⟨u, hu, hgu⟩ := mem_spanIn_singleton_iff.1 hgj
  have hcL : j0 / g ∈ Lp := hC j0 (hpy ▸ hj0)
  have hcU : Desingularization.LogRegularModels.IsUnitIn x' (j0 / g) := by
    refine ⟨hLd.1 hcL, div_ne_zero hj00 hg0, ?_⟩
    rw [inv_div, hgu, mul_div_cancel_right₀ _ hj00]; exact hu
  have hcU' := isUnitIn_of_dominates hLd hcL hcU
  have hAL : A ≤ Lp := by
    rw [hA]
    refine normalization_le hB (Algebra.adjoin_le ?_) nL
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hy'L hz
    · have : f / j0 = (f / g) * (j0 / g)⁻¹ := by field_simp
      show f / j0 ∈ Lp
      rw [this]
      exact mul_mem (hC f (hpy ▸ hf)) hcU'.2.2
  have hx'L : x' ∈ Desingularization.LogRegularModels.spec Lp := hB.mid (hA ▸ hx'A) hAL hLd.1
  have e := eq_of_mem_spec_of_dominates L hx'L hLd
  refine ⟨dx'x, E, hEf, fun e he => ?_, e ▸ hLs⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hEm e he
  exact ⟨a, hmono ha, b, hmono hb, rfl⟩

end Desingularization.SemistableReduction.Cubes.LogBlowupPoint

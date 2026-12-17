import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coeff_eq_zero_of_ne_zero {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hwt : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0)
    {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ R) (n : Fin r → ℤ) (hn : n ≠ 0) : f.coeff n = 0 := by
  by_contra hne
  have h1 := hgr f hf n
  have hhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single n (f.coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n := by
    intro m hm
    rw [coeff_single] at hm
    exact Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp (Finsupp.support_single_subset hm))
  have hne' : (single n (f.coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := by
    rw [Ne, single_eq_zero]; exact hne
  exact hn (funext fun D => hwt _ h1 n hhom hne' D (Finset.notMem_empty D))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hwt : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0)
    {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ R) : f = single 0 (f.coeff 0) := by
  ext m
  rw [coeff_single]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coeff_eq_zero_of_ne_zero hgr hwt hf m hm]

end

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

section

variable (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
  (hZ : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) =
    (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A)))
  (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N.chart)
  (hwt : ∀ f ∈ N.chart, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ≠ 0 →
    ∀ D ∉ (∅ : Finset (Fin r)), lam D = 0)

include hZ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.single_mem_chart (x : N.constants) : (single 0 (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N.chart := by
  have h : (single 0 (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set _) := by
    rw [hZ]; exact ⟨x, x.2, rfl⟩
  have h' : (single 0 (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N.chart ⊓ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r := h
  exact (Algebra.mem_inf.mp h').1

include hZ hgr hwt in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coeff_zero_mem_constants {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hf : f ∈ N.chart) : f.coeff 0 ∈ N.constants := by
  set c := f.coeff 0 with hcdef
  have hfc : f = single 0 c := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero hgr hwt hf
  have hw : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r := by rw [hfc]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _
  have h1 : f ∈ N.chart ⊓ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A) r := Algebra.mem_inf.mpr ⟨hf, hw⟩
  have h2 : f ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := h1
  rw [hZ] at h2
  refine h2.elim fun x hx => ?_
  have h3 : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 c := by rw [← hfc]; exact hx.2
  have h4 := congrArg (fun g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => g.coeff 0) h3
  simp only [coeff_single, Finsupp.single_eq_same] at h4
  rw [← h4]; exact hx.1

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv : N.constants ≃+* N.chart where
  toFun x := ⟨single 0 (x : FractionRing A), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.single_mem_chart N hZ x⟩
  invFun f := ⟨(f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff 0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coeff_zero_mem_constants N hZ hgr hwt f.2⟩
  left_inv x := by
    apply Subtype.ext
    simp [coeff_single]
  right_inv f := by
    apply Subtype.ext
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero hgr hwt f.2).symm
  map_mul' x y := by
    apply Subtype.ext
    simp [single_mul_single]
  map_add' x y := by
    apply Subtype.ext
    simp [single_add]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coe_constantsEquiv (x : N.constants) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hgr hwt x : N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (x : FractionRing A) :=
  rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantContraction_eq_comap (J : Ideal N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N J = J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hgr hwt) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction
  have : {x : N.constants | ∃ h : single 0 (x : FractionRing A) ∈ N.chart, (⟨_, h⟩ : N.chart) ∈ J} =
      (J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hgr hwt) : Set N.constants) := by
    ext x
    constructor
    · intro hx
      refine hx.elim fun h hJ => ?_
      exact hJ
    · intro hx
      exact ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.single_mem_chart N hZ x, hx⟩
  rw [this, Ideal.span_eq]

include hgr hwt in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.isHomogeneousIdeal_of_weight_zero (P : Ideal N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal N.chart P := by
  intro f hf n h
  by_cases hn : n = 0
  · subst hn
    have : (⟨_, h⟩ : N.chart) = f := Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero hgr hwt f.2).symm
    rw [this]; exact hf
  · have hc : (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff n = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coeff_eq_zero_of_ne_zero hgr hwt f.2 n hn
    have : (⟨_, h⟩ : N.chart) = 0 := by
      apply Subtype.ext
      show single n ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff n) = 0
      rw [hc, single_eq_zero]
    rw [this]; exact P.zero_mem

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv

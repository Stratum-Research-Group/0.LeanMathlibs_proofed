import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace PrincipalIdealNorms
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isChartPoint_of_isNormalVariety {X : PointSpace k K} (hX : IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsChartPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hX
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem mem_point_of_eq_top (w : LocalSeminorm k K) (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; trivial

theorem toFun_pos_of_point_eq_top (w : LocalSeminorm k K) (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  refine lt_of_le_of_ne (w.nonneg x) (Ne.symm ?_)
  intro h
  exact (w.supp x (mem_point_of_eq_top w hw x)).1 h ⟨mem_point_of_eq_top w hw x, hx, mem_point_of_eq_top w hw _⟩

theorem toFun_div_of_point_eq_top (w : LocalSeminorm k K) (hw : w.R = ⊤) (x : K) {y : K} (hy : y ≠ 0) :
    w.v (x / y) = w.v x / w.v y := by
  have h1 : w.v y * w.v y⁻¹ = 1 := by
    rw [← w.mul _ (mem_point_of_eq_top w hw _) _ (mem_point_of_eq_top w hw _), mul_inv_cancel₀ hy, w.one]
  rw [div_eq_mul_inv, w.mul _ (mem_point_of_eq_top w hw _) _ (mem_point_of_eq_top w hw _), div_eq_mul_inv,
    eq_inv_of_mul_eq_one_right h1]

theorem biSup_le_of_nonneg (T : Finset K) (a : K → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ f ∈ T, a f ≤ c) :
    (⨆ f ∈ T, a f) ≤ c :=
  Real.iSup_le (fun f => Real.iSup_le (fun hf => h f hf) hc) hc

theorem le_biSup_of_nonneg (T : Finset K) (a : K → ℝ) (ha : ∀ x, 0 ≤ a x) {f : K} (hf : f ∈ T) :
    a f ≤ ⨆ f ∈ T, a f := by
  have hb : BddAbove (Set.range fun f => ⨆ (_ : f ∈ T), a f) := by
    refine ⟨∑ x ∈ T, a x, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Real.iSup_le (fun hx => Finset.single_le_sum (fun i _ => ha i) hx)
      (Finset.sum_nonneg fun i _ => ha i)
  refine le_trans ?_ (le_ciSup hb f)
  exact le_ciSup (f := fun (_ : f ∈ T) => a f) ⟨a f, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hf

end PrincipalIdealNorms

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalIdealNorms in
theorem spanEqOfSupNormEq_of_valuativeCriterion (k : Type u) [CommRing k] (hV : ValuativeCriterion (k := k)) : SpanEqOfSupNormEq k := by
  intro K _ _ _ X R hX hR T g _hT _hg hg0 hsup
  have hP : IsChartPoint R := isChartPoint_of_isNormalVariety hX hR
  have hdiv : ∀ f ∈ T, f / g ∈ R := by
    intro f hf
    refine (hV.mem hP).2 (fun w hw hc => ?_)
    rw [toFun_div_of_point_eq_top w hw f hg0, div_le_one (toFun_pos_of_point_eq_top w hw hg0), ← hsup w hw hc]
    exact le_biSup_of_nonneg T w.v w.nonneg hf
  obtain ⟨w, hw, hc⟩ := hV.ex hP
  have hex : ∃ f ∈ T, IsUnitIn R (f / g) := by
    by_contra hne
    push Not at hne
    have hlt : ∀ f ∈ T, w.v f < w.v g := by
      intro f hf
      have h1 : w.v (f / g) < 1 := ((hc.2 _ (hdiv f hf)).2).2 (hne f hf)
      rwa [toFun_div_of_point_eq_top w hw f hg0, div_lt_one (toFun_pos_of_point_eq_top w hw hg0)] at h1
    have hle : (⨆ f ∈ T, w.v f) < w.v g := by
      rcases T.eq_empty_or_nonempty with hTe | hTn
      · refine lt_of_le_of_lt (biSup_le_of_nonneg T _ 0 le_rfl ?_) (toFun_pos_of_point_eq_top w hw hg0)
        intro f hf
        simp [hTe] at hf
      · obtain ⟨f0, hf0, hmax⟩ := T.exists_max_image w.v hTn
        exact lt_of_le_of_lt (biSup_le_of_nonneg T _ _ (w.nonneg f0) hmax) (hlt f0 hf0)
    exact absurd (hsup w hw hc) (ne_of_lt hle)
  obtain ⟨f, hfT, hu⟩ := hex
  have hf0 : f ≠ 0 := fun h => hu.2.1 (by rw [h, zero_div])
  have hspan : Submodule.span R (T : Set K) = Submodule.span R {g} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨x / g, hdiv x hx⟩, by show x / g * g = x; exact div_mul_cancel₀ x hg0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hm := Submodule.smul_mem (Submodule.span R (T : Set K)) (⟨(f / g)⁻¹, hu.2.2⟩ : R)
        (Submodule.subset_span (R := R) (show f ∈ (T : Set K) from hfT))
      convert hm using 1
      show g = (f / g)⁻¹ * f
      rw [inv_div, div_mul_cancel₀ g hf0]
  exact ⟨congrArg (fun S : Submodule R K => (S : Set K)) hspan, f, hfT, f / g, hu.1, hu,
    (div_mul_cancel₀ f hg0).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

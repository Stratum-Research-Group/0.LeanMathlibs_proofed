import Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing.CommonCharts
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.DescendedIdeals
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties Desingularization.FunctorialResolution.FormalTubes

variable {k Kf : Type u} [Field k] [Field Kf] [Algebra k Kf]

private theorem span_val_map_eq {S : Subalgebra k Kf} {D : Type u} [CommRing D] {F : Type*} [FunLike F D S]
    [RingHomClass F D S] (g : F) (I : Ideal D) :
    Submodule.span S (Subtype.val '' ((I.map g : Ideal S) : Set S)) =
      Submodule.span S ((fun w => (g w : Kf)) '' (I : Set D)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Ideal.span (g '' (I : Set D)) := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      have := Submodule.add_mem _ hy hz
      simpa using this
    | smul a y _ hy =>
      have e : ((a • y : S) : Kf) = a • (y : Kf) := by
        rfl
      rw [e]
      exact Submodule.smul_mem _ a hy
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨g w, Ideal.mem_map_of_mem g hw, rfl⟩

private theorem integralClosureIdeal_congr_span {S : Subalgebra k Kf} {X Y : Set Kf}
    (h : Submodule.span S X = Submodule.span S Y) :
    _root_.Desingularization.LogRegularModels.integralClosureIdeal S X = _root_.Desingularization.LogRegularModels.integralClosureIdeal S Y := by
  unfold _root_.Desingularization.LogRegularModels.integralClosureIdeal
  rw [h]

private theorem affineChart_facts {P : Subalgebra k Kf} (hP : _root_.Desingularization.LogRegularModels.IsAffineChart P) :
    IsNoetherianRing P ∧ IsIntegrallyClosed P ∧ Algebra.FiniteType k P := by
  obtain ⟨hfg, hfrac, hnorm⟩ := hP
  have hft : Algebra.FiniteType k P := (Subalgebra.fg_iff_finiteType P).mp hfg
  have hfr : IsFractionRing P Kf := by
    refine IsFractionRing.of_field P Kf (fun z => ?_)
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨Algebra.FiniteType.isNoetherianRing k P, ?_, hft⟩
  exact (isIntegrallyClosed_iff Kf).mpr (fun {x} hx => ⟨⟨x, hnorm x hx⟩, rfl⟩)

theorem valuation_subalgebras_agree (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {P : Subalgebra k Kf} (hP : Desingularization.LogRegularModels.IsAffineChart P) {T : P} (hT0 : T ≠ 0)
    {D1 D2 : Type u} [CommRing D1] [Algebra k D1] [CommRing D2] [Algebra k D2]
    (g1 : D1 →ₐ[k] P) (g2 : D2 →ₐ[k] P) {T1 : D1} {T2 : D2} (hT1 : g1 T1 = T) (hT2 : g2 T2 = T)
    (I1 : Ideal D1) (I2 : Ideal D2) (n : ℕ) (hI1 : T1 ^ n ∈ I1) (hI2 : T2 ^ n ∈ I2)
    (hpt : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ yP : HahnArc k κ P T,
      supNorm (SmoothCoverDescent.pointComp g1 hT1 yP) (I1 : Set D1) ≤ supNorm (SmoothCoverDescent.pointComp g2 hT2 yP) (I2 : Set D2)) :
    (fun w => (g1 w : Kf)) '' (I1 : Set D1) ⊆ _root_.Desingularization.LogRegularModels.integralClosureIdeal P ((fun w => (g2 w : Kf)) '' (I2 : Set D2)) := by
  obtain ⟨hnoeth, hic, hft⟩ := affineChart_facts hP
  have hTn1 : T ^ n ∈ I1.map g1 := by
    rw [← hT1, ← map_pow]; exact Ideal.mem_map_of_mem g1 hI1
  have hTn2 : T ^ n ∈ I2.map g2 := by
    rw [← hT2, ← map_pow]; exact Ideal.mem_map_of_mem g2 hI2
  have hcrit := (valuative_criterion_integralClosure k P T (I1.map g1) (I2.map g2) hnoeth hic hft
    (mem_nonZeroDivisors_of_ne_zero hT0) ⟨n, hTn1⟩ ⟨n, hTn2⟩).mp (by
      intro κ _ _ hκ y
      rw [SmoothCoverDescent.pointNorm_map g1 hT1 y I1, SmoothCoverDescent.pointNorm_map g2 hT2 y I2]
      exact hpt κ hκ y)
  rintro _ ⟨w, hw, rfl⟩
  have hmem := (mem_integralClosure_image_iff P _ _).mpr (hcrit (Ideal.mem_map_of_mem g1 hw))
  rw [integralClosureIdeal_congr_span (span_val_map_eq g2 I2)] at hmem
  exact hmem

private theorem mem_of_mem_integralClosureIdeal {S : Subalgebra k Kf}
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal S) {X : Set Kf}
    (hX : X ⊆ (S : Set Kf)) {f : Kf} (hf : f ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal S X) : f ∈ S := by
  obtain ⟨n, c, hn, hc, heq⟩ := hf
  have hle : Submodule.span S X ≤ 1 := by
    rw [Submodule.span_le]
    intro y hy
    exact Submodule.mem_one.mpr ⟨⟨y, hX hy⟩, rfl⟩
  have hc1 : ∀ i, ∃ d : S, algebraMap S Kf d = c i := fun i => by
    have h1 := (Right.pow_le_one_of_le hle (n := i)) (hc i)
    exact Submodule.mem_one.mp h1
  choose d hd using hc1
  apply hN
  refine ⟨Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (d (n - i)) * Polynomial.X ^ i, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    rw [← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.mp hi)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hd]
    exact heq

theorem integralClosure_subset_span_of_integrallyClosed (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {C : Subalgebra k Kf} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal C) {D : Type u} [CommRing D] (g : D →+* C)
    (hg : Function.Bijective g) (I : Ideal D) (hI : Desingularization.FunctorialResolution.Ingredients.integralClosureSet I = (I : Set D)) :
    _root_.Desingularization.LogRegularModels.integralClosureIdeal C ((fun w => (g w : Kf)) '' (I : Set D)) ⊆ _root_.Desingularization.LogRegularModels.spanIn C ((fun w => (g w : Kf)) '' (I : Set D)) := by
  have hspan := span_val_map_eq g I
  intro f hf
  rw [← integralClosureIdeal_congr_span hspan] at hf
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [← hspan]
  have hfC : f ∈ C := mem_of_mem_integralClosureIdeal hN (by rintro _ ⟨x, -, rfl⟩; exact x.2) hf
  obtain ⟨x, rfl⟩ : ∃ x : C, (x : Kf) = f := ⟨⟨f, hfC⟩, rfl⟩
  have hx := (mem_integralClosure_image_iff C _ x).mp hf
  let e := RingEquiv.ofBijective g hg
  have he : (e : D →+* C) = g := RingHom.ext fun _ => rfl
  rw [← he] at hx
  have hy := SmoothCoverDescent.mem_integralClosureIdeal_iff I _ |>.mp (mem_integralClosureIdeal_symm e I hx)
  rw [hI] at hy
  have hxJ : x ∈ I.map g := by
    rw [← e.apply_symm_apply x]
    exact Ideal.mem_map_of_mem g hy
  exact Submodule.subset_span ⟨x, hxJ, rfl⟩

end Desingularization.FunctorialResolution.JetTubes.IntegralClosureGluing

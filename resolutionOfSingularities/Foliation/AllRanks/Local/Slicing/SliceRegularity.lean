import Foliation.AllRanks.Local.Slicing.SliceExistence
import ResolutionCharZero.ForMathlib.RegularLocalRing

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section RSP

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

theorem not_mem_maximalIdeal_sq_of_regular_system {ι : Type*} [Fintype ι] (g : ι → R) (hspan : Ideal.span (Set.range g) = maximalIdeal R)
    (hcard : ((Fintype.card ι : ℕ∞) : WithBot ℕ∞) = ringKrullDim R) (i : ι) : g i ∉ maximalIdeal R ^ 2 := by
  have hg : ∀ j, g j ∈ maximalIdeal R := fun j => by rw [← hspan]; exact Ideal.subset_span ⟨j, rfl⟩
  apply IsRegularLocalRing.notMem_maximalIdeal_sq g hg
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · have key : Submodule.span R {y : maximalIdeal R | ∃ j, (y : R) = g j} = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ -
      have hsm : ∀ x (hx : x ∈ Submodule.span R (Set.range g)), ∀ h : x ∈ maximalIdeal R,
          (⟨x, h⟩ : maximalIdeal R) ∈ Submodule.span R {y : maximalIdeal R | ∃ j, (y : R) = g j} := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          intro h; exact Submodule.subset_span ⟨j, rfl⟩
        | zero => intro h; exact Submodule.zero_mem _
        | add x y hx hy ihx ihy =>
          intro h
          have hx' : x ∈ maximalIdeal R := by rw [← hspan]; exact hx
          have hy' : y ∈ maximalIdeal R := by rw [← hspan]; exact hy
          have e : (⟨x + y, h⟩ : maximalIdeal R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
          rw [e]; exact Submodule.add_mem _ (ihx hx') (ihy hy')
        | smul a x hx ih =>
          intro h
          have hx' : x ∈ maximalIdeal R := by rw [← hspan]; exact hx
          have e : (⟨a • x, h⟩ : maximalIdeal R) = a • ⟨x, hx'⟩ := rfl
          rw [e]; exact Submodule.smul_mem _ _ (ih hx')
      have hy2 : y ∈ Submodule.span R (Set.range g) := by rw [← hspan] at hy; exact hy
      exact hsm y hy2 hy
    have htop := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (R := R)).2 key
    rw [← htop]
    apply Submodule.span_mono
    rintro _ ⟨y, ⟨j, hj⟩, rfl⟩
    exact ⟨j, congrArg _ (Subtype.ext hj.symm)⟩
  · have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [← hcard] at h1
    exact_mod_cast h1.symm

end RSP

section Reg

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem ut_ne_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.sliceElement ≠ 0 := fun h => by
  have := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem exists_eq_ut_mul_of_sliceMapExtendByZero_eq_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {o : E} (ho : o ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    (h0 : P.sliceMapExtendByZero jH o = 0) : ∃ w ∈ scaledBoundaryNormalization P.chart P.boundaryScale, o = P.sliceElement * w := by
  obtain ⟨w, hwR, hw⟩ := (sliceMapExtendByZero_eq_zero_iff_ut_dvd P jH hj (scaledBoundaryNormalization_le_R P hP ho)).1 h0
  refine ⟨w, (hP.2.2.2.1.2.2.2.1 w).1 ⟨hwR, ?_⟩, hw⟩
  have e : w = o / P.sliceElement := by rw [hw]; field_simp [ut_ne_zero P hP]
  rw [e]
  exact div_mem ho.2 (ut_mem_scaledBoundaryNormalization P hP).2

noncomputable def sharpToSlice {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : scaledBoundaryNormalization P.chart P.boundaryScale →ₐ[k] P.sliceScaledNormalization jH :=
  (jH.comp (Subalgebra.inclusion (fun _ hz => scaledBoundaryNormalization_le_R P hP hz))).codRestrict (P.sliceScaledNormalization jH)
    (fun x => (mem_sliceScaledNormalization_iff P jH).2 ⟨_, x.2, rfl⟩)

theorem sharpToSlice_apply {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (x : scaledBoundaryNormalization P.chart P.boundaryScale) :
    ((sharpToSlice P jH hP x : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (x : E) := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH (scaledBoundaryNormalization_le_R P hP x.2)]; rfl

theorem sharpToSlice_surjective {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : Function.Surjective (sharpToSlice P jH hP) := by
  intro y
  obtain ⟨a, ha, hay⟩ := (mem_sliceScaledNormalization_iff P jH).1 y.2
  refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
  rw [sharpToSlice_apply, sliceMapExtendByZero_coe, hay]

theorem isRegularLocalRing_sliceScaledNormalization {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : IsRegularLocalRing (P.sliceScaledNormalization jH) := by
  obtain ⟨hreg, fb, hfb, e, nl, -, hspan, hcard⟩ := hP.2.2.2.2.2.2.2.2.2.1
  let g : Option (Fin P.chart.r ⊕ Fin D.numBoundary) ⊕ Fin e → scaledBoundaryNormalization P.chart P.boundaryScale := Sum.elim fb nl
  have hgspan : Ideal.span (Set.range g) = maximalIdeal (scaledBoundaryNormalization P.chart P.boundaryScale) := by
    rw [Set.Sum.elim_range]; exact hspan
  have hgcard : ((Fintype.card (Option (Fin P.chart.r ⊕ Fin D.numBoundary) ⊕ Fin e) : ℕ∞) : WithBot ℕ∞) =
      ringKrullDim (scaledBoundaryNormalization P.chart P.boundaryScale) := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hcard
  set ut' : scaledBoundaryNormalization P.chart P.boundaryScale := fb none with hut'
  have hut'E : (ut' : E) = P.sliceElement := hfb none
  have hsq : ut' ∉ maximalIdeal (scaledBoundaryNormalization P.chart P.boundaryScale) ^ 2 := not_mem_maximalIdeal_sq_of_regular_system g hgspan hgcard (Sum.inl none)
  have hm : ut' ∈ maximalIdeal (scaledBoundaryNormalization P.chart P.boundaryScale) := by rw [← hgspan]; exact Ideal.subset_span ⟨Sum.inl none, rfl⟩
  have hker : Ideal.span {ut'} = RingHom.ker (sharpToSlice P jH hP) := by
    ext x
    rw [Ideal.mem_span_singleton', RingHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      rw [sharpToSlice_apply, ZeroMemClass.coe_zero, MulMemClass.coe_mul,
        sliceMapExtendByZero_mul P jH (scaledBoundaryNormalization_le_R P hP a.2) (scaledBoundaryNormalization_le_R P hP ut'.2), hut'E,
        (sliceMapExtendByZero_eq_zero_iff_ut_dvd P jH hj (scaledBoundaryNormalization_le_R P hP (ut_mem_scaledBoundaryNormalization P hP))).2 ⟨1, P.chart.R.one_mem, (mul_one _).symm⟩, mul_zero]
    · intro h0
      have h0' : P.sliceMapExtendByZero jH (x : E) = 0 := by
        rw [← sharpToSlice_apply P jH hP, h0]; rfl
      obtain ⟨w, hw, hxw⟩ := exists_eq_ut_mul_of_sliceMapExtendByZero_eq_zero P jH hP hj x.2 h0'
      exact ⟨⟨w, hw⟩, Subtype.ext (by rw [MulMemClass.coe_mul, hut'E, hxw]; ring)⟩
  have hq := IsRegularLocalRing.quotient_span_singleton hm hsq
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective (sharpToSlice_surjective P jH hP)))

theorem mem_R_of_mem_A {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {a : E} (ha : a ∈ D.A) : a ∈ P.chart.R := hP.1.isOfRationalType.1.A_subset_R ⟨a, ha⟩

theorem mem_chartIntersectBase_of_mem_A {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {a : E} (ha : a ∈ D.A) : a ∈ chartIntersectBase P.chart :=
  hP.2.1.2.2.2.1 (hP.2.1.2.2.1 ⟨a, ha⟩)

theorem fg_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : (P.sliceField jH).FG := by
  classical
  obtain ⟨tA, htA⟩ := hP.1.satisfiesConditionsWithoutDensity.A_fg
  have hAadj : ∀ x ∈ Algebra.adjoin k (tA : Set E),
      P.sliceMapExtendByZero jH x ∈ Algebra.adjoin k (P.sliceMapExtendByZero jH '' (tA : Set E)) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [sliceMapExtendByZero_apply_of_mem_R P jH (P.chart.R.algebraMap_mem r)]
      have e : (⟨algebraMap k E r, P.chart.R.algebraMap_mem r⟩ : P.chart.R) = algebraMap k P.chart.R r := rfl
      rw [e, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add x y hx hy ihx ihy =>
      rw [sliceMapExtendByZero_add P jH (mem_R_of_mem_A P hP (by rw [← htA]; exact hx)) (mem_R_of_mem_A P hP (by rw [← htA]; exact hy))]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [sliceMapExtendByZero_mul P jH (mem_R_of_mem_A P hP (by rw [← htA]; exact hx)) (mem_R_of_mem_A P hP (by rw [← htA]; exact hy))]; exact mul_mem ihx ihy
  refine ⟨tA.image (P.sliceMapExtendByZero jH), le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have haA : a ∈ D.A := by rw [← htA]; exact Algebra.subset_adjoin ha
    exact sliceMapExtendByZero_mem_sliceField_of_mem_chartIntersectBase P jH (mem_chartIntersectBase_of_mem_A P hP haA)
  · show IntermediateField.adjoin k (P.sliceBaseRing jH : Set EH) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 hx
    obtain ⟨f, g, hg0, hfg, w, hw, b, hgw⟩ := hP.2.1.2.2.2.2.2.2.2 (a : E) ha
    have hS : ∀ y ∈ Algebra.adjoin k (P.sliceMapExtendByZero jH '' (tA : Set E)),
        y ∈ IntermediateField.adjoin k ((tA.image (P.sliceMapExtendByZero jH) : Finset EH) : Set EH) := by
      intro y hy
      rw [Finset.coe_image]
      exact IntermediateField.algebra_adjoin_le_adjoin k _ hy
    have hf := hS _ (hAadj _ (by rw [htA]; exact f.2))
    have hg := hS _ (hAadj _ (by rw [htA]; exact g.2))
    have hgR : (g : E) ∈ P.chart.R := mem_R_of_mem_A P hP g.2
    have hxp : ∀ j, P.sliceMapExtendByZero jH ((P.chart.monomialParam j : P.chart.R) : E) ≠ 0 := fun j h0 => zb_ne_zero P jH hP hj (.inl j) (by
      show P.sliceMapExtendByZero jH (P.boundaryScale (.inl j) * ((P.chart.monomialParam j : P.chart.R) : E)) = 0
      rw [sliceMapExtendByZero_mul P jH (hP.2.2.2.1.1 _) (P.chart.monomialParam j).2, h0, mul_zero])
    have hxm : P.chart.monomial b ∈ P.chart.R := prod_mem fun j _ => pow_mem (P.chart.monomialParam j).2 _
    have hjg : P.sliceMapExtendByZero jH (g : E) ≠ 0 := by
      rw [hgw, sliceMapExtendByZero_mul P jH w.2 hxm, sliceMapExtendByZero_coe]
      refine mul_ne_zero (hw.map jH).ne_zero ?_
      unfold RationalChart.monomial
      rw [sliceMapExtendByZero_prod P jH _ _ (fun j _ => pow_mem (P.chart.monomialParam j).2 _)]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [sliceMapExtendByZero_pow P jH (P.chart.monomialParam j).2]; exact pow_ne_zero _ (hxp j)
    have e : jH a = P.sliceMapExtendByZero jH f / P.sliceMapExtendByZero jH g := by
      rw [eq_div_iff hjg, ← sliceMapExtendByZero_coe, ← sliceMapExtendByZero_mul P jH a.2 hgR, hfg, div_mul_cancel₀ _ hg0]
    rw [e]; exact div_mem hf hg

end Reg

end Foliation.AllRanks.Local.Slicing

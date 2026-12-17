import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
open scoped Pointwise
universe u

namespace IntegralClosurePowers
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R' T := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span ht
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have := Submodule.smul_mem _ (⟨r, h r.2⟩ : R') ha
    rwa [Subalgebra.smul_def] at this ⊢

theorem isUnitIn_mono {R T : Subalgebra k K} (h : R ≤ T) {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : Desingularization.LogRegularModels.IsUnitIn T u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem isUnitIn_mul {T : Subalgebra k K} {u v : K} (hu : Desingularization.LogRegularModels.IsUnitIn T u) (hv : Desingularization.LogRegularModels.IsUnitIn T v) : Desingularization.LogRegularModels.IsUnitIn T (u * v) :=
  ⟨T.mul_mem hu.1 hv.1, mul_ne_zero hu.2.1 hv.2.1, by rw [mul_inv]; exact T.mul_mem hu.2.2 hv.2.2⟩

theorem exists_spanIn_mem_spec_adjoin_div_of_mem_spec (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {O R T : Subalgebra k K} {E : Set K} {j : K}
    (hR : R ∈ Desingularization.LogRegularModels.spec O) (hj : j ∈ Desingularization.LogRegularModels.spanIn R E) (hj0 : j ≠ 0)
    (hT : T ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' Desingularization.LogRegularModels.spanIn R E))) :
    ∃ j' ∈ Desingularization.LogRegularModels.spanIn O E, j' ≠ 0 ∧
      T ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j') '' Desingularization.LogRegularModels.spanIn O E)) := by
  obtain ⟨-, hOR⟩ := hB.spec_iff.1 hR
  obtain ⟨b, hbO, hbU, hbj⟩ := (hB.span_loc hOR).1 hj
  have hb0 : b ≠ 0 := hbU.2.1
  refine ⟨b * j, hbj, mul_ne_zero hb0 hj0, ?_⟩
  set C := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' Desingularization.LogRegularModels.spanIn R E) with hC
  set B := Algebra.adjoin k ((O : Set K) ∪ (fun f => f / (b * j)) '' Desingularization.LogRegularModels.spanIn O E) with hBd
  obtain ⟨hTloc, hCT, hTfrac⟩ := hB.spec_iff.1 hT
  have hRC : R ≤ C := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hOR' : O ≤ R := hOR.1
  have hOB : ∀ x ∈ O, x ∈ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBC : B ≤ C := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hRC (hOR' hx)
    · have hf' : f ∈ Desingularization.LogRegularModels.spanIn R E := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.spanIn_subset_of_le hOR' hf
      have h1 : f / j ∈ C := Algebra.subset_adjoin (Or.inr ⟨f, hf', rfl⟩)
      have h2 : b⁻¹ ∈ C := hRC hbU.2.2
      have he : f / (b * j) = f / j * b⁻¹ := by field_simp
      show f / (b * j) ∈ C
      rw [he]; exact C.mul_mem h1 h2
  have key : ∀ y ∈ C, ∃ u ∈ O, Desingularization.LogRegularModels.IsUnitIn R u ∧ u * y ∈ B := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨f, hf, rfl⟩
      · obtain ⟨a, ha, c, hc, hcU, rfl⟩ := hOR.2 x hx
        refine ⟨c, hc, hcU, ?_⟩
        have he : c * (a / c) = a := mul_div_cancel₀ a hcU.2.1
        rw [he]; exact hOB a ha
      · obtain ⟨u, huO, huU, huf⟩ := (hB.span_loc hOR).1 hf
        refine ⟨u, huO, huU, ?_⟩
        have he : u * (f / j) = (u * f) / (b * j) * b := by field_simp
        rw [he]
        exact B.mul_mem (Algebra.subset_adjoin (Or.inr ⟨u * f, huf, rfl⟩)) (hOB b hbO)
    | algebraMap r =>
      refine ⟨1, O.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, ?_⟩
      rw [one_mul]; exact B.algebraMap_mem r
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, huU, hux⟩ := hx
      obtain ⟨v, hv, hvU, hvy⟩ := hy
      refine ⟨u * v, O.mul_mem hu hv, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.isUnitIn_mul huU hvU, ?_⟩
      have he : u * v * (x + y) = v * (u * x) + u * (v * y) := by ring
      rw [he]
      exact B.add_mem (B.mul_mem (hOB v hv) hux) (B.mul_mem (hOB u hu) hvy)
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu, huU, hux⟩ := hx
      obtain ⟨v, hv, hvU, hvy⟩ := hy
      refine ⟨u * v, O.mul_mem hu hv, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.isUnitIn_mul huU hvU, ?_⟩
      have he : u * v * (x * y) = (u * x) * (v * y) := by ring
      rw [he]
      exact B.mul_mem hux hvy
  have hBaseLeTarget : R ≤ T := hRC.trans hCT
  refine hB.spec_iff.2 ⟨hTloc, hBC.trans hCT, ?_⟩
  intro x hx
  obtain ⟨a, ha, c, hc, hcU, rfl⟩ := hTfrac x hx
  obtain ⟨u, hu, huU, hua⟩ := key a ha
  obtain ⟨v, hv, hvU, hvc⟩ := key c hc
  refine ⟨(u * a) * v, B.mul_mem hua (hOB v hv), (v * c) * u, B.mul_mem hvc (hOB u hu),
    Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.isUnitIn_mul (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.isUnitIn_mul (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.isUnitIn_mono hBaseLeTarget hvU) hcU) (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.isUnitIn_mono hBaseLeTarget huU), ?_⟩
  have hu0 := huU.2.1
  have hv0 := hvU.2.1
  have hc0 := hcU.2.1
  field_simp

theorem span_spanIn_eq_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) :
    Submodule.span R (Desingularization.LogRegularModels.spanIn A X) = Submodule.span R X := by
  apply le_antisymm
  · rw [Submodule.span_le]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.spanIn_subset_of_le h
  · exact Submodule.span_mono Submodule.subset_span

theorem span_span_pow_eq_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) (n : ℕ) :
    Submodule.span R ((Submodule.span A X ^ n : Submodule A K) : Set K) = Submodule.span R X ^ n := by
  rw [Submodule.span_pow, Submodule.span_pow]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.span_spanIn_eq_of_le h _

theorem span_pow_subset_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) (n : ℕ) :
    ((Submodule.span A X ^ n : Submodule A K) : Set K) ⊆ ((Submodule.span R X ^ n : Submodule R K) : Set K) := by
  rw [Submodule.span_pow, Submodule.span_pow]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.spanIn_subset_of_le h

theorem mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) {O A R' : Subalgebra k K} {c S : Set K} {s d : ℕ}
    {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hOA : O ≤ A) (hR' : R' ∈ Desingularization.LogRegularModels.spec A) (hIdealEqSpan : I R' = Desingularization.LogRegularModels.spanIn R' c) (hJR : J R' = Desingularization.LogRegularModels.spanIn R' S) :
    Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal I s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d)) R' = Desingularization.LogRegularModels.spanIn R' (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d) := by
  obtain ⟨-, hAR⟩ := hB.spec_iff.1 hR'
  have hAR' : A ≤ R' := hAR.1
  have hOR : O ≤ R' := hOA.trans hAR'
  have hpow : Desingularization.SemistableReduction.BallPresentations.powIdeal I s R' = ((Submodule.span R' c ^ s : Submodule R' K) : Set K) := by
    show ((Submodule.span R' (I R') ^ s : Submodule R' K) : Set K) = _
    rw [hIdealEqSpan]
    show ((Submodule.span R' ((Submodule.span R' c : Submodule R' K) : Set K) ^ s : Submodule R' K) : Set K) = _
    rw [Submodule.span_eq]
  have hicl : Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d) R' = Desingularization.LogRegularModels.spanIn R' (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A S d) := by
    show Desingularization.LogRegularModels.integralClosureIdeal R' ((Submodule.span R' (J R') ^ d : Submodule R' K) : Set K) = _
    rw [hJR]
    show Desingularization.LogRegularModels.integralClosureIdeal R' ((Submodule.span R' ((Submodule.span R' S : Submodule R' K) : Set K) ^ d : Submodule R' K)
      : Set K) = _
    rw [Submodule.span_eq, ← Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.span_span_pow_eq_of_le hAR' S d]
    have e1 := (hI.span (R := R') (I := ((Submodule.span A S ^ d : Submodule A K) : Set K))).2.1
    exact e1.trans (hI.loc hAR)
  show Desingularization.LogRegularModels.spanIn R' {f | ∃ a ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I s R', ∃ b ∈ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d) R', f = a * b} = _
  rw [hpow, hicl]
  apply congrArg (fun N : Submodule R' K => (N : Set K))
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [Submodule.span_pow] at ha
    have hm := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨y, hy, h, hh, rfl⟩
    refine ⟨y, ?_, h, hh, rfl⟩
    rw [Submodule.span_pow]; exact Submodule.subset_span hy
  · rw [Submodule.span_le]
    rintro f ⟨x, hx, h, hh, rfl⟩
    exact Submodule.subset_span ⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.span_pow_subset_of_le hOR c s hx, h, Submodule.subset_span hh, rfl⟩

end IntegralClosurePowers

theorem blowupChartLocalToGlobal (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k := by
  intro K _ _ O R T E j hR _ hj hj0 hT
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.exists_spanIn_mem_spec_adjoin_div_of_mem_spec (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) hR hj hj0 hT

theorem powMulIntegralClosurePowEqSpan (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k := by
  intro K _ _ O A R' c S s d I J hOA hR' _ _ hIdealEqSpan hJR
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosurePowers.mulIdeal_powIdeal_integralClosureIdeal_eq_spanIn (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k) hOA hR' hIdealEqSpan hJR

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups

import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureProperties
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open scoped Pointwise
universe u

namespace IntegralClosureIdealPowers
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_subset_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') {T : Set K} : span R T ⊆ span R' T := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span ht
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have := Submodule.smul_mem _ (⟨r, h r.2⟩ : R') ha
    rwa [Subalgebra.smul_def] at this ⊢

theorem isUnitIn_mono {R T : Subalgebra vk.integer K} (h : R ≤ T) {u : K} (hu : IsUnitIn R u) : IsUnitIn T u :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem isUnitIn_mul {T : Subalgebra vk.integer K} {u v : K} (hu : IsUnitIn T u) (hv : IsUnitIn T v) : IsUnitIn T (u * v) :=
  ⟨T.mul_mem hu.1 hv.1, mul_ne_zero hu.2.1 hv.2.1, by rw [mul_inv]; exact T.mul_mem hu.2.2 hv.2.2⟩

theorem exists_mem_spec_adjoin_div_of_mem_spec (hB : SpecLocalizationProperties vk) {O R T : Subalgebra vk.integer K} {E : Set K} {j : K}
    (hR : R ∈ spec O) (hj : j ∈ span R E) (hj0 : j ≠ 0)
    (hT : T ∈ spec (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' span R E))) :
    ∃ j' ∈ span O E, j' ≠ 0 ∧
      T ∈ spec (Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j') '' span O E)) := by
  obtain ⟨-, hOR⟩ := hB.spec_iff.1 hR
  obtain ⟨b, hbO, hbU, hbj⟩ := (hB.span_loc hOR).1 hj
  have hb0 : b ≠ 0 := hbU.2.1
  refine ⟨b * j, hbj, mul_ne_zero hb0 hj0, ?_⟩
  set C := Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' span R E) with hC
  set B := Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / (b * j)) '' span O E) with hBd
  obtain ⟨hTloc, hChartLe, hTfrac⟩ := hB.spec_iff.1 hT
  have hRC : R ≤ C := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hOR' : O ≤ R := hOR.1
  have hOB : ∀ x ∈ O, x ∈ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBC : B ≤ C := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hRC (hOR' hx)
    · have hf' : f ∈ span R E := span_subset_span_of_le hOR' hf
      have h1 : f / j ∈ C := Algebra.subset_adjoin (Or.inr ⟨f, hf', rfl⟩)
      have h2 : b⁻¹ ∈ C := hRC hbU.2.2
      have he : f / (b * j) = f / j * b⁻¹ := by field_simp
      show f / (b * j) ∈ C
      rw [he]; exact C.mul_mem h1 h2
  have key : ∀ y ∈ C, ∃ u ∈ O, IsUnitIn R u ∧ u * y ∈ B := by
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
      refine ⟨u * v, O.mul_mem hu hv, isUnitIn_mul huU hvU, ?_⟩
      have he : u * v * (x + y) = v * (u * x) + u * (v * y) := by ring
      rw [he]
      exact B.add_mem (B.mul_mem (hOB v hv) hux) (B.mul_mem (hOB u hu) hvy)
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu, huU, hux⟩ := hx
      obtain ⟨v, hv, hvU, hvy⟩ := hy
      refine ⟨u * v, O.mul_mem hu hv, isUnitIn_mul huU hvU, ?_⟩
      have he : u * v * (x * y) = (u * x) * (v * y) := by ring
      rw [he]
      exact B.mul_mem hux hvy
  have hLeChart : R ≤ T := hRC.trans hChartLe
  refine hB.spec_iff.2 ⟨hTloc, hBC.trans hChartLe, ?_⟩
  intro x hx
  obtain ⟨a, ha, c, hc, hcU, rfl⟩ := hTfrac x hx
  obtain ⟨u, hu, huU, hua⟩ := key a ha
  obtain ⟨v, hv, hvU, hvc⟩ := key c hc
  refine ⟨(u * a) * v, B.mul_mem hua (hOB v hv), (v * c) * u, B.mul_mem hvc (hOB u hu),
    isUnitIn_mul (isUnitIn_mul (isUnitIn_mono hLeChart hvU) hcU) (isUnitIn_mono hLeChart huU), ?_⟩
  have hu0 := huU.2.1
  have hv0 := hvU.2.1
  have hc0 := hcU.2.1
  field_simp

theorem span_span_of_le {A R : Subalgebra vk.integer K} (h : A ≤ R) (X : Set K) :
    Submodule.span R (span A X) = Submodule.span R X := by
  apply le_antisymm
  · rw [Submodule.span_le]; exact span_subset_span_of_le h
  · exact Submodule.span_mono Submodule.subset_span

theorem span_span_pow_of_le {A R : Subalgebra vk.integer K} (h : A ≤ R) (X : Set K) (n : ℕ) :
    Submodule.span R ((Submodule.span A X ^ n : Submodule A K) : Set K) = Submodule.span R X ^ n := by
  rw [Submodule.span_pow, Submodule.span_pow]; exact span_span_of_le h _

theorem span_pow_subset_span_pow_of_le {A R : Subalgebra vk.integer K} (h : A ≤ R) (X : Set K) (n : ℕ) :
    ((Submodule.span A X ^ n : Submodule A K) : Set K) ⊆ ((Submodule.span R X ^ n : Submodule R K) : Set K) := by
  rw [Submodule.span_pow, Submodule.span_pow]; exact span_subset_span_of_le h

theorem idealMul_idealPow_integralClosureIdeal_eq_span (hB : SpecLocalizationProperties vk) (hI : IntegralClosureProperties vk K) {O A R' : Subalgebra vk.integer K} {c S : Set K} {s d : ℕ}
    {I J : IdealSheaf vk K} (hOA : O ≤ A) (hR' : R' ∈ spec A) (hIdealEqSpan : I R' = span R' c) (hJR : J R' = span R' S) :
    idealMul (idealPow I s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow J d)) R' = span R' (spanPowMulIntegralClosureSpanPow O A c S s d) := by
  obtain ⟨-, hAR⟩ := hB.spec_iff.1 hR'
  have hAR' : A ≤ R' := hAR.1
  have hOR : O ≤ R' := hOA.trans hAR'
  have hpow : idealPow I s R' = ((Submodule.span R' c ^ s : Submodule R' K) : Set K) := by
    show ((Submodule.span R' (I R') ^ s : Submodule R' K) : Set K) = _
    rw [hIdealEqSpan]
    show ((Submodule.span R' ((Submodule.span R' c : Submodule R' K) : Set K) ^ s : Submodule R' K) : Set K) = _
    rw [Submodule.span_eq]
  have hicl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow J d) R' = span R' (integralClosureSpanPow A S d) := by
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' ((Submodule.span R' (J R') ^ d : Submodule R' K) : Set K) = _
    rw [hJR]
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' ((Submodule.span R' ((Submodule.span R' S : Submodule R' K) : Set K) ^ d : Submodule R' K)
      : Set K) = _
    rw [Submodule.span_eq, ← span_span_pow_of_le hAR' S d]
    have e1 := (hI.span (R := R') (I := ((Submodule.span A S ^ d : Submodule A K) : Set K))).2.1
    exact e1.trans (hI.loc hAR)
  show span R' {f | ∃ a ∈ idealPow I s R', ∃ b ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (idealPow J d) R', f = a * b} = _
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
    exact Submodule.subset_span ⟨x, span_pow_subset_span_pow_of_le hOR c s hx, h, Submodule.subset_span hh, rfl⟩

end IntegralClosureIdealPowers

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem blowupChartOfLocalRingFromChart_of_specLocalization (hB : SpecLocalizationProperties vk) : BlowupChartOfLocalRingFromChart vk K := by
  intro O R T E j hR _ hj hj0 hT
  exact IntegralClosureIdealPowers.exists_mem_spec_adjoin_div_of_mem_spec hB hR hj hj0 hT

theorem localSpanPowMulIntegralClosurePow_of_specLocalization_integralClosure (hB : SpecLocalizationProperties vk) (hI : IntegralClosureProperties vk K) : LocalSpanPowMulIntegralClosurePow vk K := by
  intro O A R' c S s d I J hOA hR' _ _ hIdealEqSpan hJR
  exact IntegralClosureIdealPowers.idealMul_idealPow_integralClosureIdeal_eq_span hB hI hOA hR' hIdealEqSpan hJR

end Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers

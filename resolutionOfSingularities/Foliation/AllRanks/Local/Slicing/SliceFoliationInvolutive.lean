import Foliation.AllRanks.Local.Slicing.SliceNormality

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section FHsec

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem laurentMonomial_inv_mul_restrictsToSlice_mem_sliceField_of_mem_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.foliationLogDerivations)
    (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) (hc : P.IsHomogeneousDerivationForSecondGrading c θ) {δ : Derivation k EH EH} (hδ : P.RestrictsToSlice jH θ δ)
    {a : EH} (ha : a ∈ P.sliceBaseRing jH) : (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ a ∈ P.sliceField jH := by
  obtain ⟨α, hα, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 ha
  have hαO : (α : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P hα
  have hθα : θ α ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hθ.2.1 _ hαO
  have hδα : δ (jH α) = P.sliceMapExtendByZero jH (θ α) := by
    rw [← sliceMapExtendByZero_coe]; exact hδ _ hαO α.2 (scaledBoundaryNormalization_le_R P hP hθα)
  have hhom : IsHomogeneousForSecondGrading P.chart P.boundaryScale c (θ α) := by
    have := hc 0 α ⟨α, hα.2, by rw [laurentMonomial_zero', mul_one]⟩
    rwa [zero_add] at this
  rw [hδα, mul_comm]
  exact sliceMapExtendByZero_mul_laurentMonomial_inv_mem_sliceField P jH hP hj c hθα hhom

theorem laurentMonomial_inv_mul_restrictsToSlice_mem_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ∀ θ ∈ P.sliceTangentDerivations, ∀ c, P.IsHomogeneousDerivationForSecondGrading c θ → ∀ δ : Derivation k EH EH, P.RestrictsToSlice jH θ δ →
      ∀ f ∈ P.sliceField jH, (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ f ∈ P.sliceField jH := by
  intro θ hθ c hc δ hδ f hf
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := mem_fractions_sliceBaseRing_of_mem_sliceField P jH hf
  have h1 := laurentMonomial_inv_mul_restrictsToSlice_mem_sliceField_of_mem_sliceBaseRing P jH hP hj hθ.1 c hc hδ ha
  have h2 := laurentMonomial_inv_mul_restrictsToSlice_mem_sliceField_of_mem_sliceBaseRing P jH hP hj hθ.1 c hc hδ hb
  have hfK : a / b ∈ P.sliceField jH := hf
  have hbK : b ∈ P.sliceField jH := IntermediateField.subset_adjoin k _ hb
  have e : δ (a / b) = (δ a - a / b * δ b) / b := by
    have hl := δ.leibniz (a / b) b
    rw [div_mul_cancel₀ _ hb0, smul_eq_mul, smul_eq_mul] at hl
    rw [eq_div_iff hb0]
    linear_combination (-1 : EH) * hl
  have e2 : (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ (a / b) =
      ((laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ a - a / b * ((laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ b)) / b := by
    rw [e]; ring
  rw [e2]
  exact div_mem (sub_mem h1 (mul_mem hfK h2)) hbK

end FHsec

section LieSpan

variable {k A : Type u} [Field k] [Field A] [Algebra k A]

theorem span_lie_mem_of_lie_mem_span (S : Set (Derivation k A A)) (h : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ Submodule.span A S) :
    ∀ x ∈ Submodule.span A S, ∀ y ∈ Submodule.span A S, ⁅x, y⁆ ∈ Submodule.span A S := by
  have step1 : ∀ y ∈ S, ∀ x ∈ Submodule.span A S, ⁅x, y⁆ ∈ Submodule.span A S := by
    intro y hy x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx y hy
    | zero => simp
    | add x x' _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
    | smul a x hx h1 =>
      rw [derivation_lie_smul_left]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hx)
  intro x hx y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact step1 y hy x hx
  | zero => simp
  | add y y' _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
  | smul b y hy h1 =>
    rw [← lie_skew, derivation_lie_smul_left, ← lie_skew y x]
    have e : -(b • -⁅x, y⁆ - x b • y) = b • ⁅x, y⁆ + x b • y := by rw [smul_neg]; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hy)

variable {ι : Type*} [Fintype ι]

noncomputable def logDerivMonomial (δ : Derivation k A A) {z : ι → A} (hz : ∀ b, z b ≠ 0) : (ι → ℤ) →+ A where
  toFun c := δ (laurentMonomial z c) / laurentMonomial z c
  map_zero' := by simp [laurentMonomial_zero']
  map_add' c c' := by
    have h1 := laurentMonomial_ne_zero hz c
    have h2 := laurentMonomial_ne_zero hz c'
    show δ (laurentMonomial z (c + c')) / laurentMonomial z (c + c') = δ (laurentMonomial z c) / laurentMonomial z c + δ (laurentMonomial z c') / laurentMonomial z c'
    rw [laurentMonomial_add hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

theorem logDerivMonomial_apply (δ : Derivation k A A) {z : ι → A} (hz : ∀ b, z b ≠ 0) (c : ι → ℤ) :
    logDerivMonomial δ hz c = δ (laurentMonomial z c) / laurentMonomial z c := rfl

theorem logDerivMonomial_eq_sum (δ : Derivation k A A) {z : ι → A} (hz : ∀ b, z b ≠ 0) (c : ι → ℤ) :
    logDerivMonomial δ hz c = ∑ b, (c b : A) * (δ (z b) / z b) := by
  classical
  have hc : c = ∑ b, c b • Pi.single b (1 : ℤ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hc]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul, zsmul_eq_mul, logDerivMonomial_apply, laurentMonomial_single_one]

end LieSpan

section FHlie

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem laurentMonomial_inv_mul_logDerivMonomial_mem_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.foliationLogDerivations)
    (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) (hc : P.IsHomogeneousDerivationForSecondGrading c θ) {δ : Derivation k EH EH} (hδ : P.RestrictsToSlice jH θ δ)
    (c' : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) :
    (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * logDerivMonomial δ (zb_ne_zero P jH hP hj) c' ∈ P.sliceField jH := by
  classical
  have hzs := zs_ne_zero' P hP
  have hzb := zb_ne_zero P jH hP hj
  rw [logDerivMonomial_eq_sum, Finset.mul_sum]
  refine sum_mem fun b _ => ?_
  obtain ⟨w, hw, hwe⟩ := hθ.2.2 b
  have hzO := zs_mem_scaledBoundaryNormalization P hP b
  have hzR := zs_mem_R P hP b
  have hθz : θ (scaledBoundary P.chart P.boundaryScale b) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hθ.2.1 _ hzO
  have hδz : δ (P.sliceScaledBoundary jH b) = P.sliceMapExtendByZero jH (θ (scaledBoundary P.chart P.boundaryScale b)) := hδ _ hzO hzR (scaledBoundaryNormalization_le_R P hP hθz)
  have hq : δ (P.sliceScaledBoundary jH b) / P.sliceScaledBoundary jH b = P.sliceMapExtendByZero jH w := by
    rw [hδz, hwe, sliceMapExtendByZero_mul P jH hzR (scaledBoundaryNormalization_le_R P hP hw)]
    field_simp [hzb b]
    rw [mul_comm]; rfl
  have hwhom : IsHomogeneousForSecondGrading P.chart P.boundaryScale c w := by
    obtain ⟨k0, hk0, hk⟩ := hc (Pi.single b 1) (scaledBoundary P.chart P.boundaryScale b) ⟨1, D.K.one_mem, by rw [laurentMonomial_single_one, one_mul]⟩
    refine ⟨k0, hk0, ?_⟩
    have e : w = θ (scaledBoundary P.chart P.boundaryScale b) / scaledBoundary P.chart P.boundaryScale b := by rw [hwe]; field_simp [hzs b]
    rw [e, hk, laurentMonomial_add hzs, laurentMonomial_single_one]
    field_simp [hzs b]
  have hm := sliceMapExtendByZero_mul_laurentMonomial_inv_mem_sliceField P jH hP hj c hw hwhom
  have e2 : (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * ((c' b : EH) * (δ (P.sliceScaledBoundary jH b) / P.sliceScaledBoundary jH b)) =
      (c' b : EH) * (P.sliceMapExtendByZero jH w * (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹) := by rw [hq]; ring
  rw [e2]
  exact mul_mem (intCast_mem _ _) hm

theorem isHomogeneousDerivationForSecondGrading_lie {θ₁ θ₂ : Derivation k E E} {c c' : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ} (h₁ : P.IsHomogeneousDerivationForSecondGrading c θ₁)
    (h₂ : P.IsHomogeneousDerivationForSecondGrading c' θ₂) : P.IsHomogeneousDerivationForSecondGrading (c + c') ⁅θ₁, θ₂⁆ := by
  intro d z hz
  rw [Derivation.commutator_apply]
  have a1 := h₁ _ _ (h₂ d z hz)
  have a2 := h₂ _ _ (h₁ d z hz)
  rw [show d + c' + c = d + (c + c') by abel] at a1
  rw [show d + c + c' = d + (c + c') by abel] at a2
  exact isHomogeneousForSecondGrading_sub a1 a2

theorem restrictsToSlice_lie {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {θ₁ θ₂ : Derivation k E E} (h₁ : θ₁ ∈ P.foliationLogDerivations) (h₂ : θ₂ ∈ P.foliationLogDerivations)
    {δ₁ δ₂ : Derivation k EH EH} (hδ₁ : P.RestrictsToSlice jH θ₁ δ₁) (hδ₂ : P.RestrictsToSlice jH θ₂ δ₂) :
    P.RestrictsToSlice jH ⁅θ₁, θ₂⁆ ⁅δ₁, δ₂⁆ := by
  intro z hzO hzR _
  have h2z := h₂.2.1 _ hzO
  have h1z := h₁.2.1 _ hzO
  have h12 := h₁.2.1 _ h2z
  have h21 := h₂.2.1 _ h1z
  rw [Derivation.commutator_apply, Derivation.commutator_apply,
    hδ₂ z hzO hzR (scaledBoundaryNormalization_le_R P hP h2z), hδ₁ z hzO hzR (scaledBoundaryNormalization_le_R P hP h1z),
    hδ₁ _ h2z (scaledBoundaryNormalization_le_R P hP h2z) (scaledBoundaryNormalization_le_R P hP h12), hδ₂ _ h1z (scaledBoundaryNormalization_le_R P hP h1z) (scaledBoundaryNormalization_le_R P hP h21),
    sliceMapExtendByZero_sub P jH (scaledBoundaryNormalization_le_R P hP h12) (scaledBoundaryNormalization_le_R P hP h21)]

theorem lie_mem_sliceFoliation {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ∀ X' ∈ P.sliceFoliation jH, ∀ Y' ∈ P.sliceFoliation jH, ⁅X', Y'⁆ ∈ P.sliceFoliation jH := by
  apply span_lie_mem_of_lie_mem_span
  rintro D₁ ⟨θ₁, hθ₁, cA, hcA, δ₁, hδ₁, hD₁⟩ D₂ ⟨θ₂, hθ₂, cB, hcB, δ₂, hδ₂, hD₂⟩
  have hzb := zb_ne_zero P jH hP hj
  set Z₁ := (laurentMonomial (P.sliceScaledBoundary jH) cA)⁻¹ with hZ₁
  set Z₂ := (laurentMonomial (P.sliceScaledBoundary jH) cB)⁻¹ with hZ₂
  have hZ₂' : Z₂ = laurentMonomial (P.sliceScaledBoundary jH) (-cB) := by rw [hZ₂, laurentMonomial_neg]
  have hZ₁' : Z₁ = laurentMonomial (P.sliceScaledBoundary jH) (-cA) := by rw [hZ₁, laurentMonomial_neg]
  have hZ₁0 : laurentMonomial (P.sliceScaledBoundary jH) (-cA) ≠ 0 := laurentMonomial_ne_zero hzb _
  have hZ₂0 : laurentMonomial (P.sliceScaledBoundary jH) (-cB) ≠ 0 := laurentMonomial_ne_zero hzb _
  let s' : P.sliceField jH := ⟨Z₁ * logDerivMonomial δ₁ hzb (-cB), laurentMonomial_inv_mul_logDerivMonomial_mem_sliceField P jH hP hj hθ₁.1 cA hcA hδ₁ (-cB)⟩
  let t' : P.sliceField jH := ⟨Z₂ * logDerivMonomial δ₂ hzb (-cA), laurentMonomial_inv_mul_logDerivMonomial_mem_sliceField P jH hP hj hθ₂.1 cB hcB hδ₂ (-cA)⟩
  set D₃ : Derivation k (P.sliceField jH) (P.sliceField jH) := ⁅D₁, D₂⁆ - s' • D₂ + t' • D₁ with hD₃
  have hmem₃ : D₃ ∈ {D' : Derivation k (P.sliceField jH) (P.sliceField jH) | ∃ θ ∈ P.sliceTangentDerivations, ∃ c, P.IsHomogeneousDerivationForSecondGrading c θ ∧
      ∃ δ : Derivation k EH EH, P.RestrictsToSlice jH θ δ ∧
        ∀ f : P.sliceField jH, ((D' f : P.sliceField jH) : EH) = (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ f} := by
    refine ⟨⁅θ₁, θ₂⁆, lie_mem_sliceTangentDerivations P hP θ₁ hθ₁ θ₂ hθ₂, cA + cB, isHomogeneousDerivationForSecondGrading_lie P hcA hcB, ⁅δ₁, δ₂⁆,
      restrictsToSlice_lie P jH hP hθ₁.1 hθ₂.1 hδ₁ hδ₂, fun f => ?_⟩
    have eδ₁ : δ₁ Z₂ = Z₂ * logDerivMonomial δ₁ hzb (-cB) := by
      rw [logDerivMonomial_apply, hZ₂']; field_simp
    have eδ₂ : δ₂ Z₁ = Z₁ * logDerivMonomial δ₂ hzb (-cA) := by
      rw [logDerivMonomial_apply, hZ₁']; field_simp
    rw [hD₃]
    simp only [Derivation.coe_add, Derivation.coe_sub, Pi.add_apply, Pi.sub_apply, Derivation.smul_apply,
      smul_eq_mul, Derivation.commutator_apply, AddMemClass.coe_add, AddSubgroupClass.coe_sub,
      MulMemClass.coe_mul]
    rw [hD₁ (D₂ f), hD₂ (D₁ f), hD₁ f, hD₂ f, Derivation.leibniz, Derivation.leibniz, eδ₁, eδ₂, laurentMonomial_add hzb,
      mul_inv]
    simp only [smul_eq_mul, s', t']
    rw [← hZ₁, ← hZ₂]
    ring
  have e : ⁅D₁, D₂⁆ = D₃ + s' • D₂ - t' • D₁ := by rw [hD₃]; abel
  rw [e]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.subset_span hmem₃) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨θ₂, hθ₂, cB, hcB, δ₂, hδ₂, hD₂⟩
  · exact Submodule.subset_span ⟨θ₁, hθ₁, cA, hcA, δ₁, hδ₁, hD₁⟩

end FHlie

end Foliation.AllRanks.Local.Slicing

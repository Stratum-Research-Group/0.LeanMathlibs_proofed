import Desingularization.SemistableReduction.PolydiscInvariance.BlowupChartRadicals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isMonomial_one {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) : C.IsMonomial 1 := ⟨0, by simpa using isUnitIn_one C.R⟩

theorem isMonomial_prod (hR : RegularChartLogCoordCorrespondence k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, C.IsMonomial (f i)) : C.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomial_one C
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hR.mon C).2.2.2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

theorem exists_affineChart_monomial_denominator (hB : SubalgebraSpectrumProperties k) (hR : RegularChartLogCoordCorrespondence k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {R₀ : Subalgebra k K}
    (hDen : C.HasMonomialDenominators R₀) : ∃ (A : Subalgebra k K) (G : Finset K) (b : K), Desingularization.LogRegularModels.IsAffineChart A ∧ C.R ∈ Desingularization.LogRegularModels.spec A ∧
      Algebra.adjoin k (G : Set K) = A ∧ b ∈ R₀ ∧ C.IsMonomial b ∧ ∀ g ∈ G, g * b ∈ R₀ := by
  classical
  obtain ⟨A, hA, hCA⟩ := C.pt
  obtain ⟨G, hG⟩ := hA.1
  have hAC : A ≤ C.R := ((hB.spec_iff).1 hCA).2.1
  have hex : ∀ g ∈ G, ∃ b ∈ R₀, C.IsMonomial b ∧ g * b ∈ R₀ := fun g hg =>
    hDen.2 g (hAC (by rw [← hG]; exact Algebra.subset_adjoin (Finset.mem_coe.2 hg)))
  choose! bf hbf using hex
  refine ⟨A, G, ∏ g ∈ G, bf g, hA, hCA, hG, R₀.prod_mem fun g hg => (hbf g hg).1,
    isMonomial_prod hR C G bf fun g hg => (hbf g hg).2.1, fun g hg => ?_⟩
  rw [← Finset.mul_prod_erase G bf hg, ← mul_assoc]
  exact R₀.mul_mem (hbf g hg).2.2 (R₀.prod_mem fun g' hg' => (hbf g' (Finset.mem_of_mem_erase hg')).1)

theorem exists_pow_div_mem_of_isMonomial (hR : RegularChartLogCoordCorrespondence k) {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η₁) {b p : K} (hb : C.IsMonomial b)
    (hp : p / ∏ i, C.x i ∈ C.R) : ∃ N : ℕ, p ^ N / b ∈ C.R := by
  obtain ⟨a, ha⟩ := hb
  have hx : ∀ i, C.x i ∈ C.R := fun i => ((hR.mon C).1 i).1
  refine ⟨∑ i, (a i).toNat, ?_⟩
  set N := ∑ i, (a i).toNat with hN
  have hx0 : ∀ i, C.x i ≠ 0 := C.x_ne
  have hP0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  have hQ0 : ∏ i, C.x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  have hb0 : b ≠ 0 := fun h => ha.2.1 (by rw [h, zero_div])
  have hmid : ∏ i, C.x i ^ ((N : ℤ) - a i) = (∏ i, C.x i) ^ N / ∏ i, C.x i ^ a i := by
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_sub₀ (hx0 i), zpow_natCast]
  have hid : p ^ N / b =
      (p / ∏ i, C.x i) ^ N * ((∏ i, C.x i) ^ N / ∏ i, C.x i ^ a i) * (b / ∏ i, C.x i ^ a i)⁻¹ := by
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hP0)]
  rw [hid, ← hmid]
  refine C.R.mul_mem (C.R.mul_mem (C.R.pow_mem hp N) (C.R.prod_mem fun i _ => ?_)) ha.2.2
  have h1 : (a i).toNat ≤ N := by
    rw [hN]; exact Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (((a i).toNat : ℕ) : ℤ) ≤ (N : ℤ) := Nat.cast_le.2 h1
  have h3 := Int.self_le_toNat (a i)
  rw [show (N : ℤ) - a i = (((N : ℤ) - a i).toNat : ℤ) by omega, zpow_natCast]
  exact C.R.pow_mem (hx i) _

theorem spanIn_setOf_div_mem {R₀ R : Subalgebra k K} (hR : R₀ ≤ R) (b : K) :
    Desingularization.LogRegularModels.spanIn R₀ {f | f ∈ R₀ ∧ f / b ∈ R} = {f | f ∈ R₀ ∧ f / b ∈ R} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R₀ {f | f ∈ R₀ ∧ f / b ∈ R} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨R₀.zero_mem, by simp⟩
    | add x y _ _ hx hy => exact ⟨R₀.add_mem hx.1 hy.1, by rw [add_div]; exact R.add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      change (a : K) * x ∈ R₀ ∧ (a : K) * x / b ∈ R
      exact ⟨R₀.mul_mem a.2 hx.1, by rw [mul_div_assoc]; exact R.mul_mem (hR a.2) hx.2⟩
  · intro x hx; exact Submodule.subset_span hx

theorem spanIn_subset {R₀ : Subalgebra k K} {T : Set K} (hT : T ⊆ R₀) : Desingularization.LogRegularModels.spanIn R₀ T ⊆ R₀ := by
  intro x hx
  have hx' : x ∈ Submodule.span R₀ T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h => exact hT h
  | zero => exact R₀.zero_mem
  | add x y _ _ hx hy => exact R₀.add_mem hx hy
  | smul a x _ hx => exact R₀.mul_mem a.2 hx

theorem div_mem_adjoin_of_mem_spanIn {R₀ : Subalgebra k K} {T : Set K} (j : K) {c : K} (hc : c ∈ Desingularization.LogRegularModels.spanIn R₀ T) :
    c / j ∈ Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' T) := by
  have hx' : c ∈ Submodule.span R₀ T := hc
  clear hc
  induction hx' using Submodule.span_induction with
  | mem x h => exact Algebra.subset_adjoin (Or.inr ⟨x, h, rfl⟩)
  | zero => rw [zero_div]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    change (a : K) * x / j ∈ _
    rw [mul_div_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hx

theorem subset_spanIn {R₀ : Subalgebra k K} {T : Set K} : T ⊆ Desingularization.LogRegularModels.spanIn R₀ T := fun _ h => Submodule.subset_span h

theorem isUnitIn_div_and_gaussNorm_eq (hG : GaussNormProperties k) {η η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {R₀ CR : Subalgebra k K} {φ : LocalPresentation k K} {T : Set K} {b j : K}
    (hcen : η.HasCenter R₀) (hη₁ : η₁.R = ⊤) (hcen1 : η₁.HasCenter CR) (hform : ∀ f ∈ R₀, η₁.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ f))
    (hTR : T ⊆ R₀) (hjT : j ∈ T) (hjmax : ∀ t ∈ T, η.v t ≤ η.v j) (hkeep : PreservesCoeffs φ.τ (Desingularization.LogRegularModels.spanIn R₀ T))
    (hb : b ∈ Desingularization.LogRegularModels.spanIn R₀ T) (hb0 : b ≠ 0) (hsub : ∀ f ∈ Desingularization.LogRegularModels.spanIn R₀ T, f / b ∈ CR) :
    Desingularization.LogRegularModels.IsUnitIn CR (j / b) ∧ Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ j) = η.v j := by
  have hSN := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hcen
  have hspanR := spanIn_subset hTR
  have hle : ∀ f ∈ Desingularization.LogRegularModels.spanIn R₀ T, η.v f ≤ η.v j :=
    (hG.span_le hSN hTR (η.nonneg j) hjmax).1
  have hjR : j ∈ R₀ := hTR hjT
  have hbR : b ∈ R₀ := hspanR hb
  have h1 : Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ b) ≤ η.v j := by
    unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
    exact ciSup_le fun d => hle _ (hkeep b hb d)
  have hcoefj : HasCoeffsIn (R₀ : Set K) (φ.τ j) := fun d => hspanR (hkeep j (subset_spanIn hjT) d)
  have h2 : η.v j ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm η (φ.τ j) := by
    have := ((hG.le_gaussNorm hSN hcoefj).1 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, φ.id0] at this
    exact this
  have hjb : j / b ∈ CR := hsub j (subset_spanIn hjT)
  have hjeq : j = b * (j / b) := by field_simp
  have h3 : η₁.v j = η₁.v b * η₁.v (j / b) := by
    conv_lhs => rw [hjeq]
    exact apply_mul_of_ring_eq_top hη₁ _ _
  have hbpos : 0 < η₁.v b := lt_of_le_of_ne (η₁.nonneg b) (apply_ne_zero_of_ring_eq_top hη₁ hb0).symm
  have h4 : η₁.v (j / b) ≤ 1 := (hcen1.2 _ hjb).1
  have hvb := hform b hbR
  have hvj := hform j hjR
  have h5 : η₁.v (j / b) = 1 := by
    apply le_antisymm h4
    by_contra hlt
    push Not at hlt
    have : η₁.v j < η₁.v b := by
      rw [h3]; exact mul_lt_of_lt_one_right hbpos hlt
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hn
    have := ((hcen1.2 _ hjb).2).2 hn
    linarith
  · have : η₁.v j = η₁.v b := by rw [h3, h5, mul_one]
    linarith

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup

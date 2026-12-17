import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RadicalsAndPrincipalIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isMonomial_one {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) : C.IsMonomial 1 := ⟨1, 0, 0, one_ne_zero, by
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, map_one, mul_one, div_one]; exact isUnitIn_one _⟩

theorem isMonomial_prod (hR : SemistableChartLogCoordinates vk) {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, C.IsMonomial (f i)) : C.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomial_one C
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hR.mon C).2.2.2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

theorem exists_isAffineChart_isMonomial_mul_generators_mem (hB : SpecLocalizationProperties vk) (hR : SemistableChartLogCoordinates vk) {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) {R₀ : Subalgebra vk.integer K}
    (hDen : C.HasMonomialDenominators R₀) : ∃ (A : Subalgebra vk.integer K) (G : Finset K) (b : K), GlobalPrincipalization.IsAffineChart A ∧ C.R ∈ spec A ∧
      Algebra.adjoin vk.integer (G : Set K) = A ∧ b ∈ R₀ ∧ C.IsMonomial b ∧ ∀ g ∈ G, g * b ∈ R₀ := by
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

theorem exists_pow_div_mem_of_isMonomial (hR : SemistableChartLogCoordinates vk) {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) {b p : K} (hb : C.IsMonomial b) (hbR : b ∈ C.R)
    (hp : p ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j}) : ∃ N : ℕ, p ^ N / b ∈ C.R := by
  have hb0 : b ≠ 0 := ((hR.mon C).2.2.2.1 b b hb hb).2.2
  have hm := ((hR.mon C).2.1 b hbR).1 hb
  have hqb : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ radical C.R {b} :=
    hm.2.2 (mem_span_singleton_iff.2 ⟨1, C.R.one_mem, (one_mul _).symm⟩)
  obtain ⟨-, n, r, hr, hn⟩ := mem_radical_singleton_iff.1 hp
  obtain ⟨-, m, s, hs, hm'⟩ := mem_radical_singleton_iff.1 hqb
  refine ⟨n * m, ?_⟩
  rw [pow_mul, hn, mul_pow, hm', ← mul_assoc, mul_div_cancel_right₀ _ hb0]
  exact C.R.mul_mem (C.R.pow_mem hr m) hs

theorem span_setOf_div_mem_eq {R₀ R : Subalgebra vk.integer K} (hR : R₀ ≤ R) (b : K) :
    span R₀ {f | f ∈ R₀ ∧ f / b ∈ R} = {f | f ∈ R₀ ∧ f / b ∈ R} := by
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

theorem span_subset_of_subset {R₀ : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R₀) : span R₀ T ⊆ R₀ := by
  intro x hx
  have hx' : x ∈ Submodule.span R₀ T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h => exact hT h
  | zero => exact R₀.zero_mem
  | add x y _ _ hx hy => exact R₀.add_mem hx hy
  | smul a x _ hx => exact R₀.mul_mem a.2 hx

theorem div_mem_adjoin_div_of_mem_span {R₀ : Subalgebra vk.integer K} {T : Set K} (j : K) {c : K} (hc : c ∈ span R₀ T) :
    c / j ∈ Algebra.adjoin vk.integer ((R₀ : Set K) ∪ (fun f => f / j) '' T) := by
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

theorem subset_span {R₀ : Subalgebra vk.integer K} {T : Set K} : T ⊆ span R₀ T := fun _ h => Submodule.subset_span h

theorem isUnitIn_div_and_gaussNorm_eq (hG : GaussNormProperties vk) {η η₁ : SeminormPoint vk K} {R₀ CR : Subalgebra vk.integer K} {φ : LocalPresentation vk K} {T : Set K} {b j : K}
    (hcen : η.HasCenter R₀) (hη₁ : η₁.R = ⊤) (hcen1 : η₁.HasCenter CR) (hform : ∀ f ∈ R₀, η₁.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (φ.τ f))
    (hTR : T ⊆ R₀) (hjT : j ∈ T) (hjmax : ∀ t ∈ T, η.v t ≤ η.v j) (hkeep : MapsCoeffsInto φ.τ (span R₀ T))
    (hb : b ∈ span R₀ T) (hb0 : b ≠ 0) (hsub : ∀ f ∈ span R₀ T, f / b ∈ CR) :
    IsUnitIn CR (j / b) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (φ.τ j) = η.v j := by
  have hSN := hG.isBoundedMulSeminorm_toFun_of_hasCenter hcen
  have hspanR := span_subset_of_subset hTR
  have hle : ∀ f ∈ span R₀ T, η.v f ≤ η.v j :=
    (hG.span_le hSN hTR (η.nonneg j) hjmax).1
  have hjR : j ∈ R₀ := hTR hjT
  have hbR : b ∈ R₀ := hspanR hb
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (φ.τ b) ≤ η.v j := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
    exact ciSup_le fun d => hle _ (hkeep b hb d)
  have hcoefj : HasCoeffsIn (R₀ : Set K) (φ.τ j) := fun d => hspanR (hkeep j (subset_span hjT) d)
  have h2 : η.v j ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (φ.τ j) := by
    have := ((hG.le_gaussNorm hSN hcoefj).1 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, φ.id0] at this
    exact this
  have hjb : j / b ∈ CR := hsub j (subset_span hjT)
  have hjeq : j = b * (j / b) := by field_simp
  have h3 : η₁.v j = η₁.v b * η₁.v (j / b) := by
    conv_lhs => rw [hjeq]
    exact toFun_mul_of_support_eq_top hη₁ _ _
  have hbpos : 0 < η₁.v b := lt_of_le_of_ne (η₁.nonneg b) (toFun_ne_zero_of_support_eq_top hη₁ hb0).symm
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

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {c : k} (hc : vk c ≤ 1) : algebraMap k K c ∈ R := by
  have h := R.algebraMap_mem (⟨c, hc⟩ : vk.integer)
  rw [IsScalarTower.algebraMap_apply vk.integer k K] at h
  exact h

theorem exists_eq_mul_algebraMap_of_mem_span_valuation_lt_one {R : Subalgebra vk.integer K} {f : K}
    (hf : f ∈ span R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c}) :
    ∃ c : k, vk c < 1 ∧ ∃ r ∈ R, f = r * algebraMap k K c := by
  have key : ∀ (c c' : k) (r r' : K), r ∈ R → r' ∈ R → vk c' < 1 → vk c ≤ vk c' →
      ∃ c'' : k, vk c'' < 1 ∧ ∃ s ∈ R, r * algebraMap k K c + r' * algebraMap k K c' = s * algebraMap k K c'' := by
    intro c c' r r' hr hr' hc' h
    by_cases h0 : c' = 0
    · have hc0 : c = 0 := by
        have h1 : vk c ≤ 0 := by simpa [h0] using h
        exact (Valuation.zero_iff vk).1 (nonpos_iff_eq_zero.1 h1)
      exact ⟨0, by simp, 0, R.zero_mem, by simp [h0, hc0]⟩
    · refine ⟨c', hc', r * algebraMap k K (c / c') + r', R.add_mem (R.mul_mem hr (algebraMap_mem_of_valuation_le_one R ?_)) hr', ?_⟩
      · rw [map_div₀]; exact div_le_one_of_le₀ h zero_le
      · rw [add_mul, mul_assoc, ← map_mul, div_mul_cancel₀ _ h0]
  have hf' : f ∈ Submodule.span R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c} := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x h => obtain ⟨c, hc, rfl⟩ := h; exact ⟨c, hc, 1, R.one_mem, (one_mul _).symm⟩
  | zero => exact ⟨0, by simp, 0, R.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, r, hr, rfl⟩ := hx
    obtain ⟨c', hc', r', hr', rfl⟩ := hy
    rcases le_total (vk c) (vk c') with h | h
    · exact key c c' r r' hr hr' hc' h
    · rw [add_comm]; exact key c' c r' r hr' hr hc h
  | smul a x _ hx =>
    obtain ⟨c, hc, r, hr, rfl⟩ := hx
    exact ⟨c, hc, (a : K) * r, R.mul_mem a.2 hr, (mul_assoc (a : K) r _).symm⟩

theorem mem_radical_algebraMap_of_mem_span_valuation_lt_one {R : Subalgebra vk.integer K} {f : K} {ϖ : k} (hϖ : ϖ ≠ 0)
    (hf : f ∈ span R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c}) : f ∈ radical R {algebraMap k K ϖ} := by
  obtain ⟨c, hc, r, hr, rfl⟩ := exists_eq_mul_algebraMap_of_mem_span_valuation_lt_one hf
  have hpos : 0 < vk ϖ := zero_lt_iff.2 ((Valuation.ne_zero_iff vk).2 hϖ)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos hc
  refine mem_radical_singleton_iff.2 ⟨R.mul_mem hr (algebraMap_mem_of_valuation_le_one R hc.le), n, r ^ n * algebraMap k K (c ^ n / ϖ),
    R.mul_mem (R.pow_mem hr n) (algebraMap_mem_of_valuation_le_one R ?_), ?_⟩
  · rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le zero_le
  · rw [mul_pow, mul_assoc, ← map_mul, div_mul_cancel₀ _ hϖ, map_pow]

theorem prod_frameCoord_eq_one_of_numFrame_eq_zero {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) (hs : C.s = 0) : ∏ j, C.x' j = 1 := by
  haveI : IsEmpty (Fin C.s) := by rw [hs]; infer_instance
  exact Finset.prod_of_isEmpty _

theorem algebraMap_mem_nonunitsIn_of_valuation_lt_one {η₁ : SeminormPoint vk K} (C : FramedSemistableRing η₁) (c : k) (hc : vk c < 1) : algebraMap k K c ∈ nonunitsIn C.R := by
  rw [C.maxl]; exact subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩))))

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup

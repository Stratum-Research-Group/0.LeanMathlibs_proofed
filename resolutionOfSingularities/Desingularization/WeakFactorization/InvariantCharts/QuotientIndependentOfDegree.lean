import Desingularization.WeakFactorization.InvariantCharts.CommonDomination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable (k)
variable (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

private theorem mem_normalization_of_isIntegral_aux {A : Subalgebra k K} {x : K}
    (hx : IsIntegral (_root_.Desingularization.LogRegularModels.normalization A) x) :
    x ∈ _root_.Desingularization.LogRegularModels.normalization A := by
  have P := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  apply Algebra.subset_adjoin
  show IsIntegral A x
  rw [P.normal_val]
  intro O hO hAO
  have hNO : _root_.Desingularization.LogRegularModels.normalization A ≤ O := by
    apply Algebra.adjoin_le
    intro y hy
    exact (P.normal_val.1 hy) O hO hAO
  exact (P.normal_val.1 hx) O hO hNO

private theorem integrallyClosed_of_mem_spec_normalization_aux {A₀ R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization A₀)) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  intro x hx
  obtain ⟨m, hmA, hmu, hmx⟩ :=
    Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec hR hx
  have h1 : m * x ∈ R := le_of_mem_spec hR (mem_normalization_of_isIntegral_aux k hmx)
  have hx' : x = (m * x) * m⁻¹ := by
    rw [mul_comm m x, mul_assoc, mul_inv_cancel₀ hmu.2.1, mul_one]
  rw [hx']
  exact R.mul_mem h1 hmu.2.2

private theorem div_mem_spanIn_aux {R R' : Subalgebra k K} (h : R ≤ R') {T M : Set K} {s x : K}
    (hT : ∀ τ ∈ T, τ / s ∈ M) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R T) :
    x / s ∈ _root_.Desingularization.LogRegularModels.spanIn R' M := by
  have hx' := mem_span_of_le h hx
  clear hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx' ⊢
  rw [SetLike.mem_coe] at hx' ⊢
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hT y hy)
  | zero => simp
  | add a b _ _ ha hb => rw [add_div]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [show (r • a) / s = r • (a / s) by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_div_assoc]]
    exact Submodule.smul_mem _ r ha

theorem quotient_mul_subset_quotient (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {s : Set (Subalgebra k K)} {S : Subalgebra k K → ℕ → Set K}
    (hs : ∀ V ∈ s, Desingularization.LogRegularModels.IsAffineChart V ∧ _root_.Desingularization.LogRegularModels.spec V ⊆ Y) (hY : Y = ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V)
    (hSd : ∀ V ∈ s, ∀ c ≤ a₀ + b₀ + 1, (S V c).Finite ∧ S V c ⊆ BirationalCobordism.sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧
      (∀ x ∈ S V c, x ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S V c))
    {d e m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hver : ∀ (R : Subalgebra k K) (r : ℕ) (x : K), x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
        f = ∏ i, y i})
    (hverm : ∀ (R : Subalgebra k K) (r : ℕ) (x : K),
      x ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (r * (m * d)) (r * (m * e)) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K,
        (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R) ∧ f = ∏ i, y i}) :
    weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) ⊆ weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e := by
  classical
  have P := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  intro R' hR'
  simp only [weightedQuotient, _root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq] at hR' ⊢
  obtain ⟨R, hRY, j, hj, hj0, A, rfl, hR'A, hdom⟩ := hR'
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := (P.spec_iff.1 hR'A).1
  have hAR' := le_of_mem_spec hR'A
  have hquot : ∀ c ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R,
      c / j ∈ R' := fun c hc =>
    hAR' (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _
      (Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)))
  have hR'ic : ∀ x : K, IsIntegral R' x → x ∈ R' := integrallyClosed_of_mem_spec_normalization_aux k hR'A
  have hprodC : ∀ y : Fin m → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) →
      ∏ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R := by
    intro y hy
    have := prod_mem_coeffPower m (fun _ => e) y hy
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using this
  have hex : ∃ y : Fin m → K, (∀ i, y i ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R) ∧
      _root_.Desingularization.LogRegularModels.IsUnitIn R' ((∏ i, y i) / j) := by
    by_contra hcon
    push Not at hcon
    have h1 : j / j ∈ _root_.Desingularization.LogRegularModels.spanIn R'
        (_root_.Desingularization.LogRegularModels.nonUnits R') := by
      refine div_mem_spanIn_aux k hdom.1 ?_ (hver R m j hj)
      rintro τ ⟨y, hy, rfl⟩
      exact ⟨hquot _ (hprodC y hy), hcon y hy⟩
    rw [P.nonU_add hloc, div_self hj0] at h1
    exact h1.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  obtain ⟨y, hyC, hu⟩ := hex
  let i0 : Fin m := ⟨0, hm⟩
  have hprod0 : (∏ i, y i) ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, zero_div]
  have ht0 : y i0 ≠ 0 := fun h => hprod0 (Finset.prod_eq_zero (Finset.mem_univ i0) h)
  have hrest0 : (∏ i ∈ Finset.univ \ {i0}, y i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h
    exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hCt : ∀ c ∈ coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R, c / y i0 ∈ R' := by
    intro c hc
    have hupd : ∀ i, Function.update y i0 c i ∈
        coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R := by
      intro i
      by_cases h : i = i0
      · subst h
        simpa using hc
      · rw [Function.update_of_ne h]
        exact hyC i
    have h1 := hquot _ (hprodC _ hupd)
    have h2 : j / ∏ i, y i ∈ R' := by
      have := hu.2.2
      rwa [inv_div] at this
    have heq : c / y i0 = ((∏ i, Function.update y i0 c i) / j) * (j / ∏ i, y i) := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ i0), Finset.prod_eq_mul_prod_sdiff_singleton i0 y (fun h => absurd (Finset.mem_univ i0) h),
        div_mul_div_comm, mul_comm j, mul_div_mul_right _ _ hj0, mul_div_mul_right _ _ hrest0]
    rw [heq]
    exact R'.mul_mem h1 h2
  have htC := hyC i0
  have hB_R' : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / y i0) ''
        coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R)) ≤ R' := by
    apply normalize_le_of_integrallyClosed hR'ic
    apply Algebra.adjoin_le
    rintro x (hx | ⟨c, hc, rfl⟩)
    · exact hdom.1 hx
    · exact hCt c hc
  obtain ⟨R₁, ⟨hR₁B, hdom₁⟩, -⟩ := P.centre hloc hB_R'
  have hloc₁ := (P.spec_iff.1 hR₁B).1
  have hR₁ic := integrallyClosed_of_mem_spec_normalization_aux k hR₁B
  have hBR₁ := le_of_mem_spec hR₁B
  have hadjB := Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize
    (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / y i0) ''
        coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R))
  have htm := pow_mem_weightedPower htC m
  have htm0 : y i0 ^ m ≠ 0 := pow_ne_zero _ ht0
  have hA_R₁ : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) ''
        coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) R)) ≤ R₁ := by
    apply normalize_le_of_integrallyClosed hR₁ic
    apply Algebra.adjoin_le
    rintro x (hx | ⟨c, hc, rfl⟩)
    · exact hBR₁ (hadjB (Algebra.subset_adjoin (Or.inl hx)))
    · have hvB : j / y i0 ^ m ∈ _root_.Desingularization.LogRegularModels.normalization
          (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / y i0) ''
            coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e R)) :=
        hadjB (div_pow_mem_adjoinQuotients m (hver R m j hj))
      have hc' : c / y i0 ^ m ∈ R₁ := hBR₁ (hadjB (div_pow_mem_adjoinQuotients m (hver R m c hc)))
      have hvu' : _root_.Desingularization.LogRegularModels.IsUnitIn R' (j / y i0 ^ m) :=
        ⟨hB_R' hvB, div_ne_zero hj0 htm0, by rw [inv_div]; exact hquot _ htm⟩
      have hvu := isUnitIn_of_dominates hdom₁ (hBR₁ hvB) hvu'
      have hcj : c / j = (c / y i0 ^ m) * (j / y i0 ^ m)⁻¹ := by
        rw [inv_div, div_mul_div_comm, mul_comm (y i0 ^ m) j, mul_div_mul_right _ _ htm0]
      show c / j ∈ R₁
      rw [hcj]
      exact R₁.mul_mem hc' hvu.2.2
  obtain ⟨R₂, ⟨_, hdom₂⟩, -⟩ := P.centre hloc₁ hA_R₁
  obtain ⟨R₃, -, huniq⟩ := P.centre hloc hAR'
  have e1 : R' = R₃ := huniq R' ⟨hR'A, le_rfl, fun x hx => hx⟩
  have e2 : R₂ = R₃ := huniq R₂ ⟨by assumption, hdom₂.1.trans hdom₁.1, fun x hx => hdom₁.2 (hdom₂.2 hx)⟩
  have hR'R₁ : R' ≤ R₁ := by
    rw [e1, ← e2]
    exact hdom₂.1
  have hR₁R' : R₁ = R' := le_antisymm hdom₁.1 hR'R₁
  refine ⟨R, hRY, y i0, htC, ht0, _, rfl, ?_, hdom⟩
  rw [← hR₁R']
  exact hR₁B

theorem quotientIndependentOfDegree_of_basicOpenChart (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) : QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D := by
  intro hH a ha0 haN
  obtain ⟨s, S, -, hs, hY, hSd⟩ := exists_finite_chart_cover_with_generators hH
  obtain ⟨d₀, hd₀, hpow⟩ := mem_spanIn_products_of_coeffPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) a
  refine ⟨d₀, hd₀, fun d e d' e' hd hd' hd0 hd'0 he he' => ?_⟩
  have key : ∀ d e m : ℕ, d₀ ∣ d → 0 < d → 0 < m → (e : ℚ) = a * d →
      weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e =
        weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (m * d) (m * e) := by
    intro d e m hd hd0 hm he
    have hv := fun R r x hx => hpow d e hd he r R x hx
    have hvm := fun R r x hx => hpow (m * d) (m * e) (Dvd.dvd.mul_left hd m) (by push_cast; rw [he]; ring) r R x hx
    exact Set.Subset.antisymm (quotient_subset_quotient_mul k F Y I a₀ b₀ J0 Jinf D hD hH hs hY hSd hd0 hm hv)
      (quotient_mul_subset_quotient k F Y I a₀ b₀ J0 Jinf D hD hH hs hY hSd hd0 hm hv hvm)
  have hEq : d' * e = d * e' := by
    have h : ((d' * e : ℕ) : ℚ) = ((d * e' : ℕ) : ℚ) := by
      push_cast
      rw [he, he']
      ring
    exact_mod_cast h
  rw [key d e d' hd hd0 hd'0 he, key d' e' d hd' hd'0 hd0 he', hEq, mul_comm d' d]

end

end Desingularization.WeakFactorization.InvariantCharts

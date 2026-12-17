import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem ring_sup_adjoin_le_adjoinParams (C : ValuationChart (normValuation Ω) K) :
    C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a) ≤ (adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
  refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
  · exact (le_sup_left : K ≤ adjoinParams K a) (C.mem_field_of_mem_ring hf)
  · rintro _ ⟨i, rfl⟩
    exact mem_sup_adjoin_range_self K a i

theorem productChartRing_le_adjoinParams (C : ValuationChart (normValuation Ω) K) : productChartRing C a ≤ (adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (adjoinParams K a).div_mem (ring_sup_adjoin_le_adjoinParams C hg) (ring_sup_adjoin_le_adjoinParams C hh)

theorem exists_extension_adjoinParams_of_isGaussTuple (P : K →ₐ[k] Ω) (hK : IsGaussTuple (normValuation Ω) K.val a 1) (hP : IsGaussTuple (normValuation Ω) P a 1) :
    ∃ Pa : adjoinParams K a →ₐ[k] Ω, (∀ f : K, Pa (IntermediateField.inclusion le_sup_left f) = P f) ∧
      ∀ i, Pa ⟨a i, mem_sup_adjoin_range_self K a i⟩ = a i := by
  classical
  have hM1 : K ≤ adjoinParams K a := le_sup_left
  have hM2 : ∀ i, a i ∈ adjoinParams K a := mem_sup_adjoin_range_self K a
  have hM3 : adjoinParams K a ≤ K ⊔ adjoin k (range a) := le_rfl
  have hρ : ∀ i, 0 < (1 : Fin N → ℝ≥0) i := fun _ => one_pos
  let R := MvPolynomial (Fin N) K
  let ι := evalTupleHom hM1 hM2
  have hι : Function.Injective ι := by
    intro p q h
    apply eval₂Hom_injective_of_isGaussTuple hK hρ
    simp only [coe_eval₂Hom]
    rw [← coe_evalTupleHom hM1 hM2, ← coe_evalTupleHom hM1 hM2]
    exact congrArg _ h
  have hβ0 := eval₂Hom_injective_of_isGaussTuple hP hρ
  let α : FractionRing R →+* adjoinParams K a := IsFractionRing.lift hι
  let β : FractionRing R →+* Ω := IsFractionRing.lift hβ0
  have hα : ∀ p, α (algebraMap R _ p) = ι p := IsFractionRing.lift_algebraMap hι
  have hβ : ∀ p, β (algebraMap R _ p) = eval₂ (P : K →+* Ω) a p :=
    IsFractionRing.lift_algebraMap hβ0
  have hsurj : Function.Surjective α := fun x => by
    obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div hM1 hM2 hM3 x
    exact ⟨algebraMap R _ p / algebraMap R _ q, by rw [map_div₀, hα, hα]⟩
  let e : FractionRing R ≃+* adjoinParams K a := RingEquiv.ofBijective α ⟨α.injective, hsurj⟩
  have he : ∀ z, e z = α z := fun _ => rfl
  let ψ0 : adjoinParams K a →+* Ω := β.comp e.symm.toRingHom
  have hψ0 : ∀ z, ψ0 (α z) = β z := fun z => by
    change β (e.symm (α z)) = β z
    rw [← he, e.symm_apply_apply]
  have hψι : ∀ p, ψ0 (ι p) = eval₂ (P : K →+* Ω) a p := fun p => by
    rw [← hα, hψ0, hβ]
  have hincl : ∀ x : K, ψ0 (IntermediateField.inclusion hM1 x) = P x := fun x => by
    have : ι (C x) = IntermediateField.inclusion hM1 x := by simp [ι, evalTupleHom]
    rw [← this, hψι, eval₂_C]
    rfl
  refine ⟨⟨ψ0, fun c => ?_⟩, hincl, fun i => ?_⟩
  · change ψ0 (algebraMap k (adjoinParams K a) c) = algebraMap k Ω c
    have : algebraMap k (adjoinParams K a) c = IntermediateField.inclusion hM1 (algebraMap k K c) := by
      ext; simp
    rw [this, hincl, AlgHom.commutes]
  · have : ι (X i) = ⟨a i, hM2 i⟩ := by simp [ι, evalTupleHom]
    change ψ0 _ = _
    rw [← this, hψι, eval₂_X]

def chartPolynomialValues (C : ValuationChart (normValuation Ω) K) (a : Fin N → Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω where
  carrier := {z | ∃ p : MvPolynomial (Fin N) K, (∀ d, ((p.coeff d : K) : Ω) ∈ C.R) ∧
    z = eval₂ (K.val : K →+* Ω) a p}
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨p * q, fun d => ?_, by rw [eval₂_mul]⟩
    rw [coeff_mul]
    change K.val _ ∈ C.R
    rw [map_sum]
    exact Subalgebra.sum_mem _ fun x _ => by rw [map_mul]; exact mul_mem (hp _) (hq _)
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨p + q, fun d => ?_, by rw [eval₂_add]⟩
    rw [MvPolynomial.coeff_add_apply, IntermediateField.coe_add]
    exact add_mem (hp _) (hq _)
  algebraMap_mem' c := by
    refine ⟨MvPolynomial.C (algebraMap k K c), fun d => ?_, by simp; rfl⟩
    rw [coeff_C]
    split_ifs
    · exact C.R.algebraMap_mem c
    · simp

theorem ring_sup_adjoin_le_chartPolynomialValues (C : ValuationChart (normValuation Ω) K) :
    C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a) ≤ chartPolynomialValues C a := by
  classical
  refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
  · refine ⟨MvPolynomial.C ⟨f, C.mem_field_of_mem_ring hf⟩, fun d => ?_, by simp⟩
    rw [coeff_C]
    split_ifs
    · exact hf
    · simp
  · rintro _ ⟨i, rfl⟩
    refine ⟨X i, fun d => ?_, by simp⟩
    rw [coeff_X']
    split_ifs
    · simp
    · simp

section
variable {Q : K →ₐ[k] Ω}

theorem norm_prod_pow_eq_one (hG : IsGaussTuple (normValuation Ω) Q a 1) (d : Fin N →₀ ℕ) : ‖∏ i, a i ^ d i‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [norm_pow, (norm_le_norm_eval₂_of_isGaussTuple hG).1 i]
  simp

theorem norm_coeff_le_norm_eval₂ (hG : IsGaussTuple (normValuation Ω) Q a 1) (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) :
    ‖Q (p.coeff d)‖ ≤ ‖eval₂ (Q : K →+* Ω) a p‖ := by
  simpa [norm_prod_pow_eq_one hG d] using (norm_le_norm_eval₂_of_isGaussTuple hG).2 p d

theorem norm_eval₂_le_one (hG : IsGaussTuple (normValuation Ω) Q a 1) (p : MvPolynomial (Fin N) K)
    (h : ∀ d, ‖Q (p.coeff d)‖ ≤ 1) : ‖eval₂ (Q : K →+* Ω) a p‖ ≤ 1 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hG d, mul_one]
  exact h d

theorem norm_eval₂_lt_one (hG : IsGaussTuple (normValuation Ω) Q a 1) (p : MvPolynomial (Fin N) K)
    (h : ∀ d, ‖Q (p.coeff d)‖ < 1) : ‖eval₂ (Q : K →+* Ω) a p‖ < 1 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support]
  refine norm_sum_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hG d, mul_one]
  exact h d
end

theorem norm_eq_one_of_normValuation_eq_one {z : Ω} (h : normValuation Ω z = 1) : ‖z‖ = 1 := by
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
  simpa [normValuation_apply] using this

theorem isCentredPoint_restrict_productChartRing (C : ValuationChart (normValuation Ω) K) (P : K →ₐ[k] Ω)
    (hR : ∀ f : K, (f : Ω) ∈ C.R → ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1) ∧ (‖(f : Ω)‖ = 1 → ‖P f‖ = 1))
    (hx : ∀ i (f : K), (f : Ω) = C.x i → ‖P f‖ = ‖C.x i‖)
    (hK : IsGaussTuple (normValuation Ω) K.val a 1) (hP : IsGaussTuple (normValuation Ω) P a 1) (Pa : adjoinParams K a →ₐ[k] Ω)
    (h1 : ∀ f : K, Pa (IntermediateField.inclusion le_sup_left f) = P f)
    (h2 : ∀ i, Pa ⟨a i, mem_sup_adjoin_range_self K a i⟩ = a i) :
    IsCentredPoint (productChartRing C a) C.x ((Pa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion (productChartRing_le_adjoinParams C))) := by
  classical
  have hM1 : K ≤ adjoinParams K a := le_sup_left
  have hM2 : ∀ i, a i ∈ adjoinParams K a := mem_sup_adjoin_range_self K a
  have hc : Pa.comp (IntermediateField.inclusion hM1) = P := AlgHom.ext h1
  have hv : ∀ p : MvPolynomial (Fin N) K, Pa (evalTupleHom hM1 hM2 p) = eval₂ (P : K →+* Ω) a p := by
    intro p
    rw [apply_evalTupleHom, hc]
    simp only [h2]
  have key : ∀ p : MvPolynomial (Fin N) K, (∀ d, ((p.coeff d : K) : Ω) ∈ C.R) →
      ‖Pa (evalTupleHom hM1 hM2 p)‖ ≤ 1 ∧
      (‖eval₂ (K.val : K →+* Ω) a p‖ < 1 → ‖Pa (evalTupleHom hM1 hM2 p)‖ < 1) ∧
      (‖eval₂ (K.val : K →+* Ω) a p‖ = 1 → ‖Pa (evalTupleHom hM1 hM2 p)‖ = 1) := by
    intro p hp
    rw [hv]
    have hle := norm_eval₂_le_one hP p fun d => (hR _ (hp d)).1
    refine ⟨hle, fun hlt => norm_eval₂_lt_one hP p fun d =>
      (hR _ (hp d)).2.1 ((norm_coeff_le_norm_eval₂ hK p d).trans_lt hlt), fun he => le_antisymm hle ?_⟩
    by_cases hd : ∃ d, ‖((p.coeff d : K) : Ω)‖ = 1
    · obtain ⟨d, hd⟩ := hd
      exact ((hR _ (hp d)).2.2 hd).symm.le.trans (norm_coeff_le_norm_eval₂ hP p d)
    · simp only [not_exists] at hd
      have : ‖eval₂ (K.val : K →+* Ω) a p‖ < 1 := norm_eval₂_lt_one hK p fun d =>
        lt_of_le_of_ne ((norm_coeff_le_norm_eval₂ hK p d).trans he.le) (hd d)
      exact absurd he this.ne
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · obtain ⟨g, hg, h, hh, hh1, hf⟩ := f.2
    obtain ⟨p, hp, rfl⟩ := ring_sup_adjoin_le_chartPolynomialValues C hg
    obtain ⟨q, hq, rfl⟩ := ring_sup_adjoin_le_chartPolynomialValues C hh
    have hq1 := norm_eq_one_of_normValuation_eq_one hh1
    have he : (Subalgebra.inclusion (productChartRing_le_adjoinParams C) f : adjoinParams K a) = evalTupleHom hM1 hM2 p / evalTupleHom hM1 hM2 q := by
      apply Subtype.ext
      rw [IntermediateField.coe_div, coe_evalTupleHom, coe_evalTupleHom]
      exact hf
    have he' : ((Pa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion (productChartRing_le_adjoinParams C))) f = Pa (evalTupleHom hM1 hM2 p) / Pa (evalTupleHom hM1 hM2 q) := by
      show Pa (Subalgebra.inclusion (productChartRing_le_adjoinParams C) f) = _
      rw [he, map_div₀]
    rw [he', norm_div, (key q hq).2.2 hq1, div_one]
    refine ⟨(key p hp).1, fun hlt => (key p hp).2.1 ?_⟩
    rw [hf, norm_div, hq1, div_one] at hlt
    exact hlt
  · let f0 : K := ⟨C.x i, C.mem_field_of_mem_ring (C.x_mem i).1⟩
    have he : (Subalgebra.inclusion (productChartRing_le_adjoinParams C) f : adjoinParams K a) = IntermediateField.inclusion hM1 f0 :=
      Subtype.ext hf
    have he' : ((Pa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion (productChartRing_le_adjoinParams C))) f = P f0 := by
      show Pa (Subalgebra.inclusion (productChartRing_le_adjoinParams C) f) = _
      rw [he, h1]
    rw [he']
    exact hx i f0 rfl

theorem productChartRing_hom_ext (C : ValuationChart (normValuation Ω) K) (φ ψ : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hR : ∀ f : productChartRing C a, (f : Ω) ∈ C.R → φ f = ψ f) (ha : ∀ i (f : productChartRing C a), (f : Ω) = a i → φ f = ψ f) :
    φ = ψ := by
  have hB : ∀ z ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a), z ∈ productChartRing C a := fun z hz =>
    ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  have hE : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a) ≤ (AlgHom.equalizer φ ψ).map (productChartRing C a).val := by
    refine sup_le (fun z hz => ⟨⟨z, hB z ((le_sup_left : C.R ≤ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a)) hz)⟩, hR _ hz, rfl⟩)
      (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, hB _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a) ≤ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a))
      (Algebra.subset_adjoin ⟨i, rfl⟩))⟩, ha i _ rfl, rfl⟩
  have hEq : ∀ z (hz : z ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (range a)), φ ⟨z, hB z hz⟩ = ψ ⟨z, hB z hz⟩ := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hE hz
    have : y = ⟨z, hB z hz⟩ := Subtype.ext hyz
    rw [← this]
    exact hy
  ext f
  obtain ⟨g, hg, h, hh, hh1, hf⟩ := f.2
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have hinv : h⁻¹ ∈ productChartRing C a := ⟨1, one_mem _, h, hh, hh1, by simp⟩
  have e1 : f * ⟨h, hB h hh⟩ = ⟨g, hB g hg⟩ := Subtype.ext (by
    change (f : Ω) * h = g
    rw [hf, div_mul_cancel₀ _ hh0])
  have e2 : (⟨h, hB h hh⟩ : productChartRing C a) * ⟨h⁻¹, hinv⟩ = 1 := Subtype.ext (by
    change h * h⁻¹ = 1
    exact mul_inv_cancel₀ hh0)
  have hu : φ ⟨h, hB h hh⟩ ≠ 0 := fun h0 => by
    have := congrArg φ e2
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have c1 := congrArg φ e1
  have c2 := congrArg ψ e1
  rw [map_mul] at c1 c2
  rw [hEq g hg, ← c2, ← hEq h hh] at c1
  exact mul_right_cancel₀ hu c1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart

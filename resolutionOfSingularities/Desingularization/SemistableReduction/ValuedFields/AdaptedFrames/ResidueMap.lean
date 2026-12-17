import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GroupActionData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BestApproximation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightRepresentation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma mem_representatives {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_representative (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_representatives.1 w.val.2
    have h2 := mem_representatives.1 w.inv.2
    have h3 : (w.val : F) * (w.inv : F) = 1 := congrArg Subtype.val w.val_inv
    have h4 : ‖(w.val : F)‖ * ‖(w.inv : F)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (w.val : F), norm_nonneg (w.inv : F)]
  · intro h
    have ha0 : (a : F) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    let b : (NormedField.valuation (K := F)).valuationSubring :=
      ⟨(a : F)⁻¹, mem_representatives.2 (by rw [norm_inv, h, inv_one])⟩
    have hab : a * b = 1 := Subtype.ext (by
      change (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha0)
    exact IsUnit.of_mul_eq_one (a := a) b hab

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_representative]
  have := mem_representatives.1 a.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h; exact h.ne

noncomputable def residueSeries (x : F) : residue F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_representatives.2 h⟩ else 0

lemma residue_of_mem {x : F} (h : ‖x‖ ≤ 1) : residueSeries x = IsLocalRing.residue _ ⟨x, mem_representatives.2 h⟩ := by
  rw [residueSeries, dif_pos h]

lemma residue_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    residueSeries (a : F) = IsLocalRing.residue _ a := residue_of_mem (mem_representatives.1 a.2)

lemma residue_zero : residueSeries (0 : F) = 0 := by rw [residue_of_mem (by simp), ← map_zero (IsLocalRing.residue _)]; rfl

lemma residue_eq_zero_iff_norm_lt {x : F} (hx : ‖x‖ ≤ 1) : residueSeries x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_of_mem hx, residue_eq_zero_iff_norm_lt_one]

lemma residue_surjective_of_integral (r : residue F) : ∃ x : F, ‖x‖ ≤ 1 ∧ residueSeries x = r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨a, mem_representatives.1 a.2, residue_coe a⟩

lemma norm_eq_one_of_residue_ne_zero {x : F} (hx : ‖x‖ ≤ 1) (h : residueSeries x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun h' => h ((residue_eq_zero_iff_norm_lt hx).2 h'))

end

lemma norm_sum_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ι : Type*}
    (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_sum_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ι : Type*}
    (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma supNorm_nonneg (f : series j P) : 0 ≤ supNorm f := Real.iSup_nonneg fun _ => norm_nonneg _

lemma supNorm_le {f : series j P} {c : ℝ} (h : ∀ I, ‖coeff I f‖ ≤ c) : supNorm f ≤ c := ciSup_le h

lemma le_supNorm {f : series j P} (hf : IsBounded f) (I : Fin j →₀ ℕ) : ‖coeff I f‖ ≤ supNorm f := by
  obtain ⟨C, hC⟩ := hf
  exact le_ciSup (f := fun I => ‖coeff I f‖) ⟨C, by rintro _ ⟨I, rfl⟩; exact hC I⟩ I

lemma isIntegral_of_norm_le_one {f : series j P} (hf : IsBounded f) (h : supNorm f ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f :=
  fun I => (le_supNorm hf I).trans h

lemma supNorm_one : supNorm (1 : series j P) ≤ 1 := by
  refine supNorm_le fun I => ?_
  rw [coeff_one]; split_ifs <;> simp

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def residueAlgebra (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

lemma lift_comp_reduce (g : U.K') : U.jA (residueAlgebra U g) = U.jO (U.taylorExpansion g) := U.compat g

lemma supNorm_taylor (g : U.K') : supNorm ((U.taylorExpansion g : U.O) : series j P) ≤ ‖(g : P)‖ :=
  supNorm_le fun I => U.taylorExpansion_le g I

lemma norm_integralLift (g : U.O) : ‖U.jO g‖ = supNorm (g : series j P) := by
  have h1 := U.orthO 1 (fun _ => 1) (by intro i; simp) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => g)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h1
  refine le_antisymm ((h1 _ (supNorm_nonneg _)).2 fun _ => le_rfl) ((h1 _ (norm_nonneg _)).1 le_rfl 0)

lemma norm_lift_le (y : U.AA) : ‖U.jA y‖ ≤ ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    simp [this]
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖⁻¹ (by positivity)
  have hl0 : l ≠ 0 := by
    intro h; rw [h, norm_zero] at hln
    exact (inv_ne_zero (norm_ne_zero_iff.2 hy)) hln.symm
  have hlK : l ∈ U.K' := U.le₁ hl
  have hliK : l⁻¹ ∈ U.K' := U.K'.inv_mem hlK
  set z : U.AA := residueAlgebra U ⟨l, hlK⟩ * y with hz
  have hzn : ‖(z : P)‖ = 1 := by
    simp only [hz, residueAlgebra, Subring.coe_mul, norm_mul, hln]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)
  have h1 := U.orthO 1 (fun _ => z) (by intro i; rw [hzn]) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0, norm_mul, hzn, mul_one]) (fun _ => 1)
  simp only [Fin.sum_univ_one, map_one, one_mul] at h1
  have hz1 : ‖U.jA z‖ ≤ 1 := (h1 1 zero_le_one).2 fun _ => supNorm_one
  have hyz : y = residueAlgebra U ⟨l⁻¹, hliK⟩ * z := by
    apply Subtype.ext
    simp only [hz, residueAlgebra, Subring.coe_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
  have hjy : U.jA y = U.jO (U.taylorExpansion ⟨l⁻¹, hliK⟩) * U.jA z := by
    conv_lhs => rw [hyz]
    rw [map_mul, lift_comp_reduce]
  rw [hjy]
  calc ‖U.jO (U.taylorExpansion ⟨l⁻¹, hliK⟩) * U.jA z‖ ≤ ‖U.jO (U.taylorExpansion ⟨l⁻¹, hliK⟩)‖ * ‖U.jA z‖ :=
        norm_mul_le _ _
    _ ≤ ‖(y : P)‖ * 1 := by
        refine mul_le_mul ?_ hz1 (norm_nonneg _) (norm_nonneg _)
        rw [norm_integralLift]
        refine (supNorm_taylor U _).trans (le_of_eq ?_)
        change ‖l⁻¹‖ = _
        rw [norm_inv, hln, inv_inv]
    _ = ‖(y : P)‖ := mul_one _

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk

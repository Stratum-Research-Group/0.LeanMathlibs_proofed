import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def MemSubring (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (MemSubring j I) := by unfold MemSubring; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrict (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

noncomputable def restrictValuation (I : Fin n →₀ ℕ) : valuationVector n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma restrict_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrict hj I m = I (Fin.castLE hj m) := rfl

lemma restrictVector_apply (I : Fin n →₀ ℕ) (m : valuationVector n j) : restrictValuation I m = I m.1 := rfl

lemma mapBlock_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

lemma mapVector_apply (e : valuationVector n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : valuationVector n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

lemma split_eq (hj : j ≤ n) (I : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Fin.castLE hj) (restrict hj I) + Finsupp.mapDomain Subtype.val (restrictValuation (j := j) I) = I := by
  ext x
  rw [Finsupp.add_apply, mapBlock_apply, mapVector_apply]
  by_cases h : (x : ℕ) < j
  · rw [dif_pos h, dif_neg (by omega), add_zero, restrict_apply]; rfl
  · rw [dif_neg h, dif_pos (by omega), zero_add, restrictVector_apply]

lemma map_restrict (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : MemSubring j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrict hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrict_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrict hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m; rw [restrict_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma mem_subring_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : MemSubring j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at this
  obtain ⟨a, _, rfl⟩ := this
  exact a.2

lemma prod_X_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e) =
      MvPowerSeries.monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_lift (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_lift (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) :
    coeff I (chartLift hj f) = if MemSubring j I then coeff (restrict hj I) f else 0 := by
  classical
  unfold chartLift
  rw [coeff_subst (hasSubst_lift hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE, coeff_monomial]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrict hj I)]
    · rw [if_pos (map_restrict hj hI)]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, restrict_map]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; rintro rfl; exact hI (mem_subring_map hj d)

lemma coeff_lift_map (hj : j ≤ n) (f : series j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (chartLift hj f) = coeff d f := by
  rw [coeff_lift, if_pos (mem_subring_map hj d), restrict_map]

noncomputable def liftHom (hj : j ≤ n) : series j P →ₐ[P] series n P := substAlgHom (hasSubst_lift (P := P) hj)

lemma liftHom_apply (hj : j ≤ n) (f : series j P) : liftHom hj f = chartLift hj f := by
  rw [liftHom, coe_substAlgHom]; rfl

lemma lift_mul (hj : j ≤ n) (f g : series j P) : chartLift hj (f * g) = chartLift hj f * chartLift hj g := by
  rw [← liftHom_apply, map_mul, liftHom_apply, liftHom_apply]

lemma lift_add (hj : j ≤ n) (f g : series j P) : chartLift hj (f + g) = chartLift hj f + chartLift hj g := by
  rw [← liftHom_apply, map_add, liftHom_apply, liftHom_apply]

lemma lift_sub (hj : j ≤ n) (f g : series j P) : chartLift hj (f - g) = chartLift hj f - chartLift hj g := by
  rw [← liftHom_apply, map_sub, liftHom_apply, liftHom_apply]

lemma lift_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (f : ι → series j P) :
    chartLift hj (∑ i ∈ s, f i) = ∑ i ∈ s, chartLift hj (f i) := by
  rw [← liftHom_apply, map_sum]; simp only [liftHom_apply]

lemma lift_one (hj : j ≤ n) : chartLift hj (1 : series j P) = 1 := by
  rw [← liftHom_apply, map_one]

lemma lift_zero (hj : j ≤ n) : chartLift hj (0 : series j P) = 0 := by
  rw [← liftHom_apply, map_zero]

lemma norm_coeff_lift_le (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (chartLift hj f)‖ ≤ C := by
  rw [coeff_lift]; split_ifs
  · exact hf _
  · simpa using hC

lemma hasBoundedCoeffs_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : IsBounded (chartLift hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_lift_le hj f I _ (le_max_right _ _) fun d => (hC d).trans (le_max_left _ _)⟩

lemma supNorm_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  apply le_antisymm
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_lift_le hj f I _ (SeriesComposition.supNorm_nonneg f) fun d => SeriesComposition.norm_coeff_le_supNorm hf d
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_lift_map hj f d]; exact SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_lift hj hf) _

lemma coeff_coeffSeq (hj : j ≤ n) (F : series n P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (coordinateValuation hj F I) = coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma mapBlock_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain (Fin.castLE hj) d (Fin.castLE hj m) = d m :=
  Finsupp.mapDomain_apply_of_injective (castLE_injective hj) d m

lemma mapVector_castLE (hj : j ≤ n) (e : valuationVector n j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain Subtype.val e (Fin.castLE hj m) = 0 := by
  rw [mapVector_apply, dif_neg]; simp

lemma mapBlock_variable (hj : j ≤ n) (d : Fin j →₀ ℕ) (y : valuationVector n j) :
    Finsupp.mapDomain (Fin.castLE hj) d y.1 = 0 := by
  rw [mapBlock_apply, dif_neg]; have := y.2; omega

lemma mapVector_variable (e : valuationVector n j →₀ ℕ) (y : valuationVector n j) : Finsupp.mapDomain Subtype.val e y.1 = e y :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective e y

lemma ext_of_split (hj : j ≤ n) {F G : Fin n →₀ ℕ} (h1 : ∀ m : Fin j, F (Fin.castLE hj m) = G (Fin.castLE hj m))
    (h2 : ∀ y : valuationVector n j, F y.1 = G y.1) : F = G := by
  ext x
  by_cases hx : (x : ℕ) < j
  · have : x = Fin.castLE hj ⟨x, hx⟩ := Fin.ext rfl
    rw [this]; exact h1 _
  · exact h2 ⟨x, by omega⟩

lemma mem_subring_zero {I : Fin n →₀ ℕ} (hI : MemSubring j I) (y : valuationVector n j) : I y.1 = 0 := by
  by_contra h
  have := hI y.1 (Finsupp.mem_support_iff.2 h)
  have := y.2; omega

lemma coeffSeq_lift_mul (hj : j ≤ n) (f : series j P) (G : series n P) (I : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (chartLift hj f * G) I = f * coordinateValuation hj G I := by
  classical
  ext J
  rw [coeff_coeffSeq, coeff_mul, coeff_mul]
  set K := Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I with hK
  let φ : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) → (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
    fun p => (Finsupp.mapDomain (Fin.castLE hj) p.1,
      Finsupp.mapDomain (Fin.castLE hj) p.2 + Finsupp.mapDomain Subtype.val I)
  have hφ : Set.InjOn φ ↑(Finset.HasAntidiagonal.antidiagonal J) := by
    intro p _ q _ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext (Finsupp.mapDomain_injective (castLE_injective hj) h.1)
      (Finsupp.mapDomain_injective (castLE_injective hj) (add_right_cancel h.2))
  have hsub : (Finset.HasAntidiagonal.antidiagonal J).image φ ⊆ Finset.HasAntidiagonal.antidiagonal K := by
    intro q hq
    simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [φ, hK, ← hp, Finsupp.mapDomain_add]; abel
  rw [← Finset.sum_subset hsub ?_, Finset.sum_image hφ]
  · apply Finset.sum_congr rfl; intro p _; simp only [φ]; rw [coeff_lift_map]; rfl
  · intro q hq hq'
    rw [coeff_lift]
    split_ifs with hR
    · exfalso; apply hq'
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hqc : ∀ m : Fin j, q.1 (Fin.castLE hj m) + q.2 (Fin.castLE hj m) = J m := fun m => by
        have := congrArg (fun F => F (Fin.castLE hj m)) hq
        simpa [hK, mapBlock_castLE, mapVector_castLE] using this
      have hqy : ∀ y : valuationVector n j, q.2 y.1 = I y := fun y => by
        have := congrArg (fun F => F y.1) hq
        simp only [Finsupp.add_apply, hK, mapBlock_variable, mapVector_variable, mem_subring_zero hR, zero_add] at this
        exact this
      rw [Finset.mem_image]
      refine ⟨(restrict hj q.1, J - restrict hj q.1), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]; ext m
        have := hqc m
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, restrict_apply]; omega
      · simp only [φ]
        refine Prod.ext (map_restrict hj hR) (ext_of_split hj (fun m => ?_) (fun y => ?_))
        · have := hqc m
          simp only [Finsupp.add_apply, mapBlock_castLE, mapVector_castLE, Finsupp.tsub_apply, restrict_apply]; omega
        · simp only [Finsupp.add_apply, mapBlock_variable, mapVector_variable, zero_add, hqy]
    · rw [zero_mul]

noncomputable def valuationCoeff (hj : j ≤ n) (I : valuationVector n j →₀ ℕ) : series n P →ₗ[P] series j P where
  toFun F := coordinateValuation hj F I
  map_add' F G := by ext J; simp only [coeff_coeffSeq, map_add]
  map_smul' c F := by ext J; simp only [coeff_coeffSeq, coeff_smul, RingHom.id_apply]

lemma coeffSeqLinear_apply (hj : j ≤ n) (I : valuationVector n j →₀ ℕ) (F : series n P) : valuationCoeff hj I F = coordinateValuation hj F I := rfl

lemma norm_coeff_coeffSeq_le (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    ‖coeff J (coordinateValuation hj F I)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  rw [coeff_coeffSeq]; exact SeriesComposition.norm_coeff_le_supNorm hF _

lemma hasBoundedCoeffs_coeffSeq (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) : IsBounded (coordinateValuation hj F I) :=
  ⟨_, norm_coeff_coeffSeq_le hj hF I⟩

lemma supNorm_coeffSeq_le (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj F I) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F :=
  SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg F) (norm_coeff_coeffSeq_le hj hF I)

lemma coeff_eq_coeffSeq (hj : j ≤ n) (F : series n P) (K : Fin n →₀ ℕ) :
    coeff K F = coeff (restrict hj K) (coordinateValuation hj F (restrictValuation K)) := by
  rw [coeff_coeffSeq, split_eq]

lemma coeff_fiberAt (hj : j ≤ n) (a : Fin j → P) (F : series n P) (I : valuationVector n j →₀ ℕ) :
    coeff I (fiberAt hj a F) = evalAt a (coordinateValuation hj F I) := rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

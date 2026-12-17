import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorIsomorphism
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DiskRestriction
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IndexNormMinimality
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HasseDerivatives
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} [Fintype σ] {F : Type u} [NormedField F]

lemma coeff_hasseDeriv (I J : σ →₀ ℕ) (f : MvPowerSeries σ F) :
    coeff J (hasseDeriv I f) = (∏ s, ((J s + I s).choose (I s) : F)) * coeff (J + I) f := rfl

lemma norm_prod_choose_le [IsUltrametricDist F] (I J : σ →₀ ℕ) :
    ‖(∏ s, ((J s + I s).choose (I s) : F))‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => _root_.norm_nonneg _) fun s _ =>
    IsUltrametricDist.norm_natCast_le_one F _

lemma isBounded_hasseDeriv [IsUltrametricDist F] (I : σ →₀ ℕ) {f : MvPowerSeries σ F} (hf : IsBounded f) :
    IsBounded (hasseDeriv I f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun J => ?_⟩
  rw [coeff_hasseDeriv, norm_mul]
  calc _ ≤ 1 * C := mul_le_mul (norm_prod_choose_le I J) (hC _) (_root_.norm_nonneg _) zero_le_one
    _ = C := one_mul C

lemma hasseDeriv_zero (f : MvPowerSeries σ F) : hasseDeriv 0 f = f := by
  ext J; rw [coeff_hasseDeriv]; simp

lemma hasseDeriv_sum_smul {ι : Type*} (s : Finset ι) (I : σ →₀ ℕ) (c : ι → F)
    (f : ι → MvPowerSeries σ F) : hasseDeriv I (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • hasseDeriv I (f i) := by
  ext J
  rw [coeff_hasseDeriv, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_smul, coeff_hasseDeriv, smul_eq_mul]; ring
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S : ChartPredatum p ι t j} {hj : j ≤ n} {w : Fin j → series j P}
  {E : FieldExtensionData k P} (L : FieldTower S hj w E)

lemma zeta_zero (g : {f : MvPowerSeries (valuationVector n j) L.Kj // IsBounded f}) (hg : g.1 = 0) :
    (L.ζ g : E.Q) = 0 := by
  have := L.ζ_C 0 g (by rw [hg, map_zero])
  simpa using this

lemma zeta_sum {ι' : Type*} (s : Finset ι') (c : ι' → L.Kj) (f : ι' → MvPowerSeries (valuationVector n j) L.Kj)
    (hf : ∀ i, IsBounded (f i)) (g : {f : MvPowerSeries (valuationVector n j) L.Kj // IsBounded f})
    (hg : g.1 = ∑ i ∈ s, c i • f i) : (L.ζ g : E.Q) = ∑ i ∈ s, (c i : E.Q) * L.ζ ⟨f i, hf i⟩ := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => rw [Finset.sum_empty]; exact zeta_zero L g (by rw [hg, Finset.sum_empty])
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hg ⊢
    let g1 : {f : MvPowerSeries (valuationVector n j) L.Kj // IsBounded f} := ⟨c a • f a, hasBoundedCoeffs_smul _ (hf a)⟩
    let g2 : {f : MvPowerSeries (valuationVector n j) L.Kj // IsBounded f} :=
      ⟨∑ i ∈ s, c i • f i, hasBoundedCoeffs_sum _ _ fun i _ => hasBoundedCoeffs_smul _ (hf i)⟩
    let gc : {f : MvPowerSeries (valuationVector n j) L.Kj // IsBounded f} := ⟨C (c a), hasBoundedCoeffs_C _⟩
    have h1 := L.ζ_add g1 g2 g hg
    have h2 := L.ζ_mul gc ⟨f a, hf a⟩ g1 (by show c a • f a = C (c a) * f a; rw [smul_eq_C_mul])
    have h3 := L.ζ_C (c a) gc rfl
    rw [h1, Subfield.coe_add, h2, Subfield.coe_mul, h3, ih g2 rfl]

lemma mem_subfield_iff (G : series j P) (a : L.O) (ha : (a : series n P) = chartLift hj G) : L.ξ a ∈ L.Kj := by
  rw [L.Kj_eq]
  exact (le_sup_right : Subfield.closure _ ≤ L.K' ⊔ _) (Subfield.subset_closure ⟨a, G, ha, rfl⟩)

lemma isBounded_valuationCoeff {g : series n P} (hg : IsBounded g) (I : valuationVector n j →₀ ℕ) : IsBounded (coordinateValuation hj g I) := by
  obtain ⟨C, hC⟩ := hg; exact ⟨C, fun B => hC _⟩

open Classical in
noncomputable def comparisonMap (g : series n P) : MvPowerSeries (valuationVector n j) L.Kj := fun I =>
  if hb : IsBounded (chartLift hj (coordinateValuation hj g I)) then
    ⟨L.ξ ⟨chartLift hj (coordinateValuation hj g I), (L.O_eq _).2 hb⟩, mem_subfield_iff L _ _ rfl⟩ else 0

lemma coeff_phi {g : series n P} (I : valuationVector n j →₀ ℕ) (a : L.O) (ha : (a : series n P) = chartLift hj (coordinateValuation hj g I)) :
    ((coeff I (comparisonMap L g) : L.Kj) : E.Q) = L.ξ a := by
  have hb : IsBounded (chartLift hj (coordinateValuation hj g I)) := ha ▸ (L.O_eq a).1 a.2
  show ((comparisonMap L g I : L.Kj) : E.Q) = _
  rw [comparisonMap, dif_pos hb]
  show L.ξ _ = L.ξ a
  congr 1; exact Subtype.ext ha.symm

lemma isBounded_phi {g : series n P} (hg : IsBounded g) : IsBounded (comparisonMap L g) := by
  refine ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g, fun I => ?_⟩
  have hb := AnalyticFrame.ShiftVariableChange.hasBoundedCoeffs_shift hj (isBounded_valuationCoeff (hj := hj) hg I)
  have := coeff_phi L I ⟨_, (L.O_eq _).2 hb⟩ rfl
  calc ‖coeff I (comparisonMap L g)‖ = ‖((coeff I (comparisonMap L g) : L.Kj) : E.Q)‖ := rfl
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj (coordinateValuation hj g I)) := by rw [this, L.ξ_iso]
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj g I) := AnalyticFrame.ShiftVariableChange.supNorm_lift hj (isBounded_valuationCoeff (hj := hj) hg I)
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := supNorm_le (supNorm_nonneg _) fun B => norm_coeff_le_supNorm hg _

lemma up_smul (c : P) (f : series j P) : chartLift hj (c • f) = c • chartLift hj f := by
  unfold chartLift; exact MvPowerSeries.subst_smul (AnalyticFrame.ShiftVariableChange.hasSubst_shift hj) c f

lemma valuationCoeff_hasseDeriv (g : series n P) (I J : valuationVector n j →₀ ℕ) :
    coordinateValuation hj (hasseDeriv (Finsupp.mapDomain Subtype.val J) g) I =
      (∏ t : valuationVector n j, ((I t + J t).choose (J t) : P)) • coordinateValuation hj g (I + J) := by
  classical
  ext B
  rw [coeff_smul, AnalyticFrame.ShiftVariableChange.coeff_variableChange, AnalyticFrame.ShiftVariableChange.coeff_variableChange, coeff_hasseDeriv, Finsupp.mapDomain_add,
    ← add_assoc]
  congr 1
  rw [← Finset.prod_filter_of_ne (p := fun s : Fin n => j ≤ (s : ℕ)) ?_]
  · rw [Finset.prod_subtype (p := fun s : Fin n => j ≤ (s : ℕ)) (Finset.univ.filter fun s : Fin n => j ≤ (s : ℕ)) (by simp)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : Finsupp.mapDomain (Fin.castLE hj) B t.1 = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨m, hm⟩
      have h2 := t.2
      rw [← hm, Fin.val_castLE] at h2
      exact absurd m.isLt (by omega)
    rw [Finsupp.add_apply, h1, zero_add, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · intro s _ hs
    by_contra hjs
    apply hs
    have : Finsupp.mapDomain Subtype.val J s = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, rfl⟩; exact hjs t.2)
    rw [this]; simp

lemma zeta_hasseDeriv_phi [IsUltrametricDist P] {g : series n P} (hg : IsBounded g) (J : valuationVector n j →₀ ℕ)
    (hb : IsBounded (hasseDeriv J (comparisonMap L g))) (a : L.O)
    (ha : (a : series n P) = hasseDeriv (Finsupp.mapDomain Subtype.val J) g) :
    (L.ζ ⟨hasseDeriv J (comparisonMap L g), hb⟩ : E.Q) = L.ξ a := by
  refine L.ζ_O a _ fun I a' ha' => ?_
  have hb2 : IsBounded (chartLift hj (coordinateValuation hj g (I + J))) := AnalyticFrame.ShiftVariableChange.hasBoundedCoeffs_shift hj (isBounded_valuationCoeff (hj := hj) hg _)
  let b : L.O := ⟨_, (L.O_eq _).2 hb2⟩
  have hab : a' = algebraMap P L.O (∏ t : valuationVector n j, ((I t + J t).choose (J t) : P)) * b := by
    apply Subtype.ext
    rw [ha', ha, valuationCoeff_hasseDeriv, up_smul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_powerSeries,
      ← smul_eq_C_mul]
  rw [coeff_hasseDeriv, Subfield.coe_mul, coeff_phi L (I + J) b rfl, hab, map_mul, L.ξ_C, map_prod]
  simp only [map_natCast]
  push_cast
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HasseDerivatives

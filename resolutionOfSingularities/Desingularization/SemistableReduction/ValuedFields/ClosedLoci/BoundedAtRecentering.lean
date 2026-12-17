import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BaseMapSubstitution
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

section
variable {H : Type u} [NormedField H] {j : ℕ}

lemma tsum_mem_of_isClosed {ι : Type*} (K : Subfield H) (hK : IsClosed (K : Set H)) (t : ι → H)
    (ht : ∀ i, t i ∈ K) : ∑' i, t i ∈ K := by
  classical
  by_cases hs : Summable t
  · refine hK.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun i _ => ht i
  · rw [tsum_eq_zero_of_not_summable hs]; exact zero_mem K

def IsInField (K : Subfield H) (f : series j H) : Prop := ∀ I, coeff I f ∈ K

lemma mem_iff (K : Subfield H) (f : series j H) :
    IsInField K f ↔ f ∈ (MvPowerSeries.map K.subtype : series j K →+* series j H).range := by
  constructor
  · intro h
    exact ⟨fun I => ⟨coeff I f, h I⟩, by ext I; rfl⟩
  · rintro ⟨g, rfl⟩ I
    rw [coeff_map]; exact (coeff I g).2

lemma mul_mem {K : Subfield H} {f g : series j H} (hf : IsInField K f) (hg : IsInField K g) : IsInField K (f * g) := by
  rw [mem_iff] at *; exact MulMemClass.mul_mem hf hg

lemma add_mem {K : Subfield H} {f g : series j H} (hf : IsInField K f) (hg : IsInField K g) : IsInField K (f + g) := by
  rw [mem_iff] at *; exact AddMemClass.add_mem hf hg

lemma sub_mem {K : Subfield H} {f g : series j H} (hf : IsInField K f) (hg : IsInField K g) : IsInField K (f - g) := by
  rw [mem_iff] at *; exact _root_.sub_mem hf hg

lemma C_mem {K : Subfield H} {c : H} (hc : c ∈ K) : IsInField K (C c : series j H) := by
  classical
  intro I; rw [coeff_C]; split_ifs
  · exact hc
  · exact zero_mem K

lemma X_mem (K : Subfield H) (m : Fin j) : IsInField K (X m : series j H) := by
  classical
  intro I; rw [coeff_X]; split_ifs
  · exact one_mem K
  · exact zero_mem K

lemma scaledMonomial_mem {K : Subfield H} {τ : Fin j → series j H} (hτ : ∀ m, IsInField K (τ m)) (I : Fin j →₀ ℕ) :
    IsInField K (monomialSet τ I) := by
  simp only [mem_iff] at *
  exact prod_mem fun m _ => pow_mem (hτ m) _

lemma eval_mem (K : Subfield H) (hK : IsClosed (K : Set H)) {f : series j H} (hf : IsInField K f)
    {a : Fin j → H} (ha : ∀ m, a m ∈ K) : evalAt a f ∈ K := by
  refine tsum_mem_of_isClosed K hK _ fun I => MulMemClass.mul_mem (hf I) ?_
  exact prod_mem fun m _ => pow_mem (ha m) _

lemma comp_mem (K : Subfield H) (hK : IsClosed (K : Set H)) {τ : Fin j → series j H}
    (hτ : ∀ m, IsInField K (τ m)) {f : series j H} (hf : IsInField K f) : IsInField K (comparison τ f) := fun J => by
  rw [coeff_comp]
  exact tsum_mem_of_isClosed K hK _ fun I => MulMemClass.mul_mem (hf I) (scaledMonomial_mem hτ I J)

lemma recenter_mem {K : Subfield H} {a : Fin j → H} (ha : ∀ m, a m ∈ K) (m : Fin j) :
    IsInField K (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a m) := add_mem (C_mem (ha m)) (X_mem K m)

lemma constantCoeff_scaledMonomial_recenter (a : Fin j → H) (I : Fin j →₀ ℕ) :
    constantCoeff (monomialSet (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) I) = I.prod fun m e => a m ^ e := by
  simp only [monomialSet, Finsupp.prod, map_prod, map_pow, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, map_add, constantCoeff_C,
    constantCoeff_X, add_zero]

lemma constantCoeff_comp_recenter (a : Fin j → H) (f : series j H) : constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) f) = evalAt a f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, evalAt]
  congr 1; funext I
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_scaledMonomial_recenter]

lemma linear_sub_C [Fintype (Fin j)] (f : Fin j → series j H) (c : Fin j → H) :
    linearPart (fun m => f m - C (c m)) = linearPart f := by
  classical
  unfold linearPart
  congr 1; ext a b
  simp only [Matrix.of_apply, map_sub, coeff_C]
  rw [if_neg (fun h => by simpa using (Finsupp.single_eq_zero.1 h)), sub_zero]

lemma comp_C_add [IsUltrametricDist H] {Z : Fin j → series j H} (h0 : ∀ m, constantCoeff (Z m) = 0) (c : H) (g : series j H) :
    comparison Z (C c + g) = C c + comparison Z g := by
  rw [comp_eq_subst h0, comp_eq_subst h0, subst_add (hasSubst_of_constantCoeff_zero h0), subst_C]
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {j : ℕ}

def IsBoundedAt (ν : ℝ) (f : series j H) : Prop := ∃ C : ℝ, ∀ I, ‖coeff I f‖ * ν ^ I.degree ≤ C

lemma IsBoundedAt.add {ν : ℝ} {f g : series j H} (hf : IsBoundedAt ν f) (hg : IsBoundedAt ν g) (hν : 0 ≤ ν) :
    IsBoundedAt ν (f + g) := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun I => ?_⟩
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * ν ^ I.degree ≤ (‖coeff I f‖ + ‖coeff I g‖) * ν ^ I.degree :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hν _)
    _ ≤ C + D := by rw [add_mul]; exact add_le_add (hC I) (hD I)

lemma IsBoundedAt.mul {ν : ℝ} {f g : series j H} (hf : IsBoundedAt ν f) (hg : IsBoundedAt ν g) (hν : 0 < ν) :
    IsBoundedAt ν (f * g) := by
  classical
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  refine ⟨C * D, fun I => ?_⟩
  have hνI : 0 < ν ^ I.degree := pow_pos hν _
  rw [coeff_mul, ← le_div_iff₀ hνI]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  have hx' : x.1 + x.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : x.1.degree + x.2.degree = I.degree := by rw [← map_add, hx']
  rw [norm_mul, le_div_iff₀ hνI, ← hdeg, pow_add]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ * (ν ^ x.1.degree * ν ^ x.2.degree)
      = (‖coeff x.1 f‖ * ν ^ x.1.degree) * (‖coeff x.2 g‖ * ν ^ x.2.degree) := by ring
    _ ≤ C * D := mul_le_mul (hC _) (hD _) (by positivity) hC0

lemma boundedAt_C (ν : ℝ) (c : H) : IsBoundedAt ν (C c : series j H) := by
  classical
  refine ⟨‖c‖, fun I => ?_⟩
  rw [coeff_C]; split_ifs with h
  · subst h; simp
  · simp

lemma boundedAt_X {ν : ℝ} (hν : 0 ≤ ν) (m : Fin j) : IsBoundedAt ν (X m : series j H) := by
  classical
  refine ⟨ν, fun I => ?_⟩
  rw [coeff_X]; split_ifs with h
  · subst h; simp
  · simp; exact hν
end

section
variable {H : Type u} [NormedField H] {j : ℕ}

lemma map_subtype_injective (K : Subfield H) :
    Function.Injective (MvPowerSeries.map K.subtype : series j K →+* series j H) := by
  intro f g h
  ext I
  have := congrArg (coeff I) h
  simp only [coeff_map] at this
  exact this

lemma exists_lift {R : Type*} [Ring R] (K : Subfield H) (φ : R →+* series j H)
    (h : ∀ r, IsInField K (φ r)) :
    ∃ φ' : R →+* series j K, ∀ r, MvPowerSeries.map K.subtype (φ' r) = φ r := by
  set f : series j K →+* series j H := MvPowerSeries.map K.subtype with hf
  have hinj : Function.Injective f := map_subtype_injective K
  have hr : ∀ r, φ r ∈ f.range := fun r => (mem_iff K (φ r)).1 (h r)
  let eqv := RingEquiv.ofBijective f.rangeRestrict ⟨fun a b hab => hinj (by
    simpa using congrArg Subtype.val hab), f.rangeRestrict_surjective⟩
  refine ⟨eqv.symm.toRingHom.comp (φ.codRestrict f.range hr), fun r => ?_⟩
  set q := φ.codRestrict f.range hr r with hq
  have h3 : (f.rangeRestrict (eqv.symm q) : series j H) = q := by
    exact congrArg Subtype.val (eqv.apply_symm_apply q)
  rw [RingHom.coe_rangeRestrict] at h3
  exact h3
end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

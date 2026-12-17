import Desingularization.SemistableReduction.TaylorPolydiscs.ScaledTaylorSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

section
variable {H : Type u} [NormedField H] {j : ℕ}

lemma tsum_mem_of_isClosed {ι : Type*} (K : Subfield H) (hK : IsClosed (K : Set H)) (t : ι → H)
    (ht : ∀ i, t i ∈ K) : ∑' i, t i ∈ K := by
  classical
  by_cases hs : Summable t
  · refine hK.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun i _ => ht i
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem K

def CoeffsMem (K : Subfield H) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : Prop := ∀ I, coeff I f ∈ K

lemma coeffsMem_iff_mem_range_map (K : Subfield H) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    CoeffsMem K f ↔ f ∈ (MvPowerSeries.map K.subtype : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H).range := by
  constructor
  · intro h
    exact ⟨fun I => ⟨coeff I f, h I⟩, by ext I; rfl⟩
  · rintro ⟨g, rfl⟩ I
    rw [coeff_map]
    exact (coeff I g).2

lemma coeffsMem_mul {K : Subfield H} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f * g) := by
  rw [coeffsMem_iff_mem_range_map] at *
  exact mul_mem hf hg

lemma coeffsMem_add {K : Subfield H} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f + g) := by
  rw [coeffsMem_iff_mem_range_map] at *
  exact add_mem hf hg

lemma coeffsMem_sub {K : Subfield H} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f - g) := by
  rw [coeffsMem_iff_mem_range_map] at *
  exact sub_mem hf hg

lemma coeffsMem_C {K : Subfield H} {c : H} (hc : c ∈ K) : CoeffsMem K (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  intro I
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem K

lemma coeffsMem_X (K : Subfield H) (m : Fin j) : CoeffsMem K (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs
  · exact one_mem K
  · exact zero_mem K

lemma coeffsMem_monomialSubst {K : Subfield H} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hτ : ∀ m, CoeffsMem K (τ m)) (I : Fin j →₀ ℕ) :
    CoeffsMem K (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  simp only [coeffsMem_iff_mem_range_map] at *
  exact prod_mem fun m _ => pow_mem (hτ m) _

lemma evalAt_mem_of_coeffsMem (K : Subfield H) (hK : IsClosed (K : Set H)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f)
    {a : Fin j → H} (ha : ∀ m, a m ∈ K) : Desingularization.NonarchimedeanAnalysis.evalTsum a f ∈ K := by
  refine tsum_mem_of_isClosed K hK _ fun I => mul_mem (hf I) ?_
  exact prod_mem fun m _ => pow_mem (ha m) _

lemma coeffsMem_comp (K : Subfield H) (hK : IsClosed (K : Set H)) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H}
    (hτ : ∀ m, CoeffsMem K (τ m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) : CoeffsMem K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := fun J => by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  exact tsum_mem_of_isClosed K hK _ fun I => mul_mem (hf I) (coeffsMem_monomialSubst hτ I J)

lemma coeffsMem_recenter {K : Subfield H} {a : Fin j → H} (ha : ∀ m, a m ∈ K) (m : Fin j) :
    CoeffsMem K (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a m) := coeffsMem_add (coeffsMem_C (ha m)) (coeffsMem_X K m)

lemma constantCoeff_monomialSubst_recenter (a : Fin j → H) (I : Fin j →₀ ℕ) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) I) = I.prod fun m e => a m ^ e := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, map_add, constantCoeff_C,
    constantCoeff_X, add_zero]

lemma constantCoeff_comp_recenter (a : Fin j → H) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.evalTsum]
  congr 1
  funext I
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_monomialSubst_recenter]

lemma jacobianAtOrigin_sub_C [Fintype (Fin j)] (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (c : Fin j → H) :
    jacobianAtOrigin (fun m => f m - C (c m)) = jacobianAtOrigin f := by
  classical
  unfold jacobianAtOrigin
  congr 1
  ext a b
  simp only [Matrix.of_apply, map_sub, coeff_C]
  rw [if_neg (fun h => by simpa using (Finsupp.single_eq_zero.1 h)), sub_zero]

lemma comp_C_add [IsUltrametricDist H] {Z : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (h0 : ∀ m, constantCoeff (Z m) = 0) (c : H) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp Z (C c + g) = C c + Desingularization.NonarchimedeanAnalysis.Polydisc.comp Z g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, subst_add (hasSubst_of_constantCoeff_zero h0), subst_C]
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {j : ℕ}

def IsBoundedAtRadius (ν : ℝ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : Prop := ∃ C : ℝ, ∀ I, ‖coeff I f‖ * ν ^ I.degree ≤ C

lemma IsBoundedAtRadius.add {ν : ℝ} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : IsBoundedAtRadius ν f) (hg : IsBoundedAtRadius ν g) (hν : 0 ≤ ν) :
    IsBoundedAtRadius ν (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun I => ?_⟩
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * ν ^ I.degree ≤ (‖coeff I f‖ + ‖coeff I g‖) * ν ^ I.degree :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hν _)
    _ ≤ C + D := by rw [add_mul]; exact add_le_add (hC I) (hD I)

lemma IsBoundedAtRadius.mul {ν : ℝ} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : IsBoundedAtRadius ν f) (hg : IsBoundedAtRadius ν g) (hν : 0 < ν) :
    IsBoundedAtRadius ν (f * g) := by
  classical
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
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

lemma isBoundedAtRadius_C (ν : ℝ) (c : H) : IsBoundedAtRadius ν (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  refine ⟨‖c‖, fun I => ?_⟩
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma isBoundedAtRadius_X {ν : ℝ} (hν : 0 ≤ ν) (m : Fin j) : IsBoundedAtRadius ν (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  refine ⟨ν, fun I => ?_⟩
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simp; exact hν
end

section
variable {H : Type u} [NormedField H] {j : ℕ}

lemma map_subtype_injective (K : Subfield H) :
    Function.Injective (MvPowerSeries.map K.subtype : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  intro f g h
  ext I
  have := congrArg (coeff I) h
  simp only [coeff_map] at this
  exact this

lemma exists_lift_of_coeffsMem {R : Type*} [Ring R] (K : Subfield H) (φ : R →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H)
    (h : ∀ r, CoeffsMem K (φ r)) :
    ∃ φ' : R →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K, ∀ r, MvPowerSeries.map K.subtype (φ' r) = φ r := by
  set f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := MvPowerSeries.map K.subtype with hf
  have hinj : Function.Injective f := map_subtype_injective K
  have hr : ∀ r, φ r ∈ f.range := fun r => (coeffsMem_iff_mem_range_map K (φ r)).1 (h r)
  let eqv := RingEquiv.ofBijective f.rangeRestrict ⟨fun a b hab => hinj (by
    simpa using congrArg Subtype.val hab), f.rangeRestrict_surjective⟩
  refine ⟨eqv.symm.toRingHom.comp (φ.codRestrict f.range hr), fun r => ?_⟩
  set q := φ.codRestrict f.range hr r with hq
  have h3 : (f.rangeRestrict (eqv.symm q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) = q := by
    exact congrArg Subtype.val (eqv.apply_symm_apply q)
  rw [RingHom.coe_rangeRestrict] at h3
  exact h3
end

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

import Desingularization.LogResolution.IsometricExtensions.SpanAction
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

noncomputable def toIntegralSeries (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (normValuationSubring P) :=
  fun I => if h : ‖coeff I x‖ ≤ 1 then ⟨coeff I x, mem_normValuationSubring.2 h⟩ else 0

noncomputable abbrev integralInclusion : MvPowerSeries (Fin m) (normValuationSubring P) →+* MvPowerSeries (Fin m) P :=
  MvPowerSeries.map (normValuationSubring P).subtype

noncomputable abbrev mapResidue : MvPowerSeries (Fin m) (normValuationSubring P) →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  MvPowerSeries.map (IsLocalRing.residue (normValuationSubring P))

noncomputable def reduction (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := mapResidue (toIntegralSeries x)

lemma coeff_toIntegralSeries (x : MvPowerSeries (Fin m) P) (I) (h : ‖coeff I x‖ ≤ 1) :
    coeff I (toIntegralSeries x) = ⟨coeff I x, mem_normValuationSubring.2 h⟩ := by
  show (if h : ‖coeff I x‖ ≤ 1 then _ else _) = _
  rw [dif_pos h]

lemma coeff_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) (I) : coeff I (integralInclusion s) = ((coeff I s : normValuationSubring P) : P) := by
  simp [integralInclusion, coeff_map]

lemma integralInclusion_injective {s t : MvPowerSeries (Fin m) (normValuationSubring P)} (h : integralInclusion s = integralInclusion t) : s = t := by
  ext I; have := congrArg (coeff I) h; rw [coeff_integralInclusion, coeff_integralInclusion] at this; exact this

lemma integralInclusion_toIntegralSeries {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) : integralInclusion (toIntegralSeries x) = x := by
  ext I; rw [coeff_integralInclusion, coeff_toIntegralSeries x I (hx I)]

lemma toIntegralSeries_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) : toIntegralSeries (integralInclusion s) = s :=
  integralInclusion_injective (integralInclusion_toIntegralSeries fun I => by rw [coeff_integralInclusion]; exact mem_normValuationSubring.1 (coeff I s).2)

lemma coeffNormLeOne_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) : CoeffNormLeOne (integralInclusion s) := fun I => by
  rw [coeff_integralInclusion]; exact mem_normValuationSubring.1 (coeff I s).2

lemma coeffNormLeOne_iff_exists_integralInclusion {x : MvPowerSeries (Fin m) P} : CoeffNormLeOne x ↔ ∃ s, integralInclusion s = x :=
  ⟨fun h => ⟨_, integralInclusion_toIntegralSeries h⟩, fun ⟨s, hs⟩ => hs ▸ coeffNormLeOne_integralInclusion s⟩

lemma reduction_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) : reduction (integralInclusion s) = mapResidue s := by rw [reduction, toIntegralSeries_integralInclusion]

lemma coeff_reduction {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (I) :
    coeff I (reduction x) = IsLocalRing.residue (normValuationSubring P) ⟨coeff I x, mem_normValuationSubring.2 (hx I)⟩ := by
  rw [reduction, mapResidue, coeff_map, coeff_toIntegralSeries x I (hx I)]

lemma coeffNormLeOne_add {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) : CoeffNormLeOne (x + y) := by
  obtain ⟨s, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hx; obtain ⟨t, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hy
  rw [← map_add]; exact coeffNormLeOne_integralInclusion _

lemma coeffNormLeOne_mul {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) : CoeffNormLeOne (x * y) := by
  obtain ⟨s, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hx; obtain ⟨t, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hy
  rw [← map_mul]; exact coeffNormLeOne_integralInclusion _

lemma coeffNormLeOne_neg {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) : CoeffNormLeOne (-x) := by
  obtain ⟨s, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hx; rw [← map_neg]; exact coeffNormLeOne_integralInclusion _

lemma coeffNormLeOne_sub {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) : CoeffNormLeOne (x - y) := by
  rw [sub_eq_add_neg]; exact coeffNormLeOne_add hx (coeffNormLeOne_neg hy)

lemma coeffNormLeOne_C {c : P} (hc : ‖c‖ ≤ 1) : CoeffNormLeOne (C c : MvPowerSeries (Fin m) P) := by
  have : (C c : MvPowerSeries (Fin m) P) = integralInclusion (C ⟨c, mem_normValuationSubring.2 hc⟩) := by
    ext I; rw [coeff_integralInclusion]; simp only [coeff_C]; split_ifs <;> rfl
  rw [this]; exact coeffNormLeOne_integralInclusion _

lemma coeffNormLeOne_smul {c : P} (hc : ‖c‖ ≤ 1) {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) :
    CoeffNormLeOne (c • x) := by
  rw [smul_eq_C_mul]; exact coeffNormLeOne_mul (coeffNormLeOne_C hc) hx

lemma reduction_add {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) :
    reduction (x + y) = reduction x + reduction y := by
  obtain ⟨s, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hx; obtain ⟨t, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hy
  rw [← map_add, reduction_integralInclusion, reduction_integralInclusion, reduction_integralInclusion, map_add]

lemma reduction_mul {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) :
    reduction (x * y) = reduction x * reduction y := by
  obtain ⟨s, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hx; obtain ⟨t, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hy
  rw [← map_mul, reduction_integralInclusion, reduction_integralInclusion, reduction_integralInclusion, map_mul]

lemma reduction_sub {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) :
    reduction (x - y) = reduction x - reduction y := by
  obtain ⟨s, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hx; obtain ⟨t, rfl⟩ := coeffNormLeOne_iff_exists_integralInclusion.1 hy
  rw [← map_sub, reduction_integralInclusion, reduction_integralInclusion, reduction_integralInclusion, map_sub]

lemma reduction_C {c : P} (hc : ‖c‖ ≤ 1) :
    reduction (C c : MvPowerSeries (Fin m) P) = C (IsLocalRing.residue (normValuationSubring P) ⟨c, mem_normValuationSubring.2 hc⟩) := by
  have : (C c : MvPowerSeries (Fin m) P) = integralInclusion (C ⟨c, mem_normValuationSubring.2 hc⟩) := by
    ext I; rw [coeff_integralInclusion]; simp only [coeff_C]; split_ifs <;> rfl
  rw [this, reduction_integralInclusion, mapResidue, map_C]

lemma reduction_zero : reduction (0 : MvPowerSeries (Fin m) P) = 0 := by
  rw [← map_zero (integralInclusion (P := P) (m := m)), reduction_integralInclusion, map_zero]

lemma reduction_one : reduction (1 : MvPowerSeries (Fin m) P) = 1 := by
  rw [← map_one (integralInclusion (P := P) (m := m)), reduction_integralInclusion, map_one]

lemma reduction_smul {c : P} (hc : ‖c‖ ≤ 1) {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) :
    reduction (c • x) = IsLocalRing.residue (normValuationSubring P) ⟨c, mem_normValuationSubring.2 hc⟩ • reduction x := by
  rw [smul_eq_C_mul, reduction_mul (coeffNormLeOne_C hc) hx, reduction_C hc, smul_eq_C_mul]

lemma reduction_eq_zero_iff {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) :
    reduction x = 0 ↔ ∀ I, ‖coeff I x‖ < 1 := by
  constructor
  · intro h I
    have := congrArg (coeff I) h
    rw [coeff_reduction hx, map_zero, residue_eq_zero_iff_norm_lt_one] at this; exact this
  · intro h; ext I
    rw [coeff_reduction hx, map_zero, residue_eq_zero_iff_norm_lt_one]; exact h I

lemma reduction_eq_iff {x y : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) :
    reduction x = reduction y ↔ ∀ I, ‖coeff I (x - y)‖ < 1 := by
  rw [← reduction_eq_zero_iff (coeffNormLeOne_sub hx hy), reduction_sub hx hy, sub_eq_zero]

lemma exists_norm_coeff_eq_one_of_reduction_ne_zero {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) (h : reduction x ≠ 0) :
    ∃ I, ‖coeff I x‖ = 1 := by
  by_contra hc; push Not at hc
  exact h ((reduction_eq_zero_iff hx).2 fun I => lt_of_le_of_ne (hx I) (hc I))

lemma reduction_aeval {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffNormLeOne (z i))
    (G : MvPolynomial ι (normValuationSubring P)) :
    CoeffNormLeOne (MvPolynomial.aeval z (G.map (normValuationSubring P).subtype)) ∧
    reduction (MvPolynomial.aeval z (G.map (normValuationSubring P).subtype)) =
      MvPolynomial.aeval (fun i => reduction (z i)) (G.map (IsLocalRing.residue (normValuationSubring P))) := by
  have key : MvPolynomial.aeval z (G.map (normValuationSubring P).subtype) =
      integralInclusion (MvPolynomial.eval₂ (C) (fun i => toIntegralSeries (z i)) G) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext a I; simp only [RingHom.comp_apply, coeff_map, coeff_C, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> rfl
    · funext i; exact (integralInclusion_toIntegralSeries (hz i)).symm
  refine ⟨key ▸ coeffNormLeOne_integralInclusion _, ?_⟩
  rw [key, reduction_integralInclusion, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a I; simp only [RingHom.comp_apply, coeff_map, coeff_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> rfl

lemma hasBoundedCoeffs_of_coeffNormLeOne {x : MvPowerSeries (Fin m) P} (hx : CoeffNormLeOne x) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := ⟨1, hx⟩

lemma coeffNormLeOne_iff_supNorm_le_one {x : MvPowerSeries (Fin m) P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) : CoeffNormLeOne x ↔ Desingularization.NonarchimedeanAnalysis.supNorm x ≤ 1 :=
  ⟨fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h, fun h I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx I).trans h⟩

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

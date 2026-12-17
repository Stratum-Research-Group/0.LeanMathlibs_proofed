import Desingularization.SemistableReduction.TaylorPolydiscs.AutomorphismAction
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

noncomputable def liftToValuationSubring (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (normValuationSubring P) :=
  fun I => if h : ‖coeff I x‖ ≤ 1 then ⟨coeff I x, mem_normValuationSubring_iff.2 h⟩ else 0

noncomputable abbrev integralInclusion : MvPowerSeries (Fin m) (normValuationSubring P) →+* MvPowerSeries (Fin m) P :=
  MvPowerSeries.map (normValuationSubring P).subtype

noncomputable abbrev residueMap : MvPowerSeries (Fin m) (normValuationSubring P) →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  MvPowerSeries.map (IsLocalRing.residue (normValuationSubring P))

noncomputable def reduction (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := residueMap (liftToValuationSubring x)

lemma coeff_liftToValuationSubring (x : MvPowerSeries (Fin m) P) (I) (h : ‖coeff I x‖ ≤ 1) :
    coeff I (liftToValuationSubring x) = ⟨coeff I x, mem_normValuationSubring_iff.2 h⟩ := by
  show (if h : ‖coeff I x‖ ≤ 1 then _ else _) = _
  rw [dif_pos h]

lemma coeff_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) (I) : coeff I (integralInclusion s) = ((coeff I s : normValuationSubring P) : P) := by
  simp [integralInclusion, coeff_map]

lemma integralInclusion_injective {s t : MvPowerSeries (Fin m) (normValuationSubring P)} (h : integralInclusion s = integralInclusion t) : s = t := by
  ext I; have := congrArg (coeff I) h; rw [coeff_integralInclusion, coeff_integralInclusion] at this; exact this

lemma integralInclusion_liftToValuationSubring {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) : integralInclusion (liftToValuationSubring x) = x := by
  ext I; rw [coeff_integralInclusion, coeff_liftToValuationSubring x I (hx I)]

lemma liftToValuationSubring_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) : liftToValuationSubring (integralInclusion s) = s :=
  integralInclusion_injective (integralInclusion_liftToValuationSubring fun I => by rw [coeff_integralInclusion]; exact mem_normValuationSubring_iff.1 (coeff I s).2)

lemma coeffsNormLeOne_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) : CoeffsNormLeOne (integralInclusion s) := fun I => by
  rw [coeff_integralInclusion]; exact mem_normValuationSubring_iff.1 (coeff I s).2

lemma coeffsNormLeOne_iff_exists_integralInclusion_eq {x : MvPowerSeries (Fin m) P} : CoeffsNormLeOne x ↔ ∃ s, integralInclusion s = x :=
  ⟨fun h => ⟨_, integralInclusion_liftToValuationSubring h⟩, fun ⟨s, hs⟩ => hs ▸ coeffsNormLeOne_integralInclusion s⟩

lemma reduction_integralInclusion (s : MvPowerSeries (Fin m) (normValuationSubring P)) : reduction (integralInclusion s) = residueMap s := by rw [reduction, liftToValuationSubring_integralInclusion]

lemma coeff_reduction {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (I) :
    coeff I (reduction x) = IsLocalRing.residue (normValuationSubring P) ⟨coeff I x, mem_normValuationSubring_iff.2 (hx I)⟩ := by
  rw [reduction, residueMap, coeff_map, coeff_liftToValuationSubring x I (hx I)]

lemma coeffsNormLeOne_add {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) : CoeffsNormLeOne (x + y) := by
  obtain ⟨s, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hx; obtain ⟨t, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hy
  rw [← map_add]; exact coeffsNormLeOne_integralInclusion _

lemma coeffsNormLeOne_mul {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) : CoeffsNormLeOne (x * y) := by
  obtain ⟨s, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hx; obtain ⟨t, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hy
  rw [← map_mul]; exact coeffsNormLeOne_integralInclusion _

lemma coeffsNormLeOne_neg {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) : CoeffsNormLeOne (-x) := by
  obtain ⟨s, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hx; rw [← map_neg]; exact coeffsNormLeOne_integralInclusion _

lemma coeffsNormLeOne_sub {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) : CoeffsNormLeOne (x - y) := by
  rw [sub_eq_add_neg]; exact coeffsNormLeOne_add hx (coeffsNormLeOne_neg hy)

lemma coeffsNormLeOne_C {c : P} (hc : ‖c‖ ≤ 1) : CoeffsNormLeOne (C c : MvPowerSeries (Fin m) P) := by
  have : (C c : MvPowerSeries (Fin m) P) = integralInclusion (C ⟨c, mem_normValuationSubring_iff.2 hc⟩) := by
    ext I; rw [coeff_integralInclusion]; simp only [coeff_C]; split_ifs <;> rfl
  rw [this]; exact coeffsNormLeOne_integralInclusion _

lemma coeffsNormLeOne_smul {c : P} (hc : ‖c‖ ≤ 1) {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) :
    CoeffsNormLeOne (c • x) := by
  rw [smul_eq_C_mul]; exact coeffsNormLeOne_mul (coeffsNormLeOne_C hc) hx

lemma reduction_add {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) :
    reduction (x + y) = reduction x + reduction y := by
  obtain ⟨s, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hx; obtain ⟨t, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hy
  rw [← map_add, reduction_integralInclusion, reduction_integralInclusion, reduction_integralInclusion, map_add]

lemma reduction_mul {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) :
    reduction (x * y) = reduction x * reduction y := by
  obtain ⟨s, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hx; obtain ⟨t, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hy
  rw [← map_mul, reduction_integralInclusion, reduction_integralInclusion, reduction_integralInclusion, map_mul]

lemma reduction_sub {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) :
    reduction (x - y) = reduction x - reduction y := by
  obtain ⟨s, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hx; obtain ⟨t, rfl⟩ := coeffsNormLeOne_iff_exists_integralInclusion_eq.1 hy
  rw [← map_sub, reduction_integralInclusion, reduction_integralInclusion, reduction_integralInclusion, map_sub]

lemma reduction_C {c : P} (hc : ‖c‖ ≤ 1) :
    reduction (C c : MvPowerSeries (Fin m) P) = C (IsLocalRing.residue (normValuationSubring P) ⟨c, mem_normValuationSubring_iff.2 hc⟩) := by
  have : (C c : MvPowerSeries (Fin m) P) = integralInclusion (C ⟨c, mem_normValuationSubring_iff.2 hc⟩) := by
    ext I; rw [coeff_integralInclusion]; simp only [coeff_C]; split_ifs <;> rfl
  rw [this, reduction_integralInclusion, residueMap, map_C]

lemma reduction_zero : reduction (0 : MvPowerSeries (Fin m) P) = 0 := by
  rw [← map_zero (integralInclusion (P := P) (m := m)), reduction_integralInclusion, map_zero]

lemma reduction_one : reduction (1 : MvPowerSeries (Fin m) P) = 1 := by
  rw [← map_one (integralInclusion (P := P) (m := m)), reduction_integralInclusion, map_one]

lemma reduction_smul {c : P} (hc : ‖c‖ ≤ 1) {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) :
    reduction (c • x) = IsLocalRing.residue (normValuationSubring P) ⟨c, mem_normValuationSubring_iff.2 hc⟩ • reduction x := by
  rw [smul_eq_C_mul, reduction_mul (coeffsNormLeOne_C hc) hx, reduction_C hc, smul_eq_C_mul]

lemma reduction_eq_zero_iff {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) :
    reduction x = 0 ↔ ∀ I, ‖coeff I x‖ < 1 := by
  constructor
  · intro h I
    have := congrArg (coeff I) h
    rw [coeff_reduction hx, map_zero, residue_eq_zero_iff_norm_lt_one] at this; exact this
  · intro h; ext I
    rw [coeff_reduction hx, map_zero, residue_eq_zero_iff_norm_lt_one]; exact h I

lemma reduction_eq_reduction_iff {x y : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (hy : CoeffsNormLeOne y) :
    reduction x = reduction y ↔ ∀ I, ‖coeff I (x - y)‖ < 1 := by
  rw [← reduction_eq_zero_iff (coeffsNormLeOne_sub hx hy), reduction_sub hx hy, sub_eq_zero]

lemma exists_norm_coeff_eq_one_of_reduction_ne_zero {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) (h : reduction x ≠ 0) :
    ∃ I, ‖coeff I x‖ = 1 := by
  by_contra hc; push Not at hc
  exact h ((reduction_eq_zero_iff hx).2 fun I => lt_of_le_of_ne (hx I) (hc I))

lemma reduction_aeval {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, CoeffsNormLeOne (z i))
    (G : MvPolynomial ι (normValuationSubring P)) :
    CoeffsNormLeOne (MvPolynomial.aeval z (G.map (normValuationSubring P).subtype)) ∧
    reduction (MvPolynomial.aeval z (G.map (normValuationSubring P).subtype)) =
      MvPolynomial.aeval (fun i => reduction (z i)) (G.map (IsLocalRing.residue (normValuationSubring P))) := by
  have key : MvPolynomial.aeval z (G.map (normValuationSubring P).subtype) =
      integralInclusion (MvPolynomial.eval₂ (C) (fun i => liftToValuationSubring (z i)) G) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext a I; simp only [RingHom.comp_apply, coeff_map, coeff_C, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> rfl
    · funext i; exact (integralInclusion_liftToValuationSubring (hz i)).symm
  refine ⟨key ▸ coeffsNormLeOne_integralInclusion _, ?_⟩
  rw [key, reduction_integralInclusion, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a I; simp only [RingHom.comp_apply, coeff_map, coeff_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> rfl

lemma isBdd_of_coeffsNormLeOne {x : MvPowerSeries (Fin m) P} (hx : CoeffsNormLeOne x) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := ⟨1, hx⟩

lemma coeffsNormLeOne_iff_supNorm_le_one {x : MvPowerSeries (Fin m) P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) : CoeffsNormLeOne x ↔ Desingularization.NonarchimedeanAnalysis.supNorm x ≤ 1 :=
  ⟨fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h, fun h I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx I).trans h⟩

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

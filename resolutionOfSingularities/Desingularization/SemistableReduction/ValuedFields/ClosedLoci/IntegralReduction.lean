import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SeriesPresentation
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

noncomputable def liftMap (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (divisorRing P) :=
  fun I => if h : ‖coeff I x‖ ≤ 1 then ⟨coeff I x, mem_valuationRing.2 h⟩ else 0

noncomputable abbrev ringInclusion : MvPowerSeries (Fin m) (divisorRing P) →+* MvPowerSeries (Fin m) P :=
  MvPowerSeries.map (divisorRing P).subtype

noncomputable abbrev ringMap : MvPowerSeries (Fin m) (divisorRing P) →+* MvPowerSeries (Fin m) (residue P) :=
  MvPowerSeries.map (IsLocalRing.residue (divisorRing P))

noncomputable def reduction (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (residue P) := ringMap (liftMap x)

lemma coeff_lift (x : MvPowerSeries (Fin m) P) (I) (h : ‖coeff I x‖ ≤ 1) :
    coeff I (liftMap x) = ⟨coeff I x, mem_valuationRing.2 h⟩ := by
  show (if h : ‖coeff I x‖ ≤ 1 then _ else _) = _
  rw [dif_pos h]

lemma coeff_map_integers (s : MvPowerSeries (Fin m) (divisorRing P)) (I) : coeff I (ringInclusion s) = ((coeff I s : divisorRing P) : P) := by
  simp [ringInclusion, coeff_map]

lemma map_integers_injective {s t : MvPowerSeries (Fin m) (divisorRing P)} (h : ringInclusion s = ringInclusion t) : s = t := by
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map_integers, coeff_map_integers] at this
  exact this

lemma map_integers_lift {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) : ringInclusion (liftMap x) = x := by
  ext I
  rw [coeff_map_integers, coeff_lift x I (hx I)]

lemma lift_map_integers (s : MvPowerSeries (Fin m) (divisorRing P)) : liftMap (ringInclusion s) = s :=
  map_integers_injective (map_integers_lift fun I => by rw [coeff_map_integers]; exact mem_valuationRing.1 (coeff I s).2)

lemma isIntegral_map_integers (s : MvPowerSeries (Fin m) (divisorRing P)) : IntegralityCondition (ringInclusion s) := fun I => by
  rw [coeff_map_integers]; exact mem_valuationRing.1 (coeff I s).2

lemma isIntegral_iff {x : MvPowerSeries (Fin m) P} : IntegralityCondition x ↔ ∃ s, ringInclusion s = x :=
  ⟨fun h => ⟨_, map_integers_lift h⟩, fun ⟨s, hs⟩ => hs ▸ isIntegral_map_integers s⟩

lemma reduction_map_integers (s : MvPowerSeries (Fin m) (divisorRing P)) : reduction (ringInclusion s) = ringMap s := by rw [reduction, lift_map_integers]

lemma coeff_reduction {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (I) :
    coeff I (reduction x) = IsLocalRing.residue (divisorRing P) ⟨coeff I x, mem_valuationRing.2 (hx I)⟩ := by
  rw [reduction, ringMap, coeff_map, coeff_lift x I (hx I)]

lemma isIntegral_add {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) : IntegralityCondition (x + y) := by
  obtain ⟨s, rfl⟩ := isIntegral_iff.1 hx
  obtain ⟨t, rfl⟩ := isIntegral_iff.1 hy
  rw [← map_add]
  exact isIntegral_map_integers _

lemma isIntegral_mul {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) : IntegralityCondition (x * y) := by
  obtain ⟨s, rfl⟩ := isIntegral_iff.1 hx
  obtain ⟨t, rfl⟩ := isIntegral_iff.1 hy
  rw [← map_mul]
  exact isIntegral_map_integers _

lemma isIntegral_neg {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) : IntegralityCondition (-x) := by
  obtain ⟨s, rfl⟩ := isIntegral_iff.1 hx
  rw [← map_neg]
  exact isIntegral_map_integers _

lemma isIntegral_sub {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) : IntegralityCondition (x - y) := by
  rw [sub_eq_add_neg]
  exact isIntegral_add hx (isIntegral_neg hy)

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : IntegralityCondition (C c : MvPowerSeries (Fin m) P) := by
  have : (C c : MvPowerSeries (Fin m) P) = ringInclusion (C ⟨c, mem_valuationRing.2 hc⟩) := by
    ext I; rw [coeff_map_integers]; simp only [coeff_C]; split_ifs <;> rfl
  rw [this]
  exact isIntegral_map_integers _

lemma isIntegral_smul {c : P} (hc : ‖c‖ ≤ 1) {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) :
    IntegralityCondition (c • x) := by
  rw [smul_eq_C_mul]
  exact isIntegral_mul (isIntegral_C hc) hx

lemma reduction_add {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) :
    reduction (x + y) = reduction x + reduction y := by
  obtain ⟨s, rfl⟩ := isIntegral_iff.1 hx
  obtain ⟨t, rfl⟩ := isIntegral_iff.1 hy
  rw [← map_add, reduction_map_integers, reduction_map_integers, reduction_map_integers, map_add]

lemma reduction_mul {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) :
    reduction (x * y) = reduction x * reduction y := by
  obtain ⟨s, rfl⟩ := isIntegral_iff.1 hx
  obtain ⟨t, rfl⟩ := isIntegral_iff.1 hy
  rw [← map_mul, reduction_map_integers, reduction_map_integers, reduction_map_integers, map_mul]

lemma reduction_sub {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) :
    reduction (x - y) = reduction x - reduction y := by
  obtain ⟨s, rfl⟩ := isIntegral_iff.1 hx
  obtain ⟨t, rfl⟩ := isIntegral_iff.1 hy
  rw [← map_sub, reduction_map_integers, reduction_map_integers, reduction_map_integers, map_sub]

lemma reduction_C {c : P} (hc : ‖c‖ ≤ 1) :
    reduction (C c : MvPowerSeries (Fin m) P) = C (IsLocalRing.residue (divisorRing P) ⟨c, mem_valuationRing.2 hc⟩) := by
  have : (C c : MvPowerSeries (Fin m) P) = ringInclusion (C ⟨c, mem_valuationRing.2 hc⟩) := by
    ext I; rw [coeff_map_integers]; simp only [coeff_C]; split_ifs <;> rfl
  rw [this, reduction_map_integers, ringMap, map_C]

lemma reduction_zero : reduction (0 : MvPowerSeries (Fin m) P) = 0 := by
  rw [← map_zero (ringInclusion (P := P) (m := m)), reduction_map_integers, map_zero]

lemma reduction_one : reduction (1 : MvPowerSeries (Fin m) P) = 1 := by
  rw [← map_one (ringInclusion (P := P) (m := m)), reduction_map_integers, map_one]

lemma reduction_smul {c : P} (hc : ‖c‖ ≤ 1) {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) :
    reduction (c • x) = IsLocalRing.residue (divisorRing P) ⟨c, mem_valuationRing.2 hc⟩ • reduction x := by
  rw [smul_eq_C_mul, reduction_mul (isIntegral_C hc) hx, reduction_C hc, smul_eq_C_mul]

lemma reduction_eq_zero_iff {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) :
    reduction x = 0 ↔ ∀ I, ‖coeff I x‖ < 1 := by
  constructor
  · intro h I
    have := congrArg (coeff I) h
    rw [coeff_reduction hx, map_zero, residue_eq_zero_iff] at this
    exact this
  · intro h
    ext I
    rw [coeff_reduction hx, map_zero, residue_eq_zero_iff]
    exact h I

lemma reduction_eq_iff {x y : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (hy : IntegralityCondition y) :
    reduction x = reduction y ↔ ∀ I, ‖coeff I (x - y)‖ < 1 := by
  rw [← reduction_eq_zero_iff (isIntegral_sub hx hy), reduction_sub hx hy, sub_eq_zero]

lemma reduction_ne_zero {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) (h : reduction x ≠ 0) :
    ∃ I, ‖coeff I x‖ = 1 := by
  by_contra hc
  push Not at hc
  exact h ((reduction_eq_zero_iff hx).2 fun I => lt_of_le_of_ne (hx I) (hc I))

lemma reduction_aeval {ι : Type*} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, IntegralityCondition (z i))
    (G : MvPolynomial ι (divisorRing P)) :
    IntegralityCondition (MvPolynomial.aeval z (G.map (divisorRing P).subtype)) ∧
    reduction (MvPolynomial.aeval z (G.map (divisorRing P).subtype)) =
      MvPolynomial.aeval (fun i => reduction (z i)) (G.map (IsLocalRing.residue (divisorRing P))) := by
  have key : MvPolynomial.aeval z (G.map (divisorRing P).subtype) =
      ringInclusion (MvPolynomial.eval₂ (C) (fun i => liftMap (z i)) G) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext a I; simp only [RingHom.comp_apply, coeff_map, coeff_C, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> rfl
    · funext i; exact (map_integers_lift (hz i)).symm
  refine ⟨key ▸ isIntegral_map_integers _, ?_⟩
  rw [key, reduction_map_integers, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a I; simp only [RingHom.comp_apply, coeff_map, coeff_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> rfl

lemma isBounded_of_isIntegral {x : MvPowerSeries (Fin m) P} (hx : IntegralityCondition x) : IsBounded x := ⟨1, hx⟩

lemma isIntegral_iff_supNorm_le_one {x : MvPowerSeries (Fin m) P} (hx : IsBounded x) : IntegralityCondition x ↔ supNorm x ≤ 1 :=
  ⟨fun h => supNorm_le zero_le_one h, fun h I => (norm_coeff_le_supNorm hx I).trans h⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ResidueReduction
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M) {e : ℕ} (s : Fin e → M)

abbrev FunctionField (K' : Subfield M) (e : ℕ) : Type u := FractionRing (MvPolynomial (Fin e) (localField K'))

structure GeneratorSystem : Prop where
  hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖
  hs1 : ∀ i, ‖s i‖ ≤ 1

variable {K' s}

lemma GeneratorSystem.isIntegralPolynomial_of_mem_unitBall (H : GeneratorSystem K' s) (a : MvPolynomial (Fin e) K') (h : ‖aeval s a‖ ≤ 1) : IntegralPart K' a :=
  fun I => (coeff_le_eval K' s H.hs a I).trans h

lemma GeneratorSystem.norm_eval_le_one (H : GeneratorSystem K' s) {a : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) : ‖aeval s a‖ ≤ 1 :=
  eval_le K' s H.hs1 a zero_le_one ha

lemma GeneratorSystem.reduction_eq_zero_iff (H : GeneratorSystem K' s) {a : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) :
    reduction K' a = 0 ↔ ‖aeval s a‖ < 1 := by
  constructor
  · intro h; apply eval_lt_one K' s H.hs1; intro I
    have := congrArg (fun q => q.coeff I) h; simp only [coeff_residueMap, MvPolynomial.coeff_zero_apply] at this
    exact (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction_eq_zero_iff K' _ (ha I)).1 this
  · intro h; ext I; rw [coeff_residueMap, MvPolynomial.coeff_zero_apply]
    exact (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction_eq_zero_iff K' _ (ha I)).2 (lt_of_le_of_lt (coeff_le_eval K' s H.hs a I) h)

lemma GeneratorSystem.norm_eq_one_iff (H : GeneratorSystem K' s) (a : MvPolynomial (Fin e) K') :
    ‖aeval s a‖ = 1 ↔ IntegralPart K' a ∧ reduction K' a ≠ 0 := by
  constructor
  · intro h
    have ha := H.isIntegralPolynomial_of_mem_unitBall a h.le
    refine ⟨ha, fun h0 => ?_⟩
    have := (H.reduction_eq_zero_iff ha).1 h0; linarith
  · rintro ⟨ha, h0⟩
    exact le_antisymm (H.norm_eval_le_one ha) (not_lt.1 fun hlt => h0 ((H.reduction_eq_zero_iff ha).2 hlt))

lemma GeneratorSystem.eq_zero_of_eval_eq_zero (H : GeneratorSystem K' s) (a : MvPolynomial (Fin e) K') (h : aeval s a = 0) : a = 0 := by
  ext I
  have := coeff_le_eval K' s H.hs a I
  rw [h, norm_zero] at this
  have h0 : ((a.coeff I : K') : M) = 0 := norm_le_zero_iff.1 this
  rw [MvPolynomial.coeff_zero_apply]; exact_mod_cast h0

variable (K' e) in
noncomputable abbrev fractionalPart : MvPolynomial (Fin e) (localField K') →+* FunctionField K' e := algebraMap _ _

lemma normalizedLift_ne_zero {q : MvPolynomial (Fin e) (localField K')} (hq : q ≠ 0) : fractionalPart K' e q ≠ 0 :=
  fun h => hq (IsFractionRing.injective _ (FunctionField K' e) (h.trans (map_zero (fractionalPart K' e)).symm))

variable (K' s) in
def MemScalars (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', IntegralPart K' a ∧ ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

variable (K' s) in
def MemBaseField (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

lemma eval_ne_zero {h : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) : aeval s h ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hh; exact zero_ne_one hh

lemma GeneratorSystem.residueProj_wellDefined (H : GeneratorSystem K' s) {a h a' h' : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (ha' : IntegralPart K' a')
    (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1)
    (heq : aeval s a / aeval s h = aeval s a' / aeval s h') :
    fractionalPart K' e (reduction K' a) / fractionalPart K' e (reduction K' h) = fractionalPart K' e (reduction K' a') / fractionalPart K' e (reduction K' h') := by
  have hi := (H.norm_eq_one_iff h).1 hh; have hi' := (H.norm_eq_one_iff h').1 hh'
  rw [div_eq_div_iff (eval_ne_zero hh) (eval_ne_zero hh')] at heq
  have h0 : a * h' - a' * h = 0 := H.eq_zero_of_eval_eq_zero _ (by rw [map_sub, map_mul, map_mul, heq, sub_self])
  have h1 : reduction K' a * reduction K' h' = reduction K' a' * reduction K' h := by
    rw [← reduction_map_mul K' ha hi'.1, ← reduction_map_mul K' ha' hi.1, sub_eq_zero.1 h0]
  rw [div_eq_div_iff (normalizedLift_ne_zero hi.2) (normalizedLift_ne_zero hi'.2), ← map_mul, ← map_mul, h1]

variable (K' s) in
noncomputable def radius (x : M) : FunctionField K' e := by
  classical
  exact if hx : MemScalars K' s x then
    fractionalPart K' e (reduction K' hx.choose) / fractionalPart K' e (reduction K' hx.choose_spec.choose) else 0

lemma GeneratorSystem.residueProj_spec (H : GeneratorSystem K' s) {x : M} {a h : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a)
    (hh : ‖aeval s h‖ = 1) (hx : x = aeval s a / aeval s h) :
    radius K' s x = fractionalPart K' e (reduction K' a) / fractionalPart K' e (reduction K' h) := by
  have hin : MemScalars K' s x := ⟨a, h, ha, hh, hx⟩
  rw [radius, dif_pos hin]
  obtain ⟨h1, h2, h3⟩ := hin.choose_spec.choose_spec
  exact H.residueProj_wellDefined h1 ha h2 hh (h3.symm.trans hx)

lemma norm_one_mul {h h' : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1) :
    ‖aeval s (h * h')‖ = 1 := by rw [map_mul, norm_mul, hh, hh', one_mul]

lemma GeneratorSystem.mem_unitBall_add (H : GeneratorSystem K' s) {x x' : M} (hx : MemScalars K' s x) (hx' : MemScalars K' s x') :
    MemScalars K' s (x + x') ∧ radius K' s (x + x') = radius K' s x + radius K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_eq_one_iff h).1 hh; have hi' := (H.norm_eq_one_iff h').1 hh'
  have hA : IntegralPart K' (a * h' + a' * h) := hasIntegralCoeffs_add K' (hasIntegralCoeffs_mul K' ha hi'.1) (hasIntegralCoeffs_mul K' ha' hi.1)
  have heq : aeval s a / aeval s h + aeval s a' / aeval s h' =
      aeval s (a * h' + a' * h) / aeval s (h * h') := by
    rw [div_add_div _ _ (eval_ne_zero hh) (eval_ne_zero hh')]; simp only [map_add, map_mul]; ring
  refine ⟨⟨_, _, hA, norm_one_mul hh hh', heq⟩, ?_⟩
  rw [H.residueProj_spec hA (norm_one_mul hh hh') heq, H.residueProj_spec ha hh rfl, H.residueProj_spec ha' hh' rfl,
    reduction_map_add K' (hasIntegralCoeffs_mul K' ha hi'.1) (hasIntegralCoeffs_mul K' ha' hi.1), reduction_map_mul K' ha hi'.1,
    reduction_map_mul K' ha' hi.1, reduction_map_mul K' hi.1 hi'.1]
  have h1 := normalizedLift_ne_zero (K' := K') hi.2; have h2 := normalizedLift_ne_zero (K' := K') hi'.2
  simp only [map_add, map_mul]
  field_simp

lemma GeneratorSystem.mem_unitBall_mul (H : GeneratorSystem K' s) {x x' : M} (hx : MemScalars K' s x) (hx' : MemScalars K' s x') :
    MemScalars K' s (x * x') ∧ radius K' s (x * x') = radius K' s x * radius K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_eq_one_iff h).1 hh; have hi' := (H.norm_eq_one_iff h').1 hh'
  have heq : aeval s a / aeval s h * (aeval s a' / aeval s h') =
      aeval s (a * a') / aeval s (h * h') := by
    rw [div_mul_div_comm]; simp [map_mul]
  refine ⟨⟨_, _, hasIntegralCoeffs_mul K' ha ha', norm_one_mul hh hh', heq⟩, ?_⟩
  rw [H.residueProj_spec (hasIntegralCoeffs_mul K' ha ha') (norm_one_mul hh hh') heq, H.residueProj_spec ha hh rfl,
    H.residueProj_spec ha' hh' rfl, reduction_map_mul K' ha ha', reduction_map_mul K' hi.1 hi'.1]
  simp only [map_mul]
  rw [div_mul_div_comm]

lemma GeneratorSystem.mem_unitBall_of_polynomial (H : GeneratorSystem K' s) {a : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) :
    MemScalars K' s (aeval s a) ∧ radius K' s (aeval s a) = fractionalPart K' e (reduction K' a) := by
  have h1 : ‖aeval s (1 : MvPolynomial (Fin e) K')‖ = 1 := by simp
  have heq : aeval s a = aeval s a / aeval s (1 : MvPolynomial (Fin e) K') := by simp
  refine ⟨⟨a, 1, ha, h1, heq⟩, ?_⟩
  rw [H.residueProj_spec ha h1 heq]
  have : reduction K' (1 : MvPolynomial (Fin e) K') = 1 := by
    rw [← map_one (map (valuationRing K').subtype), reduction_map, map_one]
  rw [this, map_one, div_one]

lemma isIntegralPolynomial_zero : IntegralPart K' (0 : MvPolynomial (Fin e) K') := fun I => by simp

lemma isIntegralPolynomial_one : IntegralPart K' (1 : MvPolynomial (Fin e) K') := by
  rw [← map_one (map (valuationRing K').subtype)]; exact hasIntegralCoeffs_map K' _

lemma GeneratorSystem.mem_unitBall_zero (H : GeneratorSystem K' s) : MemScalars K' s 0 ∧ radius K' s 0 = 0 := by
  have := H.mem_unitBall_of_polynomial (isIntegralPolynomial_zero (K' := K') (e := e))
  rw [map_zero] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reduction K' (0 : MvPolynomial (Fin e) K') = 0 by ext I; simp [coeff_residueMap, residueMap_zero], map_zero]

lemma GeneratorSystem.mem_unitBall_one (H : GeneratorSystem K' s) : MemScalars K' s 1 ∧ radius K' s 1 = 1 := by
  have := H.mem_unitBall_of_polynomial (isIntegralPolynomial_one (K' := K') (e := e))
  rw [map_one] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reduction K' (1 : MvPolynomial (Fin e) K') = 1 by
    rw [← map_one (map (valuationRing K').subtype), reduction_map, map_one], map_one]

lemma GeneratorSystem.mem_unitBall_neg (H : GeneratorSystem K' s) {x : M} (hx : MemScalars K' s x) :
    MemScalars K' s (-x) ∧ radius K' s (-x) = - radius K' s x := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have ha' : IntegralPart K' (-a) := fun I => by simpa using ha I
  have heq : -(aeval s a / aeval s h) = aeval s (-a) / aeval s h := by simp [neg_div]
  refine ⟨⟨_, _, ha', hh, heq⟩, ?_⟩
  rw [H.residueProj_spec ha' hh heq, H.residueProj_spec ha hh rfl]
  have : reduction K' (-a) = - reduction K' a := by
    obtain ⟨b, rfl⟩ := exists_lift_of_integral K' a ha
    rw [← map_neg, reduction_map, reduction_map, map_neg]
  rw [this, map_neg, neg_div]

lemma GeneratorSystem.mem_unitBall_sub (H : GeneratorSystem K' s) {x x' : M} (hx : MemScalars K' s x) (hx' : MemScalars K' s x') :
    MemScalars K' s (x - x') ∧ radius K' s (x - x') = radius K' s x - radius K' s x' := by
  have h1 := H.mem_unitBall_neg hx'
  have h2 := H.mem_unitBall_add hx h1.1
  rw [← sub_eq_add_neg, h1.2, ← sub_eq_add_neg] at h2; exact h2

lemma GeneratorSystem.mem_unitBall_pow (H : GeneratorSystem K' s) {x : M} (hx : MemScalars K' s x) (n : ℕ) :
    MemScalars K' s (x ^ n) ∧ radius K' s (x ^ n) = radius K' s x ^ n := by
  induction n with
  | zero => simpa using H.mem_unitBall_one
  | succ n ih =>
    have := H.mem_unitBall_mul ih.1 hx
    rw [← pow_succ, ih.2, ← pow_succ] at this; exact this

lemma GeneratorSystem.norm_le_one_of_mem_unitBall (H : GeneratorSystem K' s) {x : M} (hx : MemScalars K' s x) : ‖x‖ ≤ 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  rw [norm_div, hh, div_one]; exact H.norm_eval_le_one ha

lemma GeneratorSystem.residueProj_eq_zero_iff (H : GeneratorSystem K' s) {x : M} (hx : MemScalars K' s x) : radius K' s x = 0 ↔ ‖x‖ < 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have hi := (H.norm_eq_one_iff h).1 hh
  rw [H.residueProj_spec ha hh rfl, div_eq_zero_iff, norm_div, hh, div_one, ← H.reduction_eq_zero_iff ha]
  constructor
  · rintro (h0 | h0)
    · exact IsFractionRing.injective _ (FunctionField K' e) (h0.trans (map_zero (fractionalPart K' e)).symm)
    · exact absurd h0 (normalizedLift_ne_zero hi.2)
  · intro h0; left; rw [h0, map_zero]

lemma GeneratorSystem.residueProj_surjective (H : GeneratorSystem K' s) (y : FunctionField K' e) : ∃ x, MemScalars K' s x ∧ radius K' s x = y := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) (localField K')) y
  obtain ⟨a, ha, hra, -⟩ := exists_lift K' n
  obtain ⟨h, hh, hrh, -⟩ := exists_lift K' d
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have h1 : ‖aeval s h‖ = 1 := (H.norm_eq_one_iff h).2 ⟨hh, by rw [hrh]; exact hd0⟩
  exact ⟨_, ⟨a, h, ha, h1, rfl⟩, by rw [H.residueProj_spec ha h1 rfl, hra, hrh]⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

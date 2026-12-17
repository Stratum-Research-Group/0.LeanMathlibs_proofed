import Mathlib

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.Reduction

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

variable (Q) in
noncomputable abbrev unitBall : ValuationSubring Q := (NormedField.valuation (K := Q)).valuationSubring

variable (Q) in
abbrev residueField : Type u := IsLocalRing.ResidueField (unitBall Q)

theorem mem_unitBall {x : Q} : x ∈ unitBall Q ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

theorem norm_coe_unitBall_le_one (a : unitBall Q) : ‖(a : Q)‖ ≤ 1 := mem_unitBall.1 a.2

theorem residue_eq_zero_iff (a : unitBall Q) : IsLocalRing.residue (unitBall Q) a = 0 ↔ ‖(a : Q)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra hlt
    have h1 : ‖(a : Q)‖ = 1 := le_antisymm (norm_coe_unitBall_le_one a) (not_lt.1 hlt)
    have ha0 : (a : Q) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hinv : (a : Q)⁻¹ ∈ unitBall Q := mem_unitBall.2 (by rw [norm_inv, h1, inv_one])
    have hm : a * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ ha0])
    exact h ⟨⟨a, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩
  · intro hlt hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h1 : ((a * b : unitBall Q) : Q) = 1 := by rw [hb]; rfl
    have : ‖((a * b : unitBall Q) : Q)‖ < 1 := by
      show ‖(a : Q) * (b : Q)‖ < 1
      rw [norm_mul]
      calc ‖(a : Q)‖ * ‖(b : Q)‖ ≤ ‖(a : Q)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_coe_unitBall_le_one b) (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    rw [h1, norm_one] at this
    exact lt_irrefl _ this

theorem residue_ne_zero_iff (a : unitBall Q) : IsLocalRing.residue (unitBall Q) a ≠ 0 ↔ ‖(a : Q)‖ = 1 := by
  rw [Ne, residue_eq_zero_iff, not_lt]
  exact ⟨fun h => le_antisymm (norm_coe_unitBall_le_one a) h, fun h => h.ge⟩

variable {σ : Type*}

def HasIntegralCoeffs (f : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

open Classical in
noncomputable def liftToUnitBall (f : MvPowerSeries σ Q) : MvPowerSeries σ (unitBall Q) :=
  fun I => if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, mem_unitBall.2 h⟩ else 0

theorem coeff_liftToUnitBall (f : MvPowerSeries σ Q) (I : σ →₀ ℕ) (h : ‖coeff I f‖ ≤ 1) :
    ((coeff I (liftToUnitBall f) : unitBall Q) : Q) = coeff I f := by
  show ((if h : ‖coeff I f‖ ≤ 1 then (⟨coeff I f, mem_unitBall.2 h⟩ : unitBall Q) else 0 : unitBall Q) : Q) = _
  rw [dif_pos h]

theorem map_subtype_liftToUnitBall {f : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) : map (unitBall Q).subtype (liftToUnitBall f) = f := by
  ext I
  rw [coeff_map]
  exact coeff_liftToUnitBall f I (hf I)

theorem hasIntegralCoeffs_map_subtype (g : MvPowerSeries σ (unitBall Q)) : HasIntegralCoeffs (map (unitBall Q).subtype g) := by
  intro I
  rw [coeff_map]
  exact norm_coe_unitBall_le_one _

theorem liftToUnitBall_map_subtype (g : MvPowerSeries σ (unitBall Q)) : liftToUnitBall (map (unitBall Q).subtype g) = g := by
  ext I
  rw [coeff_liftToUnitBall _ _ (hasIntegralCoeffs_map_subtype g I), coeff_map]
  rfl

noncomputable def reduction (f : MvPowerSeries σ Q) : MvPowerSeries σ (residueField Q) :=
  map (IsLocalRing.residue (unitBall Q)) (liftToUnitBall f)

theorem reduction_map_subtype (g : MvPowerSeries σ (unitBall Q)) :
    reduction (map (unitBall Q).subtype g) = map (IsLocalRing.residue (unitBall Q)) g := by
  rw [reduction, liftToUnitBall_map_subtype]

theorem hasIntegralCoeffs_add {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : HasIntegralCoeffs (f + g) := by
  rw [← map_subtype_liftToUnitBall hf, ← map_subtype_liftToUnitBall hg, ← map_add]; exact hasIntegralCoeffs_map_subtype _

theorem hasIntegralCoeffs_sub {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : HasIntegralCoeffs (f - g) := by
  rw [← map_subtype_liftToUnitBall hf, ← map_subtype_liftToUnitBall hg, ← map_sub]; exact hasIntegralCoeffs_map_subtype _

theorem hasIntegralCoeffs_mul {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : HasIntegralCoeffs (f * g) := by
  rw [← map_subtype_liftToUnitBall hf, ← map_subtype_liftToUnitBall hg, ← map_mul]; exact hasIntegralCoeffs_map_subtype _

theorem reduction_add {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : reduction (f + g) = reduction f + reduction g := by
  rw [← map_subtype_liftToUnitBall hf, ← map_subtype_liftToUnitBall hg, ← map_add, reduction_map_subtype, reduction_map_subtype, reduction_map_subtype, map_add]

theorem reduction_sub {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : reduction (f - g) = reduction f - reduction g := by
  rw [← map_subtype_liftToUnitBall hf, ← map_subtype_liftToUnitBall hg, ← map_sub, reduction_map_subtype, reduction_map_subtype, reduction_map_subtype, map_sub]

theorem reduction_mul {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : reduction (f * g) = reduction f * reduction g := by
  rw [← map_subtype_liftToUnitBall hf, ← map_subtype_liftToUnitBall hg, ← map_mul, reduction_map_subtype, reduction_map_subtype, reduction_map_subtype, map_mul]

theorem coeff_reduction {f : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (I : σ →₀ ℕ) :
    coeff I (reduction f) = IsLocalRing.residue (unitBall Q) ⟨coeff I f, mem_unitBall.2 (hf I)⟩ := by
  rw [reduction, coeff_map]
  congr 1
  exact Subtype.ext (coeff_liftToUnitBall f I (hf I))

theorem reduction_eq_zero_iff {f : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) : reduction f = 0 ↔ ∀ I, ‖coeff I f‖ < 1 := by
  constructor
  · intro h I
    have := congrArg (coeff I) h
    rw [coeff_reduction hf, map_zero, residue_eq_zero_iff] at this
    exact this
  · intro h
    ext I
    rw [coeff_reduction hf, map_zero, residue_eq_zero_iff]
    exact h I

theorem reduction_ne_zero_iff {f : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) : reduction f ≠ 0 ↔ ∃ I, ‖coeff I f‖ = 1 := by
  rw [Ne, reduction_eq_zero_iff hf]
  push_neg
  exact ⟨fun ⟨I, h⟩ => ⟨I, le_antisymm (hf I) h⟩, fun ⟨I, h⟩ => ⟨I, h.ge⟩⟩

theorem hasIntegralCoeffs_of_norm_coeff_sub_lt_one {f g : MvPowerSeries σ Q} (hg : HasIntegralCoeffs g) (h : ∀ I, ‖coeff I (f - g)‖ < 1) :
    HasIntegralCoeffs f := by
  intro I
  have : coeff I f = coeff I (f - g) + coeff I g := by rw [map_sub]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h I).le (hg I))

theorem reduction_eq_of_norm_coeff_sub_lt_one {f g : MvPowerSeries σ Q} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g)
    (h : ∀ I, ‖coeff I (f - g)‖ < 1) : reduction f = reduction g := by
  have := (reduction_eq_zero_iff (hasIntegralCoeffs_sub hf hg)).2 h
  rw [reduction_sub hf hg, sub_eq_zero] at this
  exact this

theorem reduction_C (c : unitBall Q) :
    reduction (C (c : Q) : MvPowerSeries σ Q) = C (IsLocalRing.residue (unitBall Q) c) := by
  have : (C (c : Q) : MvPowerSeries σ Q) = map (unitBall Q).subtype (C c) := by rw [map_C]; rfl
  rw [this, reduction_map_subtype, map_C]

end Desingularization.NilpotentDerivations.Reduction

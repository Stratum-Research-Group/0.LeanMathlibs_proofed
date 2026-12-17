import Mathlib
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

variable (Q) in
noncomputable abbrev valuationSubring : ValuationSubring Q := (NormedField.valuation (K := Q)).valuationSubring

variable (Q) in
abbrev extensionField : Type u := IsLocalRing.ResidueField (valuationSubring Q)

theorem mem_integers {x : Q} : x ∈ valuationSubring Q ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

theorem norm_le_of_mem_integers (a : valuationSubring Q) : ‖(a : Q)‖ ≤ 1 := mem_integers.1 a.2

theorem residue_eq_zero_iff (a : valuationSubring Q) : IsLocalRing.residue (valuationSubring Q) a = 0 ↔ ‖(a : Q)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra hlt
    have h1 : ‖(a : Q)‖ = 1 := le_antisymm (norm_le_of_mem_integers a) (not_lt.1 hlt)
    have ha0 : (a : Q) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hinv : (a : Q)⁻¹ ∈ valuationSubring Q := mem_integers.2 (by rw [norm_inv, h1, inv_one])
    have hm : a * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ ha0])
    exact h ⟨⟨a, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩
  · intro hlt hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h1 : ((a * b : valuationSubring Q) : Q) = 1 := by rw [hb]; rfl
    have : ‖((a * b : valuationSubring Q) : Q)‖ < 1 := by
      show ‖(a : Q) * (b : Q)‖ < 1
      rw [norm_mul]
      calc ‖(a : Q)‖ * ‖(b : Q)‖ ≤ ‖(a : Q)‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_le_of_mem_integers b) (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    rw [h1, norm_one] at this
    exact lt_irrefl _ this

theorem residue_ne_zero_iff (a : valuationSubring Q) : IsLocalRing.residue (valuationSubring Q) a ≠ 0 ↔ ‖(a : Q)‖ = 1 := by
  rw [Ne, residue_eq_zero_iff, not_lt]
  exact ⟨fun h => le_antisymm (norm_le_of_mem_integers a) h, fun h => h.ge⟩

variable {σ : Type*}

def IntegralSubring (f : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

open Classical in
noncomputable def lift (f : MvPowerSeries σ Q) : MvPowerSeries σ (valuationSubring Q) :=
  fun I => if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, mem_integers.2 h⟩ else 0

theorem coeff_lift (f : MvPowerSeries σ Q) (I : σ →₀ ℕ) (h : ‖coeff I f‖ ≤ 1) :
    ((coeff I (lift f) : valuationSubring Q) : Q) = coeff I f := by
  show ((if h : ‖coeff I f‖ ≤ 1 then (⟨coeff I f, mem_integers.2 h⟩ : valuationSubring Q) else 0 : valuationSubring Q) : Q) = _
  rw [dif_pos h]

theorem map_lift {f : MvPowerSeries σ Q} (hf : IntegralSubring f) : map (valuationSubring Q).subtype (lift f) = f := by
  ext I
  rw [coeff_map]
  exact coeff_lift f I (hf I)

theorem isInteger_map (g : MvPowerSeries σ (valuationSubring Q)) : IntegralSubring (map (valuationSubring Q).subtype g) := by
  intro I
  rw [coeff_map]
  exact norm_le_of_mem_integers _

theorem lift_map (g : MvPowerSeries σ (valuationSubring Q)) : lift (map (valuationSubring Q).subtype g) = g := by
  ext I
  rw [coeff_lift _ _ (isInteger_map g I), coeff_map]
  rfl

noncomputable def reduction (f : MvPowerSeries σ Q) : MvPowerSeries σ (extensionField Q) :=
  map (IsLocalRing.residue (valuationSubring Q)) (lift f)

theorem reduction_map (g : MvPowerSeries σ (valuationSubring Q)) :
    reduction (map (valuationSubring Q).subtype g) = map (IsLocalRing.residue (valuationSubring Q)) g := by
  rw [reduction, lift_map]

theorem isIntegral_add {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g) : IntegralSubring (f + g) := by
  rw [← map_lift hf, ← map_lift hg, ← map_add]; exact isInteger_map _

theorem isInteger_sub {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g) : IntegralSubring (f - g) := by
  rw [← map_lift hf, ← map_lift hg, ← map_sub]; exact isInteger_map _

theorem isInteger_mul {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g) : IntegralSubring (f * g) := by
  rw [← map_lift hf, ← map_lift hg, ← map_mul]; exact isInteger_map _

theorem reduction_add {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g) : reduction (f + g) = reduction f + reduction g := by
  rw [← map_lift hf, ← map_lift hg, ← map_add, reduction_map, reduction_map, reduction_map, map_add]

theorem reduction_sub {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g) : reduction (f - g) = reduction f - reduction g := by
  rw [← map_lift hf, ← map_lift hg, ← map_sub, reduction_map, reduction_map, reduction_map, map_sub]

theorem reduction_mul {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g) : reduction (f * g) = reduction f * reduction g := by
  rw [← map_lift hf, ← map_lift hg, ← map_mul, reduction_map, reduction_map, reduction_map, map_mul]

theorem coeff_reduction {f : MvPowerSeries σ Q} (hf : IntegralSubring f) (I : σ →₀ ℕ) :
    coeff I (reduction f) = IsLocalRing.residue (valuationSubring Q) ⟨coeff I f, mem_integers.2 (hf I)⟩ := by
  rw [reduction, coeff_map]
  congr 1
  exact Subtype.ext (coeff_lift f I (hf I))

theorem reduction_eq_zero_iff {f : MvPowerSeries σ Q} (hf : IntegralSubring f) : reduction f = 0 ↔ ∀ I, ‖coeff I f‖ < 1 := by
  constructor
  · intro h I
    have := congrArg (coeff I) h
    rw [coeff_reduction hf, map_zero, residue_eq_zero_iff] at this
    exact this
  · intro h
    ext I
    rw [coeff_reduction hf, map_zero, residue_eq_zero_iff]
    exact h I

theorem reduction_ne_zero_iff {f : MvPowerSeries σ Q} (hf : IntegralSubring f) : reduction f ≠ 0 ↔ ∃ I, ‖coeff I f‖ = 1 := by
  rw [Ne, reduction_eq_zero_iff hf]
  push_neg
  exact ⟨fun ⟨I, h⟩ => ⟨I, le_antisymm (hf I) h⟩, fun ⟨I, h⟩ => ⟨I, h.ge⟩⟩

theorem isInteger_of_lt {f g : MvPowerSeries σ Q} (hg : IntegralSubring g) (h : ∀ I, ‖coeff I (f - g)‖ < 1) :
    IntegralSubring f := by
  intro I
  have : coeff I f = coeff I (f - g) + coeff I g := by rw [map_sub]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h I).le (hg I))

theorem reduction_eq_of_lt {f g : MvPowerSeries σ Q} (hf : IntegralSubring f) (hg : IntegralSubring g)
    (h : ∀ I, ‖coeff I (f - g)‖ < 1) : reduction f = reduction g := by
  have := (reduction_eq_zero_iff (isInteger_sub hf hg)).2 h
  rw [reduction_sub hf hg, sub_eq_zero] at this
  exact this

theorem reduction_C (c : valuationSubring Q) :
    reduction (C (c : Q) : MvPowerSeries σ Q) = C (IsLocalRing.residue (valuationSubring Q) c) := by
  have : (C (c : Q) : MvPowerSeries σ Q) = map (valuationSubring Q).subtype (C c) := by rw [map_C]; rfl
  rw [this, reduction_map, map_C]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

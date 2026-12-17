import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffwiseMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_nonunitsIn_right {R : Subalgebra vk.integer K} {x y : K} (hx : x ∈ nonunitsIn R) (hy : y ∈ R) : x * y ∈ nonunitsIn R := by
  refine ⟨R.mul_mem hx.1 hy, fun h => hx.2 ⟨hx.1, fun h0 => h.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have hy0 : y ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  have : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [this]; exact R.mul_mem hy h.2.2

theorem mul_mem_nonunitsIn_left {R : Subalgebra vk.integer K} {x y : K} (hy : y ∈ R) (hx : x ∈ nonunitsIn R) : y * x ∈ nonunitsIn R := by
  rw [mul_comm]; exact mul_mem_nonunitsIn_right hx hy

theorem mem_nonunitsIn_iff_mem_span (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {x : K} :
    x ∈ nonunitsIn R ↔ x ∈ Submodule.span R (nonunitsIn R) := by
  have := hB.nonU_add hR
  unfold span at this
  constructor
  · intro h; exact Submodule.subset_span h
  · intro h; rw [← this]; exact h

theorem add_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {x y : K} (hx : x ∈ nonunitsIn R) (hy : y ∈ nonunitsIn R) :
    x + y ∈ nonunitsIn R := by
  rw [mem_nonunitsIn_iff_mem_span hB hR] at hx hy ⊢; exact Submodule.add_mem _ hx hy

theorem sum_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {β : Type*} (s : Finset β) (f : β → K)
    (h : ∀ b ∈ s, f b ∈ nonunitsIn R) : ∑ b ∈ s, f b ∈ nonunitsIn R := by
  rw [mem_nonunitsIn_iff_mem_span hB hR]; exact Submodule.sum_mem _ fun b hb => (mem_nonunitsIn_iff_mem_span hB hR).mp (h b hb)

theorem hasCoeffsIn_nonunitsIn_mul (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {ι : Type}
    {F G : MvPowerSeries ι K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (nonunitsIn R) G) : HasCoeffsIn (nonunitsIn R) (F * G) := by
  have h := hA.coefIn_mul (S := nonunitsIn R) hF (by rw [hB.nonU_add hR]; exact hG)
  rwa [hB.nonU_add hR] at h

theorem hasCoeffsIn_of_hasCoeffsIn_nonunitsIn {R : Subalgebra vk.integer K} {ι : Type} {F : MvPowerSeries ι K} (h : HasCoeffsIn (nonunitsIn R) F) :
    HasCoeffsIn (R : Set K) F := fun d => (h d).1

theorem coeff_mul_mem_nonunitsIn_of_ne_zero (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {ι : Type} {M : Type*} [AddMonoid M]
    (π : (ι →₀ ℕ) →+ M) {F G : MvPowerSeries ι K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G)
    (hF' : ∀ d, π d ≠ 0 → coeff d F ∈ nonunitsIn R) (hG' : ∀ d, π d ≠ 0 → coeff d G ∈ nonunitsIn R) :
    ∀ d, π d ≠ 0 → coeff d (F * G) ∈ nonunitsIn R := by
  classical
  intro d hd
  rw [coeff_mul]
  apply sum_mem_nonunitsIn hB hR
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : π p.1 = 0
  · have h2 : π p.2 ≠ 0 := by intro h2; apply hd; rw [← hp, map_add, h1, h2, add_zero]
    exact mul_mem_nonunitsIn_left (hF _) (hG' _ h2)
  · exact mul_mem_nonunitsIn_right (hF' _ h1) (hG _)

theorem inv_hasCoeffsIn_and_coeff_mem_nonunitsIn (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {ι : Type}
    {F : MvPowerSeries ι K} (hF : HasCoeffsIn (R : Set K) F) (h0 : IsUnitIn R (constantCoeff F))
    (hF' : ∀ d, d ≠ 0 → coeff d F ∈ nonunitsIn R) : HasCoeffsIn (R : Set K) F⁻¹ ∧ ∀ d, d ≠ 0 → coeff d F⁻¹ ∈ nonunitsIn R := by
  classical
  obtain ⟨hi, hii⟩ := hA.coefIn_inv hF h0
  refine ⟨hi, fun d hd => ?_⟩
  have h1 : coeff d (F * F⁻¹) = 0 := by rw [hii, coeff_one, if_neg hd]
  rw [coeff_mul] at h1
  have hmem : ((0 : ι →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
  rw [← Finset.add_sum_erase _ _ hmem] at h1
  have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d), coeff p.1 F * coeff p.2 F⁻¹ ∈ nonunitsIn R := by
    apply sum_mem_nonunitsIn hB hR
    intro p hp
    have hp1 : p.1 ≠ 0 := by
      intro h; apply (Finset.mem_erase.mp hp).1
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      rw [h, zero_add] at this; exact Prod.ext h this
    exact mul_mem_nonunitsIn_right (hF' _ hp1) (hi _)
  have h2 : coeff d F⁻¹ = -(constantCoeff F)⁻¹ * ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d), coeff p.1 F * coeff p.2 F⁻¹ := by
    have hc : constantCoeff F ≠ 0 := h0.2.1
    rw [coeff_zero_eq_constantCoeff_apply] at h1
    field_simp
    linear_combination h1
  rw [h2]
  exact mul_mem_nonunitsIn_left (R.neg_mem h0.2.2) hrest

def liftCoeffs {R : Subalgebra vk.integer K} {ι : Type} (F : MvPowerSeries ι K) (hF : HasCoeffsIn (R : Set K) F) : MvPowerSeries ι R :=
  fun n => ⟨coeff n F, hF n⟩

theorem coeff_liftCoeffs {R : Subalgebra vk.integer K} {ι : Type} (F : MvPowerSeries ι K) (hF : HasCoeffsIn (R : Set K) F) (n : ι →₀ ℕ) :
    coeff n (liftCoeffs F hF) = ⟨coeff n F, hF n⟩ := rfl

theorem map_liftCoeffs {R : Subalgebra vk.integer K} {ι : Type} (F : MvPowerSeries ι K) (hF : HasCoeffsIn (R : Set K) F) :
    map (algebraMap R K) (liftCoeffs F hF) = F := by
  ext n; rw [coeff_map, coeff_liftCoeffs]; rfl

theorem not_isUnit_of_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (x : R) (h : (x : K) ∈ nonunitsIn R) : ¬ IsUnit x :=
  fun hu => h.2 ((hB.isU_iff x).mpr hu)

theorem subst_sub_subst_hasCoeffsIn_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {ι ι' : Type} [Finite ι]
    {F : MvPowerSeries ι K} {c c' : ι → MvPowerSeries ι' K} (hF : HasCoeffsIn (R : Set K) F)
    (hc : ∀ i, HasCoeffsIn (R : Set K) (c i)) (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hc' : ∀ i, HasCoeffsIn (R : Set K) (c' i)) (hc0' : ∀ i, constantCoeff (c' i) = 0)
    (hcc : ∀ i, HasCoeffsIn (nonunitsIn R) (c i - c' i)) : HasCoeffsIn (nonunitsIn R) (subst c F - subst c' F) := by
  haveI : IsLocalRing R := hB.loc_iff.mp hR
  have ha : HasSubst (fun i => liftCoeffs (c i) (hc i)) := hasSubst_of_constantCoeff_zero fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs]; apply Subtype.ext
    show coeff 0 (c i) = 0; rw [coeff_zero_eq_constantCoeff_apply]; exact hc0 i
  have ha' : HasSubst (fun i => liftCoeffs (c' i) (hc' i)) := hasSubst_of_constantCoeff_zero fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs]; apply Subtype.ext
    show coeff 0 (c' i) = 0; rw [coeff_zero_eq_constantCoeff_apply]; exact hc0' i
  have e1 : subst c F = map (algebraMap R K) (subst (fun i => liftCoeffs (c i) (hc i)) (liftCoeffs F hF)) := by
    rw [map_subst ha, map_liftCoeffs]; congr 1
  have e2 : subst c' F = map (algebraMap R K) (subst (fun i => liftCoeffs (c' i) (hc' i)) (liftCoeffs F hF)) := by
    rw [map_subst ha', map_liftCoeffs]; congr 1
  have heq : (fun i => map (IsLocalRing.residue R) (liftCoeffs (c i) (hc i))) =
      (fun i => map (IsLocalRing.residue R) (liftCoeffs (c' i) (hc' i))) := by
    funext i; ext m
    rw [coeff_map, coeff_map, ← sub_eq_zero, ← RingHom.map_sub (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    apply not_isUnit_of_mem_nonunitsIn hB
    rw [coeff_liftCoeffs, coeff_liftCoeffs]
    have := hcc i m
    rw [map_sub] at this
    exact this
  have hres : map (IsLocalRing.residue R) (subst (fun i => liftCoeffs (c i) (hc i)) (liftCoeffs F hF) -
      subst (fun i => liftCoeffs (c' i) (hc' i)) (liftCoeffs F hF)) = 0 := by
    rw [RingHom.map_sub, map_subst ha, map_subst ha', heq, sub_self]
  intro n
  rw [e1, e2, ← RingHom.map_sub, coeff_map]
  have hn := congrArg (coeff n) hres
  rw [coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hn
  exact ⟨SetLike.coe_mem _, fun hU => hn ((hB.isU_iff _).mp hU)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends

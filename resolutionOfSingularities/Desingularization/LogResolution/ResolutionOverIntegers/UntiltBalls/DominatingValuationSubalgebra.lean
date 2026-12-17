import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_localizationAt_div {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb),
    (mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one e, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]
    exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (localizationAt A p) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 x.2
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have := isUnitIn_localizationAt_div hp hba hb
    rw [show (((b - a : A) : K) / b) = 1 - (x : K) by
      rw [e]; push_cast; rw [sub_div, div_self (coe_ne_zero_of_not_mem hb)]] at this
    exact (isUnitIn_coe_iff (1 - x)).1 (by push_cast; exact this)
  · left
    have := isUnitIn_localizationAt_div hp ha hb
    rw [← e] at this
    exact (isUnitIn_coe_iff x).1 this

theorem exists_valuation_subalgebra_dominates {R : Subalgebra k K} [IsLocalRing R] :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  have hu' : IsUnit (⟨x, hxR⟩ : L.toSubring) := hloc.map_nonunit _ hunit
  obtain ⟨v, hv⟩ := hu'
  have e : (x : K) * ((v⁻¹ : L.toSubringˣ) : L.toSubring) = 1 := by
    have := congrArg (fun z : L.toSubring => (z : K)) v.mul_inv
    rw [hv] at this
    simpa using this
  exact ⟨hxR, hu.2.1, by
    rw [inv_eq_of_mul_eq_one_right e]
    exact ((v⁻¹ : L.toSubringˣ) : L.toSubring).2⟩

theorem dominates_trans {R1 R2 R3 : Subalgebra k K} (h32 : Dominates R3 R2) (h21 : Dominates R2 R1) :
    Dominates R3 R1 := ⟨le_trans h21.1 h32.1, subset_trans h21.2 h32.2⟩

theorem pullback_mono_of_dominates (W : PointSpace k K) (J : IdealSheaf k K) {R R' : Subalgebra k K} (h : Dominates R' R) :
    pullback W J R ⊆ pullback W J R' := by
  intro x hx
  have h1 := spanIn_mono h.1 _ hx
  unfold pullback spanIn at *
  refine (Submodule.span_mono ?_) h1
  rintro f ⟨R0, hR0, hd, hf⟩
  exact ⟨R0, hR0, dominates_trans h hd, hf⟩

theorem pullback_subset_spanIn_pullback_of_dominates {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R R' : Subalgebra k K} [IsLocalRing R']
    (h : Dominates R' R) {R0 : Subalgebra k K} (hR0 : R0 ∈ F.X) (h0 : Dominates R R0) :
    pullback F.X F.π R' ⊆ spanIn R' (pullback F.X F.π R) := by
  obtain ⟨O, hO, hOR⟩ := exists_valuation_subalgebra_dominates (R := R')
  unfold pullback spanIn
  refine Submodule.span_le.mpr ?_
  rintro g ⟨R1, hR1, hd, hg⟩
  have e : R1 = R0 :=
    F.var.2 R1 hR1 R0 hR0 O hO (dominates_trans hOR hd) (dominates_trans hOR (dominates_trans h h0))
  subst e
  exact Submodule.subset_span (Submodule.subset_span ⟨R1, hR1, h0, hg⟩)

theorem spanIn_spanIn_subset {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) :
    spanIn R' (spanIn R T) ⊆ spanIn R' T := by
  unfold spanIn
  refine Submodule.span_le.mpr ?_
  exact spanIn_mono h T

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

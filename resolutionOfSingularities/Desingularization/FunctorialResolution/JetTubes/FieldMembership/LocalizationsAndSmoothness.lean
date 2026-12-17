import Desingularization.FunctorialResolution.JetTubes.JetSetup.SubchartProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.FieldMembership

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

noncomputable section

private theorem exists_mul_pow_eq_algebraMap {R : Type*} [CommRing R] (s : R) (z : Localization.Away s) :
    ∃ (r : R) (n : ℕ), z * algebraMap R (Localization.Away s) s ^ n = algebraMap R (Localization.Away s) r := by
  obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.2
  refine ⟨r, n, ?_⟩
  rw [← map_pow, hn]
  exact IsLocalization.mk'_spec _ r m

theorem away_lift_injective {R F : Type u} [CommRing R] [CommRing F] (f : R →+* F) (hf : Function.Injective f) (s : R)
    (hs : IsUnit (f s)) : Function.Injective (IsLocalization.Away.lift (S := Localization.Away s) s hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨r, n, hrn⟩ := exists_mul_pow_eq_algebraMap s z
  have h1 := congrArg (IsLocalization.Away.lift (S := Localization.Away s) s hs) hrn
  rw [map_mul, map_pow, hz, zero_mul] at h1
  have h2 : f r = 0 := by
    have h3 : (IsLocalization.Away.lift (S := Localization.Away s) s hs) (algebraMap R _ r) = f r :=
      IsLocalization.lift_eq _ r
    rw [← h3, ← h1]
  have hr : r = 0 := hf (by rw [h2, map_zero])
  rw [hr, map_zero] at hrn
  exact ((IsLocalization.Away.algebraMap_isUnit s).pow n).mul_left_eq_zero.mp hrn

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem restrict_smooth_of_iso (Ψ : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (h : ∀ x ∈ R, Ψ x ∈ R')
    {A B : Type u} [CommRing A] [CommRing B] (α : A →+* K) (hα : Function.Injective α)
    (hαR : ∀ x, x ∈ R ↔ ∃ a, α a = x) (β : B →+* L) (hβ : Function.Injective β)
    (hβR : ∀ y, y ∈ R' ↔ ∃ b, β b = y) (φ : A →+* B) (hφ : φ.Smooth) (hc : ∀ a, Ψ (α a) = β (φ a)) :
    (restrictMap Ψ R R' h).Smooth := by
  let ea : A ≃+* R := RingEquiv.ofBijective (α.codRestrict R (fun a => (hαR _).2 ⟨a, rfl⟩))
    ⟨fun a b hab => hα (congrArg Subtype.val hab),
      fun x => by
        obtain ⟨a, ha⟩ := (hαR x.1).1 x.2
        exact ⟨a, Subtype.ext ha⟩⟩
  let eb : B ≃+* R' := RingEquiv.ofBijective (β.codRestrict R' (fun b => (hβR _).2 ⟨b, rfl⟩))
    ⟨fun a b hab => hβ (congrArg Subtype.val hab),
      fun y => by
        obtain ⟨b, hb⟩ := (hβR y.1).1 y.2
        exact ⟨b, Subtype.ext hb⟩⟩
  have key : restrictMap Ψ R R' h = (eb.toRingHom.comp φ).comp ea.symm.toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨a, rfl⟩ := ea.surjective x
    apply Subtype.ext
    have hx : ea.symm (ea a) = a := ea.symm_apply_apply a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hx]
    show Ψ (α a) = β (φ a)
    exact hc a
  rw [key]
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective ea.symm.bijective)
    (RingHom.Smooth.comp hφ (RingHom.Smooth.of_bijective eb.bijective))

theorem restrict_smooth_away_right (Ψ : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (h : ∀ x ∈ R, Ψ x ∈ R')
    (hsm : (restrictMap Ψ R R' h).Smooth) {u : L} (hu : u ∈ R') (hu0 : u ≠ 0) :
    (restrictMap Ψ R (Desingularization.SemistableReduction.BirationalAlgebra.away R' u) (fun x hx => le_away R' u (h x hx))).Smooth := by
  letI : Algebra R' (Desingularization.SemistableReduction.BirationalAlgebra.away R' u) :=
    (Subalgebra.inclusion (le_away R' u)).toRingHom.toAlgebra
  haveI := isLocalization_away R' u hu hu0
  have hinc : (algebraMap R' (Desingularization.SemistableReduction.BirationalAlgebra.away R' u)).Smooth :=
    RingHom.Smooth.holdsForLocalizationAway _ (⟨u, hu⟩ : R')
  have key : restrictMap Ψ R (Desingularization.SemistableReduction.BirationalAlgebra.away R' u)
      (fun x hx => le_away R' u (h x hx)) =
      (algebraMap R' (Desingularization.SemistableReduction.BirationalAlgebra.away R' u)).comp
        (restrictMap Ψ R R' h) :=
    RingHom.ext fun x => Subtype.ext rfl
  rw [key]
  exact RingHom.Smooth.comp hsm hinc

theorem normalizedBlowupChart_empty (A : Subalgebra k L) (s : L) : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A ∅ s = Desingularization.LogRegularModels.normalization A := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  rw [Set.image_empty, Set.union_empty, Algebra.adjoin_eq]

theorem normalize_eq_of_normal_between {A N : Subalgebra k L} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N) (hAN : A ≤ N) (hNA : N ≤ Desingularization.LogRegularModels.normalization A) :
    Desingularization.LogRegularModels.normalization A = N := by
  refine le_antisymm ?_ hNA
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsNormal at hN
  apply hN x
  obtain ⟨p, hp, hev⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hAN).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hev

theorem isFrac_of_adjoin_eq_top {D : Subalgebra k L} (h : ∀ x : L, x ∈ IntermediateField.adjoin k (D : Set L)) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField D := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField
  intro x
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (h x)
  rw [Algebra.adjoin_eq] at hr hs
  by_cases hs0 : s = 0
  · exact ⟨0, D.zero_mem, 1, D.one_mem, one_ne_zero, by simp [hs0]⟩
  · exact ⟨r, hr, s, hs, hs0, rfl⟩

theorem mvPolynomial_map_mem_intermediateField {σ R : Type*} [CommRing R] (ψ : MvPolynomial σ R →+* L) (F : IntermediateField k L)
    (hC : ∀ r, ψ (MvPolynomial.C r) ∈ F) (hX : ∀ v, ψ (MvPolynomial.X v) ∈ F) (p : MvPolynomial σ R) : ψ p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul]; exact mul_mem hp (hX v)

theorem away_map_mem_intermediateField {R : Type*} [CommRing R] (s : R) (ψ : Localization.Away s →+* L) (F : IntermediateField k L)
    (h0 : ∀ r, ψ (algebraMap R _ r) ∈ F) (hs : ψ (algebraMap R _ s) ≠ 0) (z : Localization.Away s) : ψ z ∈ F := by
  obtain ⟨r, n, hrn⟩ := exists_mul_pow_eq_algebraMap s z
  have h1 := congrArg ψ hrn
  rw [map_mul, map_pow] at h1
  have hz : ψ z = ψ (algebraMap R _ r) / ψ (algebraMap R _ s) ^ n := by
    rw [← h1, mul_div_assoc, div_self (pow_ne_zero n hs), mul_one]
  rw [hz]
  exact div_mem (h0 r) (pow_mem (h0 s) n)

theorem subalgebra_map_mem_intermediateField {R : Type*} [CommRing R] (t : R) (B : Subalgebra R (Localization.Away t)) (ψ : B →+* L)
    (F : IntermediateField k L) (h0 : ∀ r, ψ (algebraMap R B r) ∈ F) (hs : ψ (algebraMap R B t) ≠ 0) (z : B) :
    ψ z ∈ F := by
  obtain ⟨r, n, hrn⟩ := exists_mul_pow_eq_algebraMap t (z : Localization.Away t)
  have hB : z * algebraMap R B t ^ n = algebraMap R B r := by
    apply Subtype.ext
    simpa using hrn
  have h1 := congrArg ψ hB
  rw [map_mul, map_pow] at h1
  have hz : ψ z = ψ (algebraMap R B r) / ψ (algebraMap R B t) ^ n := by
    rw [← h1, mul_div_assoc, div_self (pow_ne_zero n hs), mul_one]
  rw [hz]
  exact div_mem (h0 r) (pow_mem (h0 t) n)

theorem mem_intermediateField_of_fractionRing {B : Type*} [CommRing B] [IsDomain B] [Algebra B L] [IsFractionRing B L] (F : IntermediateField k L)
    (h : ∀ b : B, algebraMap B L b ∈ F) (x : L) : x ∈ F := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B x
  exact div_mem (h a) (h b)

theorem mvPolynomial_map_mem_subalgebra {σ R : Type*} [CommRing R] (ψ : MvPolynomial σ R →+* L) (R' : Subalgebra k L)
    (hC : ∀ r, ψ (MvPolynomial.C r) ∈ R') (hX : ∀ v, ψ (MvPolynomial.X v) ∈ R') (p : MvPolynomial σ R) : ψ p ∈ R' := by
  induction p using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul]; exact mul_mem hp (hX v)

theorem away_map_mem_subalgebra {R : Type*} [CommRing R] (s : R) (ψ : Localization.Away s →+* L) (R' : Subalgebra k L)
    (h0 : ∀ r, ψ (algebraMap R _ r) ∈ R') (hs : (ψ (algebraMap R _ s))⁻¹ ∈ R') (hs0 : ψ (algebraMap R _ s) ≠ 0)
    (z : Localization.Away s) : ψ z ∈ R' := by
  obtain ⟨r, n, hrn⟩ := exists_mul_pow_eq_algebraMap s z
  have h1 := congrArg ψ hrn
  rw [map_mul, map_pow] at h1
  have hz : ψ z = ψ (algebraMap R _ r) * (ψ (algebraMap R _ s))⁻¹ ^ n := by
    rw [← h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hs0), mul_one]
  rw [hz]
  exact mul_mem (h0 r) (pow_mem hs n)

theorem inv_eq_inv_mul_mul (x y : L) (hx : x ≠ 0) : y⁻¹ = (x * y)⁻¹ * x := by
  rw [mul_inv, mul_comm x⁻¹ y⁻¹, mul_assoc, inv_mul_cancel₀ hx, mul_one]

theorem inv_mul_eq_inv_mul_mul_mul (d l s : L) (hs : s ≠ 0) : (d * l)⁻¹ = (l * d * s)⁻¹ * s := by
  rw [mul_inv (l * d) s, mul_assoc, inv_mul_cancel₀ hs, mul_one, mul_comm l d]

theorem map_sum_mul {R L : Type*} [CommRing R] [CommRing L] (f : R →+* L) {n : ℕ} (x y : Fin n → R) :
    f (∑ l, x l * y l) = ∑ l, f (x l) * f (y l) := by
  rw [map_sum]
  simp only [map_mul]

end

end Desingularization.FunctorialResolution.JetTubes.FieldMembership

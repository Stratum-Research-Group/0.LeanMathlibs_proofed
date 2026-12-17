import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Excellent.CompletionFacts

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.CharZero

section Completion

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

theorem completion_isNoetherianRing :
    IsNoetherianRing (AdicCompletion (maximalIdeal O) O) :=
  LargeCharacteristic.Excellent.completionFacts_isNoetherianRing O

theorem completion_ringKrullDim :
    ringKrullDim (AdicCompletion (maximalIdeal O) O) = ringKrullDim O :=
  LargeCharacteristic.Excellent.completionFacts_ringKrullDim O

theorem completion_isRegularLocalRing_iff :
    IsRegularLocalRing (AdicCompletion (maximalIdeal O) O) ↔ IsRegularLocalRing O :=
  LargeCharacteristic.Excellent.completionFacts_isRegularLocalRing_iff O

end Completion

section CoefficientFieldConstruction

variable {D : Type*} [CommRing D] [IsLocalRing D]

private theorem coefficientField_exists_maximal (F₀ : Subring D)
    (h₀ : ∀ y ∈ F₀, y ∈ maximalIdeal D → y = 0) :
    ∃ F : Subring D, F₀ ≤ F ∧
      Maximal (fun R : Subring D => ∀ y ∈ R, y ∈ maximalIdeal D → y = 0) F := by
  refine zorn_le_nonempty₀ {R : Subring D | ∀ y ∈ R, y ∈ maximalIdeal D → y = 0} ?_ F₀ h₀
  intro c hcs hc z hz
  refine ⟨sSup c, ?_, fun w hw => le_sSup hw⟩
  intro y hy hym
  obtain ⟨s, hs, hys⟩ := (Subring.mem_sSup_of_directedOn ⟨z, hz⟩ hc.directedOn).mp hy
  exact hcs hs y hys hym

private theorem coefficientField_mem_of_maximal {F : Subring D}
    (hF : Maximal (fun R : Subring D => ∀ y ∈ R, y ∈ maximalIdeal D → y = 0) F) (x : D)
    (hx : ∀ p : Polynomial F, p.eval₂ F.subtype x ∈ maximalIdeal D → p.eval₂ F.subtype x = 0) :
    x ∈ F := by
  have hle : F ≤ (Polynomial.eval₂RingHom F.subtype x).range := fun y hy =>
    RingHom.mem_range.mpr ⟨Polynomial.C ⟨y, hy⟩, by simp⟩
  have hgood : ∀ y ∈ (Polynomial.eval₂RingHom F.subtype x).range, y ∈ maximalIdeal D → y = 0 := by
    intro y hy hym
    obtain ⟨p, rfl⟩ := RingHom.mem_range.mp hy
    exact hx p hym
  exact hF.2 hgood hle (RingHom.mem_range.mpr ⟨Polynomial.X, by simp⟩)

private theorem coefficientField_inv_mem {F : Subring D}
    (hF : Maximal (fun R : Subring D => ∀ y ∈ R, y ∈ maximalIdeal D → y = 0) F) {y : D}
    (hy : y ∈ F) (hy0 : y ≠ 0) : ∃ u ∈ F, y * u = 1 := by
  have hunit : IsUnit y := by
    by_contra h
    exact hy0 (hF.1 y hy ((IsLocalRing.mem_maximalIdeal y).mpr h))
  let _ : Invertible y := hunit.invertible
  refine ⟨⅟y, coefficientField_mem_of_maximal hF (⅟y) fun p hp => ?_, mul_invOf_self y⟩
  have h := Polynomial.eval₂_reflect_mul_pow F.subtype (⅟y) p.natDegree p le_rfl
  rw [invOf_invOf] at h
  have hz : (Polynomial.reflect p.natDegree p).eval₂ F.subtype y ∈ F := by
    have h2 := Polynomial.eval₂_at_apply (p := Polynomial.reflect p.natDegree p) F.subtype
      (⟨y, hy⟩ : F)
    rw [show F.subtype ⟨y, hy⟩ = y from rfl] at h2
    rw [h2]
    exact SetLike.coe_mem _
  have hzm : (Polynomial.reflect p.natDegree p).eval₂ F.subtype y ∈ maximalIdeal D := by
    have h3 : (Polynomial.reflect p.natDegree p).eval₂ F.subtype y =
        p.eval₂ F.subtype (⅟y) * y ^ p.natDegree := by
      rw [← h, mul_assoc, ← mul_pow, invOf_mul_self, one_pow, mul_one]
    rw [h3]
    exact Ideal.mul_mem_right _ _ hp
  rw [← h, hF.1 _ hz hzm, zero_mul]

end CoefficientFieldConstruction

section CoefficientFieldMain

variable {D : Type*} [CommRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
  [CharZero (ResidueField D)]

private theorem coefficientField_exists_of_subring (F₀ : Subring D)
    (h₀ : ∀ y ∈ F₀, y ∈ maximalIdeal D → y = 0) :
    ∃ ι : ResidueField D →+* D, (∀ c, residue D (ι c) = c) ∧ ∀ y ∈ F₀, ι (residue D y) = y := by
  obtain ⟨F, hF₀, hF⟩ := coefficientField_exists_maximal F₀ h₀
  let ρ : F →+* ResidueField D := (residue D).comp F.subtype
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact Subtype.ext (hF.1 y y.2 ((residue_eq_zero_iff _).mp hy))
  let K : Subfield (ResidueField D) :=
    { F.map (residue D) with
      inv_mem' := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Subring.mem_map.mp hx
        show _ ∈ F.map (residue D)
        by_cases hy0 : y = 0
        · exact Subring.mem_map.mpr ⟨0, F.zero_mem, by simp [hy0]⟩
        · obtain ⟨u, hu, hyu⟩ := coefficientField_inv_mem hF hy hy0
          refine Subring.mem_map.mpr ⟨u, hu, ?_⟩
          exact eq_inv_of_mul_eq_one_right (show residue D y * residue D u = 1 by rw [← map_mul, hyu, map_one]) }
  have hmemK : ∀ y : F, ρ y ∈ K := fun y => Subring.mem_map.mpr ⟨y, y.2, rfl⟩
  let ρK : F →+* K := ρ.codRestrict K hmemK
  have hρKbij : Function.Bijective ρK := by
    refine ⟨fun a b hab => hρinj (congrArg Subtype.val hab), ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.mp (show z ∈ F.map (residue D) from hz)
    exact ⟨⟨y, hy⟩, rfl⟩
  let e : F ≃+* K := RingEquiv.ofBijective ρK hρKbij
  let E : Polynomial F ≃+* Polynomial K := Polynomial.mapEquiv e
  have hres : ∀ (x : D) (p : Polynomial F),
      residue D (p.eval₂ F.subtype x) = Polynomial.aeval (residue D x) (E p) := by
    intro x p
    rw [Polynomial.hom_eval₂, Polynomial.mapEquiv_apply, Polynomial.aeval_def,
      Polynomial.eval₂_map]
    exact congrArg (fun φ => Polynomial.eval₂ φ (residue D x) p) (RingHom.ext fun _ => rfl)
  have hall : ∀ a : ResidueField D, a ∈ F.map (residue D) := by
    intro a
    obtain ⟨x₀, hx₀⟩ := residue_surjective a
    by_cases halg : IsAlgebraic K a
    · have hint : IsIntegral K a := halg.isIntegral
      have hsep : (minpoly K a).Separable := (minpoly.irreducible hint).separable
      let f : Polynomial F := E.symm (minpoly K a)
      have hEf : E f = minpoly K a := E.apply_symm_apply _
      have hfmon : f.Monic := (minpoly.monic hint).map (e.symm : K →+* F)
      have hmon : (f.map F.subtype).Monic := hfmon.map _
      have h1 : (f.map F.subtype).eval x₀ ∈ maximalIdeal D := by
        rw [← residue_eq_zero_iff, Polynomial.eval_map, hres, hEf, hx₀, minpoly.aeval]
      have hder : E (Polynomial.derivative f) = Polynomial.derivative (minpoly K a) := by
        rw [Polynomial.mapEquiv_apply, ← Polynomial.derivative_map, ← Polynomial.mapEquiv_apply,
          hEf]
      have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal D)
          ((Polynomial.derivative (f.map F.subtype)).eval x₀)) := by
        change IsUnit (residue D _)
        refine isUnit_iff_ne_zero.mpr ?_
        rw [Polynomial.derivative_map, Polynomial.eval_map, hres, hx₀, hder]
        exact hsep.aeval_derivative_ne_zero (minpoly.aeval K a)
      obtain ⟨x, hxroot, hxx₀⟩ :=
        HenselianRing.is_henselian (I := maximalIdeal D) (f.map F.subtype) hmon x₀ h1 h2
      have hxa : residue D x = a := by
        rw [← hx₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
        exact hxx₀
      have hxF : x ∈ F := by
        refine coefficientField_mem_of_maximal hF x fun p hp => ?_
        rw [← residue_eq_zero_iff, hres, hxa] at hp
        obtain ⟨q, hq⟩ := minpoly.dvd K a hp
        have hpq : p = f * E.symm q := by
          rw [← E.symm_apply_apply p, hq, map_mul]
        have hf0 : f.eval₂ F.subtype x = 0 := by
          rw [← Polynomial.eval_map]
          exact hxroot
        rw [hpq, Polynomial.eval₂_mul, hf0, zero_mul]
      rw [← hxa]
      exact Subring.mem_map.mpr ⟨x, hxF, rfl⟩
    · have hx₀F : x₀ ∈ F := by
        refine coefficientField_mem_of_maximal hF x₀ fun p hp => ?_
        rw [← residue_eq_zero_iff, hres, hx₀] at hp
        have hp0 : E p = 0 := by
          by_contra hne
          exact halg ⟨E p, hne, hp⟩
        rw [show p = 0 from E.injective (by rw [hp0, map_zero]), Polynomial.eval₂_zero]
      rw [← hx₀]
      exact Subring.mem_map.mpr ⟨x₀, hx₀F, rfl⟩
  have hρbij : Function.Bijective ρ := ⟨hρinj, fun a => by
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.mp (hall a)
    exact ⟨⟨y, hy⟩, rfl⟩⟩
  let e' : F ≃+* ResidueField D := RingEquiv.ofBijective ρ hρbij
  refine ⟨F.subtype.comp (e'.symm : ResidueField D →+* F), fun c => ?_, fun y hy => ?_⟩
  · show ρ (e'.symm c) = c
    exact e'.apply_symm_apply c
  · show ((e'.symm (ρ ⟨y, hF₀ hy⟩) : F) : D) = y
    rw [show ρ ⟨y, hF₀ hy⟩ = e' ⟨y, hF₀ hy⟩ from rfl, e'.symm_apply_apply]

end CoefficientFieldMain

section CoefficientField

variable {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D]
  [CharZero (ResidueField D)]

theorem exists_coefficientField : ∃ ι : ResidueField D →+* D, ∀ c, residue D (ι c) = c := by
  obtain ⟨ι, hι, -⟩ := coefficientField_exists_of_subring (⊥ : Subring D) (by
    intro y hy hym
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hy
    have h : ((n : ResidueField D)) = 0 := by
      rw [← map_intCast (residue D), residue_eq_zero_iff]
      exact hym
    rw [Int.cast_eq_zero.mp h, Int.cast_zero])
  exact ⟨ι, hι⟩

theorem exists_coefficientField_of_ringHom {E : Type*} [Field E] (j : E →+* D) :
    ∃ ι : ResidueField D →+* D, (∀ c, residue D (ι c) = c) ∧ ∀ e, ι (residue D (j e)) = j e := by
  obtain ⟨ι, hι, hj⟩ := coefficientField_exists_of_subring j.range (by
    intro y hy hym
    obtain ⟨e, rfl⟩ := RingHom.mem_range.mp hy
    by_contra hne
    have he : e ≠ 0 := fun he => hne (by rw [he, map_zero])
    exact (IsLocalRing.mem_maximalIdeal _).mp hym ((isUnit_iff_ne_zero.mpr he).map j))
  exact ⟨ι, hι, fun e => hj (j e) (RingHom.mem_range_self j e)⟩

end CoefficientField

theorem exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing (D : Type*)
    [CommRing D] [IsRegularLocalRing D] [IsAdicComplete (maximalIdeal D) D] [CharZero (ResidueField D)] :
    ∃ n : ℕ, ringKrullDim D = n ∧ Nonempty (MvPowerSeries (Fin n) (ResidueField D) ≃+* D) := by
  obtain ⟨ι, hι⟩ := LargeCharacteristic.CharZero.exists_coefficientField (D := D)
  obtain ⟨n, t, hn, ht⟩ := LargeCharacteristic.IsRegularLocalRing.exists_span_eq_maximalIdeal D
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal D) t htm
  exact ⟨n, hn, ⟨RingEquiv.ofBijective Φ (cohen_bijective ι hι hn t ht Φ hΦ hΦX)⟩⟩

end LargeCharacteristic.CharZero

end

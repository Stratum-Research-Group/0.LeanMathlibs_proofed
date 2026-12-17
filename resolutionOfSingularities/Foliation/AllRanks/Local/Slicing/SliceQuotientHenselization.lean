import Foliation.AllRanks.Local.Slicing.SliceMapExists
import Foliation.Curves.LocalToGlobal.EvaluationKernel

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Gen

variable {k E EH : Type u} [Field k] [Field E] [Algebra k E] [Field EH] [Algebra k EH]

def sliceImageIntermediateField {R : Subalgebra k E} (κ : IntermediateField k E) (hκR : ∀ c ∈ κ, c ∈ R) (j : R →ₐ[k] EH) :
    IntermediateField k EH where
  carrier := {x | ∃ c, ∃ h : c ∈ κ, x = j ⟨c, hκR c h⟩}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, by rw [← map_mul]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, by rw [← map_add]; rfl⟩
  algebraMap_mem' r := ⟨algebraMap k E r, κ.algebraMap_mem r, by
    rw [← j.commutes r]; rfl⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h0 : a = 0
    · subst h0
      refine ⟨0, zero_mem _, ?_⟩
      have e : (⟨0, hκR 0 (zero_mem _)⟩ : R) = 0 := rfl
      rw [e, map_zero, inv_zero]
    · refine ⟨a⁻¹, inv_mem ha, ?_⟩
      rw [inv_eq_of_mul_eq_one_left]
      rw [← map_mul]
      have e : (⟨a⁻¹, hκR _ (inv_mem ha)⟩ : R) * ⟨a, hκR a ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
      rw [e, map_one]

theorem isHenselizationAtOrigin_quot_unit_mul_var {κ : IntermediateField k E} {R : Subalgebra k E} {V : Type*} {y : V → R}
    (hH : IsHenselizationAtOrigin κ R y) (v0 : V) (ut w : R) (hw : IsUnit w) (hut : ut = w * y v0)
    (j : R →ₐ[k] EH) (hker : ∀ z, j z = 0 ↔ ∃ a, z = ut * a) (jE : E → EH)
    (hjE : ∀ c (h : c ∈ R), jE c = j ⟨c, h⟩) :
    IsHenselizationAtOrigin (IntermediateField.adjoin k (jE '' (κ : Set E))) j.range
      (fun v : {v // v ≠ v0} => (⟨j (y v.1), j.mem_range_self _⟩ : j.range)) := by
  classical
  obtain ⟨hκR, hHL, hy, hspan, hUP⟩ := hH
  set κH := IntermediateField.adjoin k (jE '' (κ : Set E)) with hκH
  set RH := j.range with hRH
  let j' : R →ₐ[k] RH := j.rangeRestrict
  have hj' : ∀ z, ((j' z : RH) : EH) = j z := fun z => rfl
  have hsurj : Function.Surjective j' := fun x => by
    obtain ⟨z, hz⟩ := x.2
    exact ⟨z, Subtype.ext hz⟩
  have hkerj' : ∀ z, j' z = 0 ↔ ∃ a, z = ut * a := fun z => by
    rw [← hker z]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

  have hκimg : κH ≤ sliceImageIntermediateField κ hκR j := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hc, hjE c (hκR c hc)⟩
  have hut0 : j ut = 0 := (hker ut).2 ⟨1, (mul_one _).symm⟩
  have hy0 : j (y v0) = 0 := by
    obtain ⟨u, hu⟩ := hw
    have e : y v0 = ((u⁻¹ : Rˣ) : R) * ut := by rw [hut, ← hu, ← mul_assoc]; simp
    rw [e, map_mul, hut0, mul_zero]
  have hutm : ut ∈ maximalIdeal R := by rw [hut]; exact Ideal.mul_mem_left _ _ (hy v0)
  haveI : Nontrivial RH := inferInstance
  haveI hHq : HenselianLocalRing RH := Curves.LocalToGlobal.henselianLocalRing_of_surjective j'.toRingHom hsurj
  haveI hLq : IsLocalRing RH := hHq.toIsLocalRing
  have hmk : ∀ a, a ∈ maximalIdeal R → j' a ∈ maximalIdeal RH := by
    intro a ha hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨b', rfl⟩ := hsurj b
    rw [← map_mul, ← sub_eq_zero, ← map_one j', ← map_sub, hkerj'] at hb
    obtain ⟨c, hc⟩ := hb
    have h2 : a * b' - 1 ∈ maximalIdeal R := by rw [hc]; exact Ideal.mul_mem_right _ _ hutm
    have h1 : (1 : R) ∈ maximalIdeal R := by
      have := sub_mem (Ideal.mul_mem_right b' _ ha) h2
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hmk' : ∀ a, j' a ∈ maximalIdeal RH → a ∈ maximalIdeal R := by
    intro a ha
    by_contra hna
    have hu : IsUnit a := by
      by_contra h; exact hna h
    exact ha (hu.map j')
  let yH : {v // v ≠ v0} → RH := fun v => ⟨j (y v.1), j.mem_range_self _⟩
  have hyH : ∀ v, yH v = j' (y v.1) := fun v => rfl
  have hyHm : ∀ v, yH v ∈ maximalIdeal RH := fun v => by rw [hyH]; exact hmk _ (hy v.1)
  have himg : ∀ v, j' (y v) ∈ Ideal.span (Set.range yH) := by
    intro v
    by_cases hv : v = v0
    · subst hv
      have : j' (y v) = 0 := Subtype.ext hy0
      rw [this]; exact zero_mem _
    · exact Ideal.subset_span ⟨⟨v, hv⟩, rfl⟩

  have hκle : κ.toSubalgebra ≤ R := fun c hc => hκR c hc
  have hιmem : ∀ c : κ, j (Subalgebra.inclusion hκle c) ∈ κH := fun c => by
    show j ⟨(c : E), hκle c.2⟩ ∈ κH
    rw [← hjE c (hκle c.2)]
    exact IntermediateField.subset_adjoin k _ ⟨c, c.2, rfl⟩
  let ι : κ →+* κH := (j.toRingHom.comp (Subalgebra.inclusion hκle).toRingHom).codRestrict κH hιmem
  have hι : ∀ c : κ, ((ι c : κH) : EH) = j ⟨c, hκR c c.2⟩ := fun c => rfl
  refine ⟨fun c hc => ?_, hHq, hyHm, ?_, ?_⟩
  · obtain ⟨c0, hc0, rfl⟩ := hκimg hc
    exact j.mem_range_self _
  · apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨v, rfl⟩; exact hyHm v
    · intro x hx
      obtain ⟨z, rfl⟩ := hsurj x
      have hz : z ∈ Ideal.span (Set.range y) := by rw [hspan]; exact hmk' z hx
      have hle : Ideal.span (Set.range y) ≤ Ideal.comap j'.toRingHom (Ideal.span (Set.range yH)) := by
        rw [Ideal.span_le]; rintro _ ⟨w, rfl⟩; exact himg w
      exact hle hz
  · intro B _ _ _ b hb
    letI : Algebra κ B := ((algebraMap κH B).comp ι).toAlgebra
    let b' : V → B := fun v => if h : v = v0 then 0 else b ⟨v, h⟩
    have hb' : ∀ v, b' v ∈ maximalIdeal B := by
      intro v
      by_cases h : v = v0
      · simp only [b', dif_pos h]; exact zero_mem _
      · simp only [b', dif_neg h]; exact hb _
    obtain ⟨ψ0, ⟨hψ0κ, hψ0y⟩, hψ0u⟩ := hUP B b' hb'
    have hkle : RingHom.ker j'.toRingHom ≤ RingHom.ker ψ0 := by
      intro z hz
      rw [RingHom.mem_ker] at hz ⊢
      obtain ⟨a, rfl⟩ := (hkerj' z).1 hz
      rw [map_mul, hut, map_mul, hψ0y]
      simp [b']
    let ψ : RH →+* B := j'.toRingHom.liftOfRightInverse (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨ψ0, hkle⟩
    have hψ : ∀ z, ψ (j' z) = ψ0 z := fun z =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ0, hkle⟩ z
    refine ⟨ψ, ⟨fun c hc => ?_, fun v => ?_⟩, ?_⟩
    · obtain ⟨c0, hc0, hc0e⟩ := hκimg c.2
      have e1 : (⟨(c : EH), hc⟩ : RH) = j' ⟨c0, hκR c0 hc0⟩ := Subtype.ext hc0e
      have e2 : c = ι ⟨c0, hc0⟩ := Subtype.ext hc0e
      rw [e1, hψ, hψ0κ ⟨c0, hc0⟩ (hκR c0 hc0), e2]
      rfl
    · show ψ (j' (y v.1)) = b v
      rw [hψ, hψ0y]; simp [b', v.2]
    · rintro ψ' ⟨hψ'κ, hψ'y⟩
      have hcomp : ψ'.comp j'.toRingHom = ψ0 := by
        apply hψ0u
        refine ⟨fun c hc => ?_, fun v => ?_⟩
        · have hcm : j ⟨c, hc⟩ ∈ κH := by
            rw [← hjE c hc]; exact IntermediateField.subset_adjoin k _ ⟨c, c.2, rfl⟩
          have e1 : j'.toRingHom ⟨c, hc⟩ = ⟨((⟨j ⟨c, hc⟩, hcm⟩ : κH) : EH), j.mem_range_self _⟩ := rfl
          rw [RingHom.comp_apply, e1, hψ'κ]
          rfl
        · by_cases h : v = v0
          · subst h
            have : j'.toRingHom (y v) = 0 := Subtype.ext hy0
            rw [RingHom.comp_apply, this, map_zero]; simp [b']
          · have := hψ'y ⟨v, h⟩
            simp only [b', dif_neg h]
            exact this
      have hcomp2 : ψ.comp j'.toRingHom = ψ0 := RingHom.ext hψ
      apply RingHom.ext
      intro x
      obtain ⟨z, rfl⟩ := hsurj x
      have h1 := congrArg (fun φ : R →+* B => φ z) hcomp
      have h2 := congrArg (fun φ : R →+* B => φ z) hcomp2
      exact h1.trans h2.symm

end Gen

section Inst

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem exists_isUnit_ut_eq_mul_u {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    ∃ w : P.chart.R, IsUnit w ∧ (⟨P.sliceElement, ut_mem_R P hP⟩ : P.chart.R) = w * P.chart.u P.sliceCoordinate := by
  obtain ⟨w, hwU, hw⟩ := hP.2.2.2.2.2.2.2.1
  refine ⟨⟨w, hwU.1⟩, ⟨⟨⟨w, hwU.1⟩, ⟨w⁻¹, hwU.2.2⟩, Subtype.ext (by
    show w * w⁻¹ = 1
    exact mul_inv_cancel₀ hwU.2.1), Subtype.ext (by
    show w⁻¹ * w = 1
    exact inv_mul_cancel₀ hwU.2.1)⟩, rfl⟩, Subtype.ext (by show P.sliceCoefficient * _ = w * _; exact hw)⟩

theorem isHenselizationAtOrigin_RH {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    IsHenselizationAtOrigin (P.sliceCoefficientField jH) (P.sliceRing jH) (P.sliceVariables jH) := by
  obtain ⟨w, hw, hut⟩ := exists_isUnit_ut_eq_mul_u P hP
  refine isHenselizationAtOrigin_quot_unit_mul_var hP.1.isOfRationalType.1.isHenselizationAtOrigin (.inr (.inr P.sliceCoordinate)) _ w hw hut jH (fun z => ?_) (P.sliceMapExtendByZero jH)
    (fun c h => sliceMapExtendByZero_apply_of_mem_R P jH h)
  rw [hj.2.1 z]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩

end Inst

end Foliation.AllRanks.Local.Slicing

import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RetractingPlace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
universe u

section
variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] (L : Subalgebra K K') (φ : L →ₐ[K] K)

def fractionDomain : Set K' := {x | ∃ a b : L, φ b ≠ 0 ∧ x = a / b}

open Classical in
noncomputable def fractionValue (x : K') : K :=
  if h : ∃ a b : L, φ b ≠ 0 ∧ x = a / b then φ h.choose / φ h.choose_spec.choose else 0

variable {L φ}

theorem coe_ne_zero {b : L} (hb : φ b ≠ 0) : (b : K') ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext h, map_zero]

theorem fractionValue_div (a b : L) (hb : φ b ≠ 0) : fractionValue L φ ((a : K') / b) = φ a / φ b := by
  have hx : ∃ a' b' : L, φ b' ≠ 0 ∧ ((a : K') / b) = a' / b' := ⟨a, b, hb, rfl⟩
  have key : ∀ a' b' : L, φ b' ≠ 0 → (a : K') / b = a' / b' → φ a' / φ b' = φ a / φ b := by
    intro a' b' hb' he
    have e1 : (a : K') * b' = a' * b := by
      rw [div_eq_div_iff (coe_ne_zero hb) (coe_ne_zero hb')] at he
      exact he
    have e2 : a * b' = a' * b := Subtype.ext (by push_cast; exact e1)
    have e3 := congrArg φ e2
    rw [map_mul, map_mul] at e3
    rw [div_eq_div_iff hb' hb]
    linear_combination -e3
  unfold fractionValue
  rw [dif_pos hx]
  exact key _ _ hx.choose_spec.choose_spec.1 hx.choose_spec.choose_spec.2

noncomputable def fractionPlace : RetractingPlace (algebraMap K K') where
  O := fractionDomain L φ
  E := fractionValue L φ
  add_mem := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + b * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    push_cast
    rw [div_add_div _ _ (coe_ne_zero hb) (coe_ne_zero hb')]
  neg_mem := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by push_cast; rw [neg_div]⟩
  mul_mem := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]
  f_mem := fun x => ⟨algebraMap K L x, 1, by simp, by simp⟩
  E_add := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    have e : (a : K') / b + a' / b' = ((a * b' + b * a' : L) : K') / ((b * b' : L) : K') := by
      push_cast
      rw [div_add_div _ _ (coe_ne_zero hb) (coe_ne_zero hb')]
    rw [e, fractionValue_div _ _ (by rw [map_mul]; exact mul_ne_zero hb hb'), fractionValue_div _ _ hb,
      fractionValue_div _ _ hb']
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  E_mul := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    have e : (a : K') / b * (a' / b') = ((a * a' : L) : K') / ((b * b' : L) : K') := by
      push_cast
      rw [div_mul_div_comm]
    rw [e, fractionValue_div _ _ (by rw [map_mul]; exact mul_ne_zero hb hb'), fractionValue_div _ _ hb,
      fractionValue_div _ _ hb']
    rw [map_mul, map_mul, div_mul_div_comm]
  E_f := fun x => by
    have e : algebraMap K K' x = ((algebraMap K L x : L) : K') / ((1 : L) : K') := by simp
    rw [e, fractionValue_div _ _ (by simp)]
    simp
  inv_mem := by
    rintro _ ⟨a, b, hb, rfl⟩ h
    rw [fractionValue_div _ _ hb] at h
    have ha : φ a ≠ 0 := fun h0 => h (by rw [h0, zero_div])
    exact ⟨b, a, ha, by rw [inv_div]⟩

theorem coe_mem_fractionPlace_carrier (a : L) : (a : K') ∈ (fractionPlace (L := L) (φ := φ)).O :=
  ⟨a, 1, by simp, by simp⟩

theorem fractionPlace_residueMap (a : L) : (fractionPlace (L := L) (φ := φ)).E (a : K') = φ a := by
  have e : (a : K') = (a : K') / ((1 : L) : K') := by simp
  show fractionValue L φ _ = _
  rw [e, fractionValue_div _ _ (by simp)]
  simp
end

theorem exists_retractingPlace_eval {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {ι : Type*} (z : ι → K')
    (hz : AlgebraicIndependent K z) (c : ι → K) :
    ∃ P : RetractingPlace (algebraMap K K'), ∀ i, z i ∈ P.O ∧ P.E (z i) = c i := by
  let L := Algebra.adjoin K (Set.range z)
  let φ : L →ₐ[K] K := (MvPolynomial.aeval c).comp hz.aevalEquiv.symm.toAlgHom
  refine ⟨fractionPlace (L := L) (φ := φ), fun i => ?_⟩
  have hzi : hz.aevalEquiv (MvPolynomial.X i) = ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := by
    apply Subtype.ext
    have := hz.algebraMap_aevalEquiv (MvPolynomial.X i)
    simpa using this
  have h1 := coe_mem_fractionPlace_carrier (L := L) (φ := φ) ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have h2 := fractionPlace_residueMap (L := L) (φ := φ) ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨h1, ?_⟩
  rw [h2]
  show MvPolynomial.aeval c (hz.aevalEquiv.symm _) = c i
  rw [← hzi, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces

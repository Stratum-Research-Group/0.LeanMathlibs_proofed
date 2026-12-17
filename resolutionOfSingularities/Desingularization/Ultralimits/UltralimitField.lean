import Desingularization.Ultralimits.UltralimitNorm

open Filter Topology

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {ι : Type u} (H : ι → Type u) [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  (U : Ultrafilter ι)

def boundedSubring : Subring (∀ a, H a) where
  carrier := {x | IsBoundedFamily x}
  mul_mem' := isBoundedFamily_mul
  one_mem' := isBoundedFamily_one
  add_mem' := isBoundedFamily_add
  zero_mem' := isBoundedFamily_zero
  neg_mem' := isBoundedFamily_neg

def ultralimitNormKer : Ideal (boundedSubring H) where
  carrier := {x | ultralimitNorm U (x : ∀ a, H a) = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    have := ultralimitNorm_add_le_max U x.2 y.2
    rw [hx, hy, max_self] at this
    exact le_antisymm this (ultralimitNorm_nonneg U (isBoundedFamily_add x.2 y.2))
  zero_mem' := ultralimitNorm_zero U
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [ultralimitNorm_mul U c.2 x.2, hx, mul_zero]

variable {H U} in
lemma mem_ultralimitNormKer_iff (x : boundedSubring H) : x ∈ ultralimitNormKer H U ↔ ultralimitNorm U (x : ∀ a, H a) = 0 := Iff.rfl

instance instIsMaximalUltralimitNormKer : (ultralimitNormKer H U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_ultralimitNormKer_iff]; simp [ultralimitNorm_one U]
  · intro J x hIdealLe hx hxJ
    rw [mem_ultralimitNormKer_iff] at hx
    obtain ⟨y, hy, hxy⟩ := exists_inverse_of_ultralimitNorm_pos U x.2 (lt_of_le_of_ne (ultralimitNorm_nonneg U x.2) (Ne.symm hx))
    let y' : boundedSubring H := ⟨y, hy⟩
    have hm : x * y' - 1 ∈ ultralimitNormKer H U := hxy
    have : (1 : boundedSubring H) = x * y' - (x * y' - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right y' hxJ) (hIdealLe hm)

noncomputable instance instFieldQuotientUltralimitNormKer : Field (boundedSubring H ⧸ ultralimitNormKer H U) := Ideal.Quotient.field _

noncomputable def quotientUltralimitNorm (q : boundedSubring H ⧸ ultralimitNormKer H U) : ℝ :=
  ultralimitNorm U (((Ideal.Quotient.mk_surjective q).choose : boundedSubring H) : ∀ a, H a)

variable {H} in
lemma quotientUltralimitNorm_mk (x : boundedSubring H) : quotientUltralimitNorm H U (Ideal.Quotient.mk (ultralimitNormKer H U) x) = ultralimitNorm U (x : ∀ a, H a) := by
  unfold quotientUltralimitNorm
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (ultralimitNormKer H U) x)).choose_spec
  set b := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (ultralimitNormKer H U) x)).choose
  rw [Ideal.Quotient.eq] at h
  have h' : ultralimitNorm U ((b : ∀ a, H a) - (x : ∀ a, H a)) = 0 := h
  exact ultralimitNorm_eq_of_ultralimitNorm_sub_eq_zero U b.2 x.2 h'

noncomputable def ultralimitAbsoluteValue : AbsoluteValue (boundedSubring H ⧸ ultralimitNormKer H U) ℝ where
  toFun := quotientUltralimitNorm H U
  map_mul' q r := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, Subring.coe_mul, ultralimitNorm_mul U x.2 y.2]
  nonneg' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientUltralimitNorm_mk]; exact ultralimitNorm_nonneg U x.2
  eq_zero' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientUltralimitNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_ultralimitNormKer_iff]
  add_le' q r := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_add, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, Subring.coe_add]
    exact (ultralimitNorm_add_le_max U x.2 y.2).trans (max_le (le_add_of_nonneg_right (ultralimitNorm_nonneg U y.2))
      (le_add_of_nonneg_left (ultralimitNorm_nonneg U x.2)))

variable {H} in
lemma ultralimitAbsoluteValue_mk (x : boundedSubring H) : ultralimitAbsoluteValue H U (Ideal.Quotient.mk (ultralimitNormKer H U) x) = ultralimitNorm U (x : ∀ a, H a) :=
  quotientUltralimitNorm_mk U x

variable {H} in
lemma ultralimitAbsoluteValue_add_le_max (q r : boundedSubring H ⧸ ultralimitNormKer H U) :
    ultralimitAbsoluteValue H U (q + r) ≤ max (ultralimitAbsoluteValue H U q) (ultralimitAbsoluteValue H U r) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_add, ultralimitAbsoluteValue_mk, ultralimitAbsoluteValue_mk, ultralimitAbsoluteValue_mk, Subring.coe_add]
  exact ultralimitNorm_add_le_max U x.2 y.2

abbrev UltralimitField := WithAbs (ultralimitAbsoluteValue H U)

instance instIsUltrametricDistUltralimitField : IsUltrametricDist (UltralimitField H U) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun q r => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact ultralimitAbsoluteValue_add_le_max U _ _

noncomputable def toUltralimitField : boundedSubring H →+* UltralimitField H U :=
  (WithAbs.equiv (ultralimitAbsoluteValue H U)).symm.toRingHom.comp (Ideal.Quotient.mk _)

lemma toUltralimitField_surjective : Function.Surjective (toUltralimitField H U) :=
  (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {H} in
lemma norm_toUltralimitField (x : boundedSubring H) : ‖toUltralimitField H U x‖ = ultralimitNorm U (x : ∀ a, H a) := ultralimitAbsoluteValue_mk U x

variable {H} in
lemma tendsto_norm_toUltralimitField (x : boundedSubring H) :
    Tendsto (fun a => ‖(x : ∀ a, H a) a‖) U (𝓝 ‖toUltralimitField H U x‖) := by
  rw [norm_toUltralimitField]
  exact tendsto_norm_ultralimitNorm U x.2

end Desingularization.Ultralimits.UltralimitNorm

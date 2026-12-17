import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedSequenceNorm
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

variable {ι : Type u} (H : ι → Type u) [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  (U : Ultrafilter ι)

def integerRing : Subring (∀ a, H a) where
  carrier := {x | bound x}
  mul_mem' := isBounded_mul
  one_mem' := isBounded_one
  add_mem' := isBounded_add
  zero_mem' := isBounded_zero
  neg_mem' := isBounded_neg

def ultraIdeal : Ideal (integerRing H) where
  carrier := {x | norm U (x : ∀ a, H a) = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    have := norm_add_le U x.2 y.2
    rw [hx, hy, max_self] at this
    exact le_antisymm this (norm_nonneg U (isBounded_add x.2 y.2))
  zero_mem' := norm_zero U
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [norm_mul U c.2 x.2, hx, mul_zero]

variable {H U} in
lemma mem_integers (x : integerRing H) : x ∈ ultraIdeal H U ↔ norm U (x : ∀ a, H a) = 0 := Iff.rfl

instance instIsMaximalUltraIdeal : (ultraIdeal H U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_integers]; simp [norm_one U]
  · intro J x hIdealLe hx hxJ
    rw [mem_integers] at hx
    obtain ⟨y, hy, hxy⟩ := norm_inv U x.2 (lt_of_le_of_ne (norm_nonneg U x.2) (Ne.symm hx))
    let y' : integerRing H := ⟨y, hy⟩
    have hm : x * y' - 1 ∈ ultraIdeal H U := hxy
    have : (1 : integerRing H) = x * y' - (x * y' - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right y' hxJ) (hIdealLe hm)

noncomputable instance instFieldQuotient : Field (integerRing H ⧸ ultraIdeal H U) := Ideal.Quotient.field _

noncomputable def quotientNorm (q : integerRing H ⧸ ultraIdeal H U) : ℝ :=
  norm U (((Ideal.Quotient.mk_surjective q).choose : integerRing H) : ∀ a, H a)

variable {H} in
lemma quotientNorm_mk (x : integerRing H) : quotientNorm H U (Ideal.Quotient.mk (ultraIdeal H U) x) = norm U (x : ∀ a, H a) := by
  unfold quotientNorm
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (ultraIdeal H U) x)).choose_spec
  set b := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (ultraIdeal H U) x)).choose
  rw [Ideal.Quotient.eq] at h
  have h' : norm U ((b : ∀ a, H a) - (x : ∀ a, H a)) = 0 := h
  exact norm_eq_of_sub U b.2 x.2 h'

noncomputable def absoluteValue : AbsoluteValue (integerRing H ⧸ ultraIdeal H U) ℝ where
  toFun := quotientNorm H U
  map_mul' q r := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk, Subring.coe_mul, norm_mul U x.2 y.2]
  nonneg' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientNorm_mk]; exact norm_nonneg U x.2
  eq_zero' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_integers]
  add_le' q r := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_add, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk, Subring.coe_add]
    exact (norm_add_le U x.2 y.2).trans (max_le (le_add_of_nonneg_right (norm_nonneg U y.2))
      (le_add_of_nonneg_left (norm_nonneg U x.2)))

variable {H} in
lemma absoluteValue_mk (x : integerRing H) : absoluteValue H U (Ideal.Quotient.mk (ultraIdeal H U) x) = norm U (x : ∀ a, H a) :=
  quotientNorm_mk U x

variable {H} in
lemma absoluteValue_add_le_max (q r : integerRing H ⧸ ultraIdeal H U) :
    absoluteValue H U (q + r) ≤ max (absoluteValue H U q) (absoluteValue H U r) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_add, absoluteValue_mk, absoluteValue_mk, absoluteValue_mk, Subring.coe_add]
  exact norm_add_le U x.2 y.2

abbrev completedField := WithAbs (absoluteValue H U)

instance instIsUltrametricDistCompletedField : IsUltrametricDist (completedField H U) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun q r => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact absoluteValue_add_le_max U _ _

noncomputable def uniformizer : integerRing H →+* completedField H U :=
  (WithAbs.equiv (absoluteValue H U)).symm.toRingHom.comp (Ideal.Quotient.mk _)

lemma projection_surjective : Function.Surjective (uniformizer H U) :=
  (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {H} in
lemma norm_projection (x : integerRing H) : ‖uniformizer H U x‖ = norm U (x : ∀ a, H a) := absoluteValue_mk U x

variable {H} in
lemma tendsto_projection (x : integerRing H) :
    Tendsto (fun a => ‖(x : ∀ a, H a) a‖) U (𝓝 ‖uniformizer H U x‖) := by
  rw [norm_projection]
  exact tendsto_norm U x.2

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

import Desingularization.OrthogonalPBasis.LimitNormKernel

open Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  (t : ℕ → ℝ) (U : Ultrafilter ℕ) (ht : ∀ n, 0 < t n)
variable (H)

noncomputable instance instFieldExponentiallyBoundedSubring : Field (exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) := Ideal.Quotient.field _

noncomputable def quotientLimitNorm (q : exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) : ℝ :=
  limitNorm t U (((Ideal.Quotient.mk_surjective q).choose : exponentiallyBoundedSubring (H := H) t ht) : ∀ n, H n)

variable {H} in
lemma quotientLimitNorm_mk (x : exponentiallyBoundedSubring (H := H) t ht) :
    quotientLimitNorm H t U ht (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x) = limitNorm t U (x : ∀ n, H n) := by
  unfold quotientLimitNorm
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x)).choose_spec
  set a := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x)).choose
  rw [Ideal.Quotient.eq] at h
  have h' : limitNorm t U ((a : ∀ n, H n) - (x : ∀ n, H n)) = 0 := h
  exact limitNorm_eq_of_limitNorm_sub_eq_zero U ht a.2 x.2 h'

noncomputable def limitAbsoluteValue : AbsoluteValue (exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) ℝ where
  toFun := quotientLimitNorm H t U ht
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, quotientLimitNorm_mk, quotientLimitNorm_mk, quotientLimitNorm_mk, Subring.coe_mul, limitNorm_mul U ht x.2 y.2]
  nonneg' a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientLimitNorm_mk]; exact limitNorm_nonneg U ht x.2
  eq_zero' a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientLimitNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_limitNormKernel_iff]
  add_le' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, quotientLimitNorm_mk, quotientLimitNorm_mk, quotientLimitNorm_mk, Subring.coe_add]
    exact (limitNorm_add_le U ht x.2 y.2).trans (max_le (le_add_of_nonneg_right (limitNorm_nonneg U ht y.2))
      (le_add_of_nonneg_left (limitNorm_nonneg U ht x.2)))

variable {H} in
lemma limitAbsoluteValue_mk (x : exponentiallyBoundedSubring (H := H) t ht) :
    limitAbsoluteValue H t U ht (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x) = limitNorm t U (x : ∀ n, H n) := quotientLimitNorm_mk t U ht x

variable {H} in
lemma limitAbsoluteValue_add_le_max (a b : exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) :
    limitAbsoluteValue H t U ht (a + b) ≤ max (limitAbsoluteValue H t U ht a) (limitAbsoluteValue H t U ht b) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, limitAbsoluteValue_mk, limitAbsoluteValue_mk, limitAbsoluteValue_mk, Subring.coe_add]
  exact limitNorm_add_le U ht x.2 y.2

abbrev AsymptoticConeField := WithAbs (limitAbsoluteValue H t U ht)

instance instIsUltrametricDistAsymptoticConeField : IsUltrametricDist (AsymptoticConeField H t U ht) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact limitAbsoluteValue_add_le_max t U ht _ _

noncomputable def toAsymptoticConeField : exponentiallyBoundedSubring (H := H) t ht →+* AsymptoticConeField H t U ht :=
  (WithAbs.equiv (limitAbsoluteValue H t U ht)).symm.toRingHom.comp (Ideal.Quotient.mk _)

lemma toAsymptoticConeField_surjective : Function.Surjective (toAsymptoticConeField H t U ht) :=
  (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {H} in
lemma norm_toAsymptoticConeField (x : exponentiallyBoundedSubring (H := H) t ht) : ‖toAsymptoticConeField H t U ht x‖ = limitNorm t U (x : ∀ n, H n) :=
  limitAbsoluteValue_mk t U ht x

variable {H} in
lemma tendsto_norm_rpow_toAsymptoticConeField (x : exponentiallyBoundedSubring (H := H) t ht) :
    Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 ‖toAsymptoticConeField H t U ht x‖) := by
  rw [norm_toAsymptoticConeField]; exact tendsto_rescaledNorm_limitNorm U ht x.2

end Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

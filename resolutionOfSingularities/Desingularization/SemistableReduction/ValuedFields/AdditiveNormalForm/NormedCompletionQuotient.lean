import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ValuationRingOfNorm
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UltrametricQuotientNorm

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  (t : ℕ → ℝ) (U : Ultrafilter ℕ) (ht : ∀ n, 0 < t n)
variable (H)

noncomputable instance instFieldQuotient : Field (valuationRing (H := H) t ht ⧸ valuationIdeal (H := H) t U ht) := Ideal.Quotient.field _

noncomputable def normQuotient (q : valuationRing (H := H) t ht ⧸ valuationIdeal (H := H) t U ht) : ℝ :=
  norm t U (((Ideal.Quotient.mk_surjective q).choose : valuationRing (H := H) t ht) : ∀ n, H n)

variable {H} in
lemma norm_quotient_mk (x : valuationRing (H := H) t ht) :
    normQuotient H t U ht (Ideal.Quotient.mk (valuationIdeal (H := H) t U ht) x) = norm t U (x : ∀ n, H n) := by
  unfold normQuotient
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (valuationIdeal (H := H) t U ht) x)).choose_spec
  set a := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (valuationIdeal (H := H) t U ht) x)).choose
  rw [Ideal.Quotient.eq] at h
  have h' : norm t U ((a : ∀ n, H n) - (x : ∀ n, H n)) = 0 := h
  exact norm_eq_of_sub U ht a.2 x.2 h'

noncomputable def absoluteValue : AbsoluteValue (valuationRing (H := H) t ht ⧸ valuationIdeal (H := H) t U ht) ℝ where
  toFun := normQuotient H t U ht
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, norm_quotient_mk, norm_quotient_mk, norm_quotient_mk, Subring.coe_mul, norm_mul U ht x.2 y.2]
  nonneg' a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [norm_quotient_mk]; exact norm_nonneg U ht x.2
  eq_zero' a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [norm_quotient_mk, Ideal.Quotient.eq_zero_iff_mem, mem_ideal_iff]
  add_le' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, norm_quotient_mk, norm_quotient_mk, norm_quotient_mk, Subring.coe_add]
    exact (norm_add_le U ht x.2 y.2).trans (max_le (le_add_of_nonneg_right (norm_nonneg U ht y.2))
      (le_add_of_nonneg_left (norm_nonneg U ht x.2)))

variable {H} in
lemma absoluteValue_mk (x : valuationRing (H := H) t ht) :
    absoluteValue H t U ht (Ideal.Quotient.mk (valuationIdeal (H := H) t U ht) x) = norm t U (x : ∀ n, H n) := norm_quotient_mk t U ht x

variable {H} in
lemma absoluteValue_add_le_max (a b : valuationRing (H := H) t ht ⧸ valuationIdeal (H := H) t U ht) :
    absoluteValue H t U ht (a + b) ≤ max (absoluteValue H t U ht a) (absoluteValue H t U ht b) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, absoluteValue_mk, absoluteValue_mk, absoluteValue_mk, Subring.coe_add]
  exact norm_add_le U ht x.2 y.2

abbrev completion := WithAbs (absoluteValue H t U ht)

instance instIsUltrametricDistCompletion : IsUltrametricDist (completion H t U ht) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact absoluteValue_add_le_max t U ht _ _

noncomputable def uniformizer : valuationRing (H := H) t ht →+* completion H t U ht :=
  (WithAbs.equiv (absoluteValue H t U ht)).symm.toRingHom.comp (Ideal.Quotient.mk _)

lemma projection_surjective : Function.Surjective (uniformizer H t U ht) :=
  (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {H} in
lemma norm_projection (x : valuationRing (H := H) t ht) : ‖uniformizer H t U ht x‖ = norm t U (x : ∀ n, H n) :=
  absoluteValue_mk t U ht x

variable {H} in
lemma tendsto_projection (x : valuationRing (H := H) t ht) :
    Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 ‖uniformizer H t U ht x‖) := by
  rw [norm_projection]; exact tendsto_norm U ht x.2

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UltrametricQuotientNorm

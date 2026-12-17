import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RestrictedMap
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : LiftedReductionData p η n n' j m}

def sourceAlgebra (T : LiftedReductionData p η n n' j m) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

lemma subalgebra_le_adjoin {y : P} (hy : y ∈ sourceAlgebra T) : y ∈ T.toReductionSetting.ambientAlgebra := subset_closure hy

lemma le_subalgebra {y : P} (hy : y ∈ T.K') : y ∈ sourceAlgebra T := Subring.subset_closure (Or.inl hy)

lemma eta_mem_subalgebra (g : K) : η g ∈ sourceAlgebra T := Subring.subset_closure (Or.inr ⟨g, rfl⟩)

variable {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

lemma x_mem_subalgebra (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : ∑ l, A a l * η (h l) ∈ sourceAlgebra T :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (le_subalgebra (hA a l)) (eta_mem_subalgebra (h l))

def fieldVariable (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ⟨∑ l, A a l * η (h l), T.KK.sum_mem fun l _ => T.KK.mul_mem (T.le₂ (hA a l)) (T.L_le (h l))⟩

variable (hR : boundedResidueField T)
include hR

lemma x_pow_eq (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.coordinate h A a = T.restriction (fieldVariable h A hA a) := by
  have e : fieldVariable h A hA a = ∑ l, (⟨A a l, T.le₂ (hA a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [fieldVariable]
  rw [e, ← restrictHom_apply hR, map_sum]
  unfold LiftedReductionData.coordinate
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictHom_apply, restrictHom_apply, restrict_C hR (hA a l), restrict_L, smul_eq_C_mul]

def variablePow (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : T.KK := ∏ a, fieldVariable h A hA a ^ α a

omit hR in
lemma variablePow_mem_sourceAlgebra (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) :
    ((variablePow h A hA α : T.KK) : P) ∈ sourceAlgebra T := by
  unfold variablePow
  rw [show ((∏ a, fieldVariable h A hA a ^ α a : T.KK) : P) = ∏ a, ((fieldVariable h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl]
  exact Subring.prod_mem _ fun a _ => Subring.pow_mem _ (x_mem_subalgebra h A hA a) _

omit hR in
lemma norm_variablePow_le_one (hA : ∀ a l, A a l ∈ T.K') (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1)
    (α : Fin M →₀ ℕ) :
    ‖((variablePow h A hA α : T.KK) : P)‖ ≤ 1 := by
  unfold variablePow
  rw [show ((∏ a, fieldVariable h A hA a ^ α a : T.KK) : P) = ∏ a, ((fieldVariable h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl, norm_prod]
  exact Finset.prod_le_one₀ (fun a _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma prod_pow_roots (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) :
    ∏ a, T.coordinate h A a ^ α a = T.restriction (variablePow h A hA α) := by
  simp only [x_pow_eq h A hR hA, variablePow, ← restrictHom_apply hR, map_prod, map_pow]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

import Desingularization.SemistableReduction.InitialFrames.AmbientFieldMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : HullSetting p η n n' j m}

def closureCoeffFieldRange (T : HullSetting p η n n' j m) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

lemma mem_adjoinClosure_of_mem_closureCoeffFieldRange {y : P} (hy : y ∈ closureCoeffFieldRange T) : y ∈ T.toTangentSetting.adjoinClosure := subset_closure hy

lemma mem_closureCoeffFieldRange_of_mem_coeffField {y : P} (hy : y ∈ T.K') : y ∈ closureCoeffFieldRange T := Subring.subset_closure (Or.inl hy)

lemma map_mem_closureCoeffFieldRange (g : K) : η g ∈ closureCoeffFieldRange T := Subring.subset_closure (Or.inr ⟨g, rfl⟩)

variable {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

lemma sum_mul_map_mem_closureCoeffFieldRange (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : ∑ l, A a l * η (h l) ∈ closureCoeffFieldRange T :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (mem_closureCoeffFieldRange_of_mem_coeffField (hA a l)) (map_mem_closureCoeffFieldRange (h l))

def frameCoord (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ⟨∑ l, A a l * η (h l), T.KK.sum_mem fun l _ => T.KK.mul_mem (T.le₂ (hA a l)) (T.L_le (h l))⟩

variable (hR : RestrictionProperties T)
include hR

lemma restrictCoord_eq_restriction_frameCoord (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.restrictCoord h A a = T.restriction (frameCoord h A hA a) := by
  have : frameCoord h A hA a = ∑ l, (⟨A a l, T.le₂ (hA a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [frameCoord]
  rw [this, ← restrictionHom_apply hR, map_sum]
  unfold HullSetting.restrictCoord
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictionHom_apply, restrictionHom_apply, restriction_eq_C_of_mem_coeffField hR (hA a l), restriction_map_eq_expansion, smul_eq_C_mul]

def frameMonomial (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : T.KK := ∏ a, frameCoord h A hA a ^ α a

omit hR in
lemma frameMonomial_mem_closureCoeffFieldRange (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : ((frameMonomial h A hA α : T.KK) : P) ∈ closureCoeffFieldRange T := by
  unfold frameMonomial
  rw [show ((∏ a, frameCoord h A hA a ^ α a : T.KK) : P) = ∏ a, ((frameCoord h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl]
  exact Subring.prod_mem _ fun a _ => Subring.pow_mem _ (sum_mul_map_mem_closureCoeffFieldRange h A hA a) _

omit hR in
lemma norm_frameMonomial_le_one (hA : ∀ a l, A a l ∈ T.K') (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) (α : Fin M →₀ ℕ) :
    ‖((frameMonomial h A hA α : T.KK) : P)‖ ≤ 1 := by
  unfold frameMonomial
  rw [show ((∏ a, frameCoord h A hA a ^ α a : T.KK) : P) = ∏ a, ((frameCoord h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl, norm_prod]
  exact Finset.prod_le_one₀ (fun a _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma prod_restrictCoord_pow (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) :
    ∏ a, T.restrictCoord h A a ^ α a = T.restriction (frameMonomial h A hA α) := by
  simp only [restrictCoord_eq_restriction_frameCoord h A hR hA, frameMonomial, ← restrictionHom_apply hR, map_prod, map_pow]

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

import Desingularization.LogResolution.OrthonormalFrames.RestrictedSeriesMap
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}

def subringClosureCoeffRange (T : SettingWithHull p η n n' j m) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

lemma mem_adjoinRangeClosure_of_mem_subringClosureCoeffRange {y : P} (hy : y ∈ subringClosureCoeffRange T) : y ∈ T.toUltrametricSetting.adjoinRangeClosure := subset_closure hy

lemma mem_subringClosureCoeffRange_of_mem_coeffField {y : P} (hy : y ∈ T.K') : y ∈ subringClosureCoeffRange T := Subring.subset_closure (Or.inl hy)

lemma map_mem_subringClosureCoeffRange (g : K) : η g ∈ subringClosureCoeffRange T := Subring.subset_closure (Or.inr ⟨g, rfl⟩)

variable {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

lemma sum_mul_map_mem_subringClosureCoeffRange (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : ∑ l, A a l * η (h l) ∈ subringClosureCoeffRange T :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (mem_subringClosureCoeffRange_of_mem_coeffField (hA a l)) (map_mem_subringClosureCoeffRange (h l))

def coordElem (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ⟨∑ l, A a l * η (h l), T.KK.sum_mem fun l _ => T.KK.mul_mem (T.le₂ (hA a l)) (T.L_le (h l))⟩

variable (hR : HasRestrictTaylorProperties T)
include hR

lemma hullRestriction_eq_restrictTaylor_coordElem (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.hullRestriction h A a = T.restrictTaylor (coordElem h A hA a) := by
  have : coordElem h A hA a = ∑ l, (⟨A a l, T.le₂ (hA a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [coordElem]
  rw [this, ← restrictTaylorHom_apply hR, map_sum]
  unfold SettingWithHull.hullRestriction
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictTaylorHom_apply, restrictTaylorHom_apply, restrictTaylor_of_mem_coeffField hR (hA a l), restrictTaylor_map_eq_expansion, smul_eq_C_mul]

def coordMonomial (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : T.KK := ∏ a, coordElem h A hA a ^ α a

omit hR in
lemma coordMonomial_mem_subringClosureCoeffRange (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : ((coordMonomial h A hA α : T.KK) : P) ∈ subringClosureCoeffRange T := by
  unfold coordMonomial
  rw [show ((∏ a, coordElem h A hA a ^ α a : T.KK) : P) = ∏ a, ((coordElem h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl]
  exact Subring.prod_mem _ fun a _ => Subring.pow_mem _ (sum_mul_map_mem_subringClosureCoeffRange h A hA a) _

omit hR in
lemma norm_coordMonomial_le_one (hA : ∀ a l, A a l ∈ T.K') (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) (α : Fin M →₀ ℕ) :
    ‖((coordMonomial h A hA α : T.KK) : P)‖ ≤ 1 := by
  unfold coordMonomial
  rw [show ((∏ a, coordElem h A hA a ^ α a : T.KK) : P) = ∏ a, ((coordElem h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl, norm_prod]
  exact Finset.prod_le_one₀ (fun a _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma prod_hullRestriction_pow (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) :
    ∏ a, T.hullRestriction h A a ^ α a = T.restrictTaylor (coordMonomial h A hA α) := by
  simp only [hullRestriction_eq_restrictTaylor_coordElem h A hR hA, coordMonomial, ← restrictTaylorHom_apply hR, map_prod, map_pow]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.CompositumFG
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FiniteUniformizedExtensionInField.exists_ge_subfield_eq_of_linearDependence (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (h : L.E ≤ L'.E)
    (hld : ∀ (n : ℕ) (f : Fin n → L.compositum L') (c : Fin n → g.Eb),
      ∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i) = 0 → (∃ i, c i ≠ 0) →
      ∃ e : Fin n → g.Eb, (∀ i, e i ∈ L'.E) ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb K (e i) * (L.compositum L').subtype (f i) = 0) :
    ∃ L'' : FiniteUniformizedExtensionInField g B K, L''.E = L'.E ∧ L ≤ L'' := by
  letI := (L.toCompositum L').toAlgebra
  have hc : ∀ c : L'.E, (L.compositum L').subtype (algebraMap L'.E (L.compositum L') c) = algebraMap g.Eb K (c : g.Eb) :=
    fun c => rfl
  refine ⟨{ toDiscreteSubfieldOver := L', FormField := L.compositum L', incl := (L.compositum L').subtype, compat := hc, fg := L.compositum_fg L' h, ld := hld, gen := L.exists_eq_sum_algebraMap_mul_compositum L' }, rfl, ?_⟩
  exact L.prod_le_of_subfield_le L' h _ (by rintro _ ⟨y, rfl⟩; exact L.inclusion_mem_compositum L' y)

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

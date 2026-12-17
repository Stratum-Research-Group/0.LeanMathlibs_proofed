import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def FiniteUniformizedExtensionInField.compositum (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) : Subfield K :=
  Subfield.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb))

theorem FiniteUniformizedExtensionInField.inclusion_mem_compositum (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (y : L.FormField) : L.incl y ∈ L.compositum L' :=
  Subfield.subset_closure (Or.inl ⟨y, rfl⟩)

theorem FiniteUniformizedExtensionInField.algebraMap_mem_compositum (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (x : g.Eb) (hx : x ∈ L'.E) :
    algebraMap g.Eb K x ∈ L.compositum L' :=
  Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩)

noncomputable def FiniteUniformizedExtensionInField.toCompositum (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) : L'.E →+* L.compositum L' :=
  ((algebraMap g.Eb K).comp L'.E.subtype).codRestrict (L.compositum L') (fun c => L.algebraMap_mem_compositum L' c c.2)

theorem FiniteUniformizedExtensionInField.exists_eq_sum_algebraMap_mul_compositum (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (x : K) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.compositum L'), x = ∑ i, algebraMap g.Eb K (c i) * (L.compositum L').subtype (f i) := by
  obtain ⟨n, c, f, hx⟩ := L.gen x
  exact ⟨n, c, fun i => ⟨L.incl (f i), L.inclusion_mem_compositum L' _⟩, hx⟩

theorem FiniteUniformizedExtensionInField.prod_le_of_subfield_le (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) (h : L.E ≤ L'.E) (F : Subfield K)
    (hF : L.incl.fieldRange ≤ F) : (L.E, L.incl.fieldRange) ≤ (L'.E, F.subtype.fieldRange) := by
  refine ⟨h, ?_⟩
  intro x hx
  exact ⟨⟨x, hF hx⟩, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

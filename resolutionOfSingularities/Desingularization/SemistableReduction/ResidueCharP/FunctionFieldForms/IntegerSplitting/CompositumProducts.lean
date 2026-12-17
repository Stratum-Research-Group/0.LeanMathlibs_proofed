import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.Compositum
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def FiniteUniformizedExtensionInField.compositumProducts (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) : Set K :=
  {x | ∃ a ∈ L'.E, ∃ h : L.FormField, x = algebraMap g.Eb K a * L.incl h}

theorem FiniteUniformizedExtensionInField.mul_mem_compositumProducts (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) {x y : K} (hx : x ∈ L.compositumProducts L') (hy : y ∈ L.compositumProducts L') :
    x * y ∈ L.compositumProducts L' := by
  obtain ⟨a, ha, h, rfl⟩ := hx
  obtain ⟨b, hb, k, rfl⟩ := hy
  refine ⟨a * b, mul_mem ha hb, h * k, ?_⟩
  rw [map_mul, map_mul]
  ring

theorem FiniteUniformizedExtensionInField.mul_mem_closure_compositumProducts (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) {x y : K} (hx : x ∈ AddSubmonoid.closure (L.compositumProducts L'))
    (hy : y ∈ AddSubmonoid.closure (L.compositumProducts L')) : x * y ∈ AddSubmonoid.closure (L.compositumProducts L') := by
  have key : ∀ z ∈ L.compositumProducts L', ∀ x ∈ AddSubmonoid.closure (L.compositumProducts L'),
      x * z ∈ AddSubmonoid.closure (L.compositumProducts L') := by
    intro z hz x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem w hw => exact AddSubmonoid.subset_closure (L.mul_mem_compositumProducts L' hw hz)
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  induction hy using AddSubmonoid.closure_induction with
  | mem w hw => exact key w hw x hx
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb

theorem FiniteUniformizedExtensionInField.neg_mem_closure_compositumProducts (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) {x : K} (hx : x ∈ AddSubmonoid.closure (L.compositumProducts L')) :
    -x ∈ AddSubmonoid.closure (L.compositumProducts L') := by
  induction hx using AddSubmonoid.closure_induction with
  | mem w hw =>
    obtain ⟨a, ha, h, rfl⟩ := hw
    exact AddSubmonoid.subset_closure ⟨-a, neg_mem ha, h, by rw [map_neg, neg_mul]⟩
  | zero => rw [neg_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [neg_add]; exact add_mem ha hb

theorem FiniteUniformizedExtensionInField.mem_closure_compositumProducts_of_mem_subring_closure (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) {x : K}
    (hx : x ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb))) :
    x ∈ AddSubmonoid.closure (L.compositumProducts L') := by
  induction hx using Subring.closure_induction with
  | mem w hw =>
    rcases hw with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩
    · exact AddSubmonoid.subset_closure ⟨1, one_mem _, y, by rw [map_one, one_mul]⟩
    · exact AddSubmonoid.subset_closure ⟨a, ha, 1, by rw [map_one, mul_one]⟩
  | zero => exact zero_mem _
  | one => exact AddSubmonoid.subset_closure ⟨1, one_mem _, 1, by rw [map_one, map_one, mul_one]⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | neg a _ ha => exact L.neg_mem_closure_compositumProducts L' ha
  | mul a b _ _ ha hb => exact L.mul_mem_closure_compositumProducts L' ha hb

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Compositum
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldForm.compositumGenerators (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) : Set K :=
  {x | ∃ a ∈ L'.E, ∃ h : L.FormField, x = algebraMap g.Eb K a * L.incl h}

theorem FunctionFieldForm.mul_mem_compositumGenerators (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) {x y : K} (hx : x ∈ L.compositumGenerators L') (hy : y ∈ L.compositumGenerators L') :
    x * y ∈ L.compositumGenerators L' := by
  obtain ⟨a, ha, h, rfl⟩ := hx
  obtain ⟨b, hb, k, rfl⟩ := hy
  refine ⟨a * b, mul_mem ha hb, h * k, ?_⟩
  rw [map_mul, map_mul]
  ring

theorem FunctionFieldForm.mul_mem_closure_compositumGenerators (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) {x y : K} (hx : x ∈ AddSubmonoid.closure (L.compositumGenerators L'))
    (hy : y ∈ AddSubmonoid.closure (L.compositumGenerators L')) : x * y ∈ AddSubmonoid.closure (L.compositumGenerators L') := by
  have key : ∀ z ∈ L.compositumGenerators L', ∀ x ∈ AddSubmonoid.closure (L.compositumGenerators L'),
      x * z ∈ AddSubmonoid.closure (L.compositumGenerators L') := by
    intro z hz x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem w hw => exact AddSubmonoid.subset_closure (L.mul_mem_compositumGenerators L' hw hz)
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  induction hy using AddSubmonoid.closure_induction with
  | mem w hw => exact key w hw x hx
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb

theorem FunctionFieldForm.neg_mem_closure_compositumGenerators (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) {x : K} (hx : x ∈ AddSubmonoid.closure (L.compositumGenerators L')) :
    -x ∈ AddSubmonoid.closure (L.compositumGenerators L') := by
  induction hx using AddSubmonoid.closure_induction with
  | mem w hw =>
    obtain ⟨a, ha, h, rfl⟩ := hw
    exact AddSubmonoid.subset_closure ⟨-a, neg_mem ha, h, by rw [map_neg, neg_mul]⟩
  | zero => rw [neg_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [neg_add]; exact add_mem ha hb

theorem FunctionFieldForm.mem_closure_compositumGenerators_of_mem_subringClosure (L : FunctionFieldForm g K) (L' : DiscreteSubfield g) {x : K}
    (hx : x ∈ Subring.closure (Set.range L.incl ∪ algebraMap g.Eb K '' (L'.E : Set g.Eb))) :
    x ∈ AddSubmonoid.closure (L.compositumGenerators L') := by
  induction hx using Subring.closure_induction with
  | mem w hw =>
    rcases hw with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩
    · exact AddSubmonoid.subset_closure ⟨1, one_mem _, y, by rw [map_one, one_mul]⟩
    · exact AddSubmonoid.subset_closure ⟨a, ha, 1, by rw [map_one, mul_one]⟩
  | zero => exact zero_mem _
  | one => exact AddSubmonoid.subset_closure ⟨1, one_mem _, 1, by rw [map_one, map_one, mul_one]⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | neg a _ ha => exact L.neg_mem_closure_compositumGenerators L' ha
  | mul a b _ _ ha hb => exact L.mul_mem_closure_compositumGenerators L' ha hb

end Desingularization.SemistableReduction.LevelIdeals

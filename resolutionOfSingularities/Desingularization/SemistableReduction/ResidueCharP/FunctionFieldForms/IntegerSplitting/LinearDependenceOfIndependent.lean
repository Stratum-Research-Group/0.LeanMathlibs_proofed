import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.MatrixKernel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.Compositum
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FiniteUniformizedExtensionInField.sum_algebraMap_mul_sum_eq_sum_smul (L : FiniteUniformizedExtensionInField g B K) {n : ℕ} {m : Type*} [Fintype m] (h : m → L.FormField) (a : Fin n → m → g.Eb)
    (c : Fin n → g.Eb) :
    ∑ i, algebraMap g.Eb K (c i) * ∑ k, algebraMap g.Eb K (a i k) * L.incl (h k) =
      ∑ k, (∑ i, a i k * c i) • L.incl (h k) := by
  simp only [Finset.mul_sum, Algebra.smul_def, Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem FiniteUniformizedExtensionInField.exists_linearDependence_over_subfield_of_linearIndependent (L : FiniteUniformizedExtensionInField g B K) (L' : FiniteUniformizedExtension g B) {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m] (h : m → L.FormField)
    (hli : LinearIndependent g.Eb (fun k => L.incl (h k))) (a : Fin n → m → g.Eb) (ha : ∀ i k, a i k ∈ L'.E)
    (c : Fin n → g.Eb) (hc : ∃ i, c i ≠ 0)
    (hs : ∑ i, algebraMap g.Eb K (c i) * ∑ k, algebraMap g.Eb K (a i k) * L.incl (h k) = 0) :
    ∃ e : Fin n → g.Eb, (∀ i, e i ∈ L'.E) ∧ (∃ i, e i ≠ 0) ∧
      ∑ i, algebraMap g.Eb K (e i) * ∑ k, algebraMap g.Eb K (a i k) * L.incl (h k) = 0 := by
  rw [L.sum_algebraMap_mul_sum_eq_sum_smul] at hs
  have hk := (Fintype.linearIndependent_iff.mp hli) _ hs
  let A : Matrix m (Fin n) L'.E := fun k i => ⟨a i k, ha i k⟩
  have hc0 : c ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    intro h0
    exact hi (congrFun h0 i)
  have hA : (A.map (algebraMap L'.E g.Eb)).mulVec c = 0 := by
    funext k
    have := hk k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Pi.zero_apply]
    exact this
  obtain ⟨e', he0, he⟩ := exists_ne_zero_mulVec_eq_zero_of_map A c hc0 hA
  refine ⟨fun i => (e' i : g.Eb), fun i => (e' i).2, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    exact he0 (funext fun i => Subtype.ext (hno i))
  · rw [L.sum_algebraMap_mul_sum_eq_sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun he k
    have h2 : (∑ i, a i k * (e' i : g.Eb)) = 0 := by
      have := congrArg (fun x : L'.E => (x : g.Eb)) this
      simpa only [Matrix.mulVec, dotProduct, A, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul,
        Pi.zero_apply, ZeroMemClass.coe_zero] using this
    rw [h2, zero_smul]

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

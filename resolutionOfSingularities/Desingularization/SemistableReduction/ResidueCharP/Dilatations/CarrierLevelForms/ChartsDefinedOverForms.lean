import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.PresentationsOverForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormRange
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearlyDisjointSquare
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ChartDefinedOverForm

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_valuation_le_one (A : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ A :=
  A.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_sum_repr_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (BL : Subalgebra L.valuation.integer L.FormField) (z : K) (hz : z ∈ L.baseChangeSubalgebra BL) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1 ∧ b i ∈ BL) ∧
      z = ∑ i, algebraMap g.Eb K (c i) * L.incl (b i) := by
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin g.vE.integer (L.incl '' (BL : Set L.FormField))) := hz
  rw [Algebra.adjoin_eq_span] at h1
  have hcl : (Submonoid.closure (L.incl '' (BL : Set L.FormField)) : Set K) = L.incl '' (BL : Set L.FormField) := by
    have : L.incl '' (BL : Set L.FormField) = ((BL.toSubsemiring.toSubmonoid.map (L.incl : L.FormField →* K) : Submonoid K) : Set K) := rfl
    rw [this, Submonoid.closure_eq]
  rw [hcl, Submodule.mem_span_image_iff_exists_fun] at h1
  obtain ⟨t, ht, c, hsum⟩ := h1
  refine ⟨t.card, fun i => (c (t.equivFin.symm i) : g.Eb), fun i => (t.equivFin.symm i : L.FormField),
    fun i => ⟨(c (t.equivFin.symm i)).2, ht (t.equivFin.symm i).2⟩, ?_⟩
  rw [← hsum, ← Equiv.sum_comp t.equivFin.symm]
  exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _

theorem exists_ge_finset_subset_range_inclusion (hdir : FieldFormsDirected.{u}) (L₀ : FunctionFieldForm g K) (s : Finset K) :
    ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ ∀ x ∈ s, ∃ y : L.FormField, L.incl y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L₀, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := (hdir kk g K).2.1 L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨y₁, hy₁⟩ := h1 x hx
      have : x ∈ L₂.incl.fieldRange := h12.2 (RingHom.mem_fieldRange.mpr ⟨y₁, hy₁⟩)
      exact RingHom.mem_fieldRange.mp this

theorem exists_ge_isChartDefinedOverForm_and_mem_range (hdir : FieldFormsDirected.{u}) (h1 : AdjoinHasForm.{u}) (L₀ : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (x : K) :
    ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ IsChartDefinedOverForm L A ∧ ∃ y : L.FormField, L.incl y = x := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨L, h0, h⟩ := exists_ge_finset_subset_range_inclusion hdir L₀ (insert x s)
  refine ⟨L, h0, ?_, h x (Finset.mem_insert_self x s)⟩
  have hsub : (s : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨y, hy⟩ := h z (Finset.mem_insert_of_mem hz)
    exact ⟨y, trivial, hy⟩
  obtain ⟨s', -, hs'⟩ := Finset.subset_set_image_iff.mp hsub
  have h1 := (h1 kk g K L s').1
  rw [← Finset.coe_image, hs', hs] at h1
  exact h1

theorem eventuallyLarge_isChartDefinedOverForm_of_fg (hdir : FieldFormsDirected.{u}) (h0 : HasFormMonotone.{u}) (h1 : AdjoinHasForm.{u}) (L₀ : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) :
    EventuallyLarge fun L : FunctionFieldForm g K => IsChartDefinedOverForm L A := by
  obtain ⟨L, -, hch, -⟩ := exists_ge_isChartDefinedOverForm_and_mem_range hdir h1 L₀ A hA 0
  exact ⟨L, fun L' hL => (h0 kk g K L L' hL).1 A hch⟩

theorem exists_linearIndep_expansion_of_isChartDefinedOverForm (hS : IntegersSplitOverLevelIntegers.{u}) (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A) (s : Finset A) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (u : A → Fin (m + 1) → L.restrictSubalgebra A), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧ LinearIndepOverLevelField L.toDiscreteSubfieldOver e ∧
      ∀ a ∈ s, (a : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (u a j) := by
  classical
  choose N c b hcb hrep using fun a : A => exists_sum_repr_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra A) (a : K) (hch ▸ a.2)
  let T : Finset g.Eb := s.biUnion fun a => Finset.univ.image (c a)
  have hT : ∀ x ∈ T, g.vE x ≤ 1 := by
    intro x hx
    obtain ⟨a, -, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hcb a q).1
  obtain ⟨m, e, α, he0, he, hind, hα, hsum⟩ := hS kk g L.toDiscreteSubfieldOver T.card (fun i => (T.equivFin.symm i : g.Eb))
    (fun i => hT _ (T.equivFin.symm i).2)
  let α₁ : g.Eb → Fin (m + 1) → g.Eb := fun x j => if h : x ∈ T then α (T.equivFin ⟨x, h⟩) j else 0
  have hα₁ : ∀ x j, α₁ x j ∈ L.E ∧ g.vE (α₁ x j) ≤ 1 := by
    intro x j
    by_cases h : x ∈ T
    · simp only [α₁, dif_pos h]; exact hα _ j
    · simp only [α₁, dif_neg h]; exact ⟨L.E.zero_mem, by simp⟩
  have hα₂ : ∀ x ∈ T, x = ∑ j, α₁ x j * e j := by
    intro x h
    simp only [α₁, dif_pos h]
    rw [← hsum]; simp
  let α' : g.Eb → Fin (m + 1) → L.FormField := fun x j => algebraMap L.E L.FormField ⟨α₁ x j, (hα₁ x j).1⟩
  have hα' : ∀ x j, L.incl (α' x j) = algebraMap g.Eb K (α₁ x j) := fun x j => L.compat _
  have hu : ∀ a j, L.incl (∑ q, α' (c a q) j * b a q) = ∑ q, algebraMap g.Eb K (α₁ (c a q) j) * L.incl (b a q) := by
    intro a j; simp only [map_sum, map_mul, hα']
  refine ⟨m, e, fun a j => ⟨∑ q, α' (c a q) j * b a q, ?_⟩, he0, he, hind, fun a ha => ?_⟩
  · show L.incl _ ∈ A
    rw [hu]
    exact A.sum_mem fun q _ => A.mul_mem (algebraMap_mem_of_valuation_le_one A (hα₁ _ j).2) (hcb a q).2
  · simp only [hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => rw [hrep a]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : c a q ∈ T := Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
    conv_lhs => rw [hα₂ _ hq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring

end Desingularization.SemistableReduction.LevelIdeals.ChartDefinedOverForm

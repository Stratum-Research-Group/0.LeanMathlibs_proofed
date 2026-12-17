import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentOfInjective
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finset_mem_closure_of_mem_adjoinBaseField {c d : ℕ} (y : Fin c → K) (W : Fin d → K) {x : K} (hx : x ∈ adjoinBaseField g y W) :
    ∃ Z : Finset g.Eb, x ∈ Subring.closure (algebraMap g.Eb K '' (Z : Set g.Eb) ∪ Set.range y ∪ Set.range W) := by
  classical
  have hmono : ∀ Z Z' : Finset g.Eb, Z ⊆ Z' →
      Subring.closure (algebraMap g.Eb K '' (Z : Set g.Eb) ∪ Set.range y ∪ Set.range W) ≤
        Subring.closure (algebraMap g.Eb K '' (Z' : Set g.Eb) ∪ Set.range y ∪ Set.range W) := fun Z Z' h =>
    Subring.closure_mono (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (Set.image_mono (Finset.coe_subset.2 h))))
  have hc : ∀ e : g.Eb, ∃ Z : Finset g.Eb,
      algebraMap g.Eb K e ∈ Subring.closure (algebraMap g.Eb K '' (Z : Set g.Eb) ∪ Set.range y ∪ Set.range W) :=
    fun e => ⟨{e}, Subring.subset_closure (Or.inl (Or.inl ⟨e, by simp, rfl⟩))⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨e, rfl⟩ | hx) | hx
    · exact hc e
    · exact ⟨∅, Subring.subset_closure (Or.inl (Or.inr hx))⟩
    · exact ⟨∅, Subring.subset_closure (Or.inr hx)⟩
  | algebraMap r => exact hc (r : g.Eb)
  | add a b _ _ ha hb =>
    obtain ⟨Z, hZ⟩ := ha
    obtain ⟨Z', hZ'⟩ := hb
    exact ⟨Z ∪ Z', add_mem (hmono _ _ Finset.subset_union_left hZ) (hmono _ _ Finset.subset_union_right hZ')⟩
  | mul a b _ _ ha hb =>
    obtain ⟨Z, hZ⟩ := ha
    obtain ⟨Z', hZ'⟩ := hb
    exact ⟨Z ∪ Z', mul_mem (hmono _ _ Finset.subset_union_left hZ) (hmono _ _ Finset.subset_union_right hZ')⟩

theorem exists_le_forall_valuedField_mem_subfield (L₀ : FunctionFieldForm g K) (Z : Finset g.Eb) : ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ ∀ e ∈ Z, e ∈ L.E := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨L₀, le_rfl, fun e he => absurd he (Finset.notMem_empty e)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, ha⟩ := (fieldFormsDirected.{u} kk g K).2.2 L₁ a
    refine ⟨L₂, h01.trans h12, fun e he => ?_⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ha
    · exact h12.1 (h1 e he)
end

theorem etaleChartDescendsAtLargeLevels_of_descendsToLevel (h : EtaleChartDescendsToLevel.{u}) : EtaleChartDescendsAtLargeLevels.{u} := by
  classical
  intro kk _ g K _ _ B c d y W hB L₀
  obtain ⟨S, Y, hSf, hYf, hcl, H⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.exists_etale_descent_of_injective (Subalgebra.inclusion hB.le).toRingHom hB.et ∅
  choose Zf hZf using fun p : adjoinBaseField g y W => exists_finset_mem_closure_of_mem_adjoinBaseField (g := g) y W p.2
  set Z : Finset g.Eb := hSf.toFinset.biUnion Zf with hZdef
  have hZ : ∀ p ∈ S, (p : K) ∈
      Subring.closure (algebraMap g.Eb K '' (Z : Set g.Eb) ∪ Set.range y ∪ Set.range W) := by
    intro p hp
    refine Subring.closure_mono (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (Set.image_mono ?_))) (hZf p)
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Zf (hSf.mem_toFinset.2 hp))
  obtain ⟨La, h0a, hZa⟩ := exists_le_forall_valuedField_mem_subfield L₀ Z
  obtain ⟨L₁, ha1, h1⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected La
    (Finset.univ.image y ∪ Finset.univ.image W ∪ hYf.toFinset.image Subtype.val)
  refine ⟨L₁, h0a.trans ha1, fun L hL => ?_⟩
  have hup : ∀ x ∈ Finset.univ.image y ∪ Finset.univ.image W ∪ hYf.toFinset.image Subtype.val,
      ∃ z : L.FormField, L.incl z = x := by
    intro x hx
    obtain ⟨z₁, hz₁⟩ := h1 x hx
    exact RingHom.mem_fieldRange.1 (hL.2 (RingHom.mem_fieldRange.2 ⟨z₁, hz₁⟩))
  have hE : ∀ e ∈ Z, e ∈ L.E := fun e he => (ha1.trans hL).1 (hZa e he)
  have hpy : ∀ i, ∃ z : L.FormField, L.incl z = y i := fun i =>
    hup _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
  have hpW : ∀ i, ∃ z : L.FormField, L.incl z = W i := fun i =>
    hup _ (Finset.mem_union.2 (Or.inl (Finset.mem_union.2
      (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
  have hpY : ∀ b : B, ∃ z : L.FormField, b ∈ Y → L.incl z = (b : K) := fun b => by
    by_cases hb : b ∈ Y
    · obtain ⟨z, hz⟩ := hup _ (Finset.mem_union.2
        (Or.inr (Finset.mem_image_of_mem _ (hYf.mem_toFinset.2 hb))))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose ys hys using hpy
  choose Ws hWs using hpW
  choose υ hυ using hpY
  obtain rfl : y = L.incl ∘ ys := funext fun i => (hys i).symm
  obtain rfl : W = L.incl ∘ Ws := funext fun i => (hWs i).symm
  let σ : Z → L.FormField := fun e => algebraMap L.E L.FormField ⟨e.1, hE e.1 e.2⟩
  have hσ : ∀ e : Z, L.incl (σ e) = algebraMap g.Eb K e.1 := fun e => L.compat _
  refine ⟨ys, Ws, ?_⟩
  have s1 : ∀ z ∈ Z.attach.image σ, ∃ e ∈ L.E, L.incl z = algebraMap g.Eb K e := by
    intro z hz
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨e.1, hE e.1 e.2, hσ e⟩
  have s2 : ∀ p ∈ S, (p : K) ∈ Subring.closure
      (L.incl '' (((Z.attach.image σ : Finset L.FormField) : Set L.FormField) ∪ Set.range ys ∪ Set.range Ws)) := by
    intro p hp
    refine Subring.closure_mono ?_ (hZ p hp)
    rintro _ ((⟨e, he, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨σ ⟨e, he⟩, Or.inl (Or.inl (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩))), hσ ⟨e, he⟩⟩
    · exact ⟨ys i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · exact ⟨Ws i, Or.inr ⟨i, rfl⟩, rfl⟩
  have s3 : ∀ b ∈ Y, ∃ z ∈ hYf.toFinset.image υ, L.incl z = b := by
    intro b hb
    exact ⟨υ b, Finset.mem_image_of_mem _ (hYf.mem_toFinset.2 hb), hυ b hb⟩
  have s4 : ∀ z ∈ hYf.toFinset.image υ, ∃ b ∈ Y, (b : K) = L.incl z := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨b, hYf.mem_toFinset.1 hb, (hυ b (hYf.mem_toFinset.1 hb)).symm⟩
  obtain ⟨T, hT1, hT2⟩ := h kk g K L B c d ys Ws hB (Z.attach.image σ) (hYf.toFinset.image υ)
    S Y s1 s2 s3 s4 hcl
    (fun P₀ _ i hi hS => by
      obtain ⟨B', iB, t', φ, e1, e2, e3, _, e5, e6⟩ := H P₀ i hi hS
      exact ⟨B', iB, t', φ, e1, e2, e3, e5, e6⟩)
  exact ⟨T, rfl, rfl, hT1, hT2⟩

end Desingularization.SemistableReduction.LevelIdeals

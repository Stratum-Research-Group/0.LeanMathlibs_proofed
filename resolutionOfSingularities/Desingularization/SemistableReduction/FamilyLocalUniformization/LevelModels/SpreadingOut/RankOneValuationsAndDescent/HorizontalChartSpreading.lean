import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalChartPresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentOfInjective
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FieldOfDefinitionSubfield
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_finset_mem_closure_of_mem_coordinateSubalgebra {c d : ℕ} (y : Fin c → K) (W : Fin d → K) {x : K} (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g y W) :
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
    exact ⟨Z ∪ Z', add_mem (hmono _ _ Finset.subset_union_left hZ)
      (hmono _ _ Finset.subset_union_right hZ')⟩
  | mul a b _ _ ha hb =>
    obtain ⟨Z, hZ⟩ := ha
    obtain ⟨Z', hZ'⟩ := hb
    exact ⟨Z ∪ Z', mul_mem (hmono _ _ Finset.subset_union_left hZ)
      (hmono _ _ Finset.subset_union_right hZ')⟩
end

theorem isLogRegular_comapSubalgebra_of_isHorizontalChart (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodOnHorizontalChartOfPresentation.{u}) {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B : Subalgebra g.vE.integer K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K) (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart B c d y W)
    (S : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g y W)) (Y : Set B) (hYf : Y.Finite) (Z : Finset g.Eb)
    (hZ : ∀ p ∈ S, (p : K) ∈ Subring.closure (algebraMap g.Eb K '' (Z : Set g.Eb) ∪ Set.range y ∪ Set.range W))
    (hcl : Subring.closure (Set.range (Subalgebra.inclusion hB.le).toRingHom ∪ Y) = ⊤)
    (H : ∀ (P₀ : Type u) [CommRing P₀] (i : P₀ →+* Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g y W), Function.Injective i → S ⊆ Set.range i →
      ∃ (B' : Type u) (_ : CommRing B') (t' : P₀ →+* B') (φ : B' →+* B), t'.Etale ∧
        φ.comp t' = (Subalgebra.inclusion hB.le).toRingHom.comp i ∧ Function.Injective φ ∧
        (∀ y ∈ Y, y ∈ Set.range φ) ∧
        ∀ z, φ z ∈ Subring.closure (Set.range ((Subalgebra.inclusion hB.le).toRingHom.comp i) ∪ Y))
    (hpZ : ∀ e ∈ Z, ∃ z, L.incl z = algebraMap g.Eb K e) (hpy : ∀ i, ∃ z, L.incl z = y i) (hpW : ∀ i, ∃ z, L.incl z = W i)
    (hpY : ∀ b ∈ Y, ∃ z, L.incl z = (b : K)) :
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R) := by
  classical
  choose ys hys using hpy
  choose Ws hWs using hpW
  obtain rfl : y = L.incl ∘ ys := funext fun i => (hys i).symm
  obtain rfl : W = L.incl ∘ Ws := funext fun i => (hWs i).symm
  have h1 : ∀ e : g.Eb, ∃ z : L.formField, e ∈ Z → L.incl z = algebraMap g.Eb K e := fun e => by
    by_cases he : e ∈ Z
    · obtain ⟨z, hz⟩ := hpZ e he
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose σ hσ using h1
  have h2 : ∀ b : B, ∃ z : L.formField, b ∈ Y → L.incl z = (b : K) := fun b => by
    by_cases hb : b ∈ Y
    · obtain ⟨z, hz⟩ := hpY b hb
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose υ hυ using h2
  refine h kk g K L B c d ys Ws hB (Z.image σ) (hYf.toFinset.image υ) S Y ?_ ?_ ?_ ?_ hcl H
  · intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨e, L.mem_subfield_of_embedding_eq_algebraMap (hσ e he), hσ e he⟩
  · intro p hp
    refine Subring.closure_mono ?_ (hZ p hp)
    rintro _ ((⟨e, he, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨σ e, Or.inl (Or.inl (Finset.mem_coe.2 (Finset.mem_image_of_mem _ he))), hσ e he⟩
    · exact ⟨ys i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · exact ⟨Ws i, Or.inr ⟨i, rfl⟩, rfl⟩
  · intro b hb
    exact ⟨υ b, Finset.mem_image_of_mem _ (hYf.mem_toFinset.2 hb), hυ b hb⟩
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨b, hYf.mem_toFinset.1 hb, (hυ b (hYf.mem_toFinset.1 hb)).symm⟩

theorem eventuallyGoodOnHorizontalChart_of_goodOnChartOfPresentation (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodOnHorizontalChartOfPresentation.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyGoodOnHorizontalChart.{u} := by
  classical
  intro kk _ _ g K _ _ B c d y W hB L₀
  obtain ⟨S, Y, hSf, hYf, hcl, H⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_etale_descent_of_injective (Subalgebra.inclusion hB.le).toRingHom hB.et ∅
  choose Zf hZf using fun p : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g y W => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_mem_closure_of_mem_coordinateSubalgebra (g := g) y W p.2
  set Z : Finset g.Eb := hSf.toFinset.biUnion Zf with hZdef
  have hZ : ∀ p ∈ S, (p : K) ∈ Subring.closure
      (algebraMap g.Eb K '' (Z : Set g.Eb) ∪ Set.range y ∪ Set.range W) := by
    intro p hp
    refine Subring.closure_mono (Set.union_subset_union_left _
      (Set.union_subset_union_left _ (Set.image_mono ?_))) (hZf p)
    exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Zf (hSf.mem_toFinset.2 hp))
  obtain ⟨L₁, h01, h1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀
    (Z.image (algebraMap g.Eb K) ∪ Finset.univ.image y ∪ Finset.univ.image W ∪ hYf.toFinset.image Subtype.val)
  refine ⟨L₁, h01, fun L hL => ?_⟩
  have hup : ∀ x ∈ Z.image (algebraMap g.Eb K) ∪ Finset.univ.image y ∪ Finset.univ.image W ∪
      hYf.toFinset.image Subtype.val, ∃ z, L.incl z = x := by
    intro x hx
    obtain ⟨z₁, hz₁⟩ := h1 x hx
    exact RingHom.mem_fieldRange.1 (hL.2 (RingHom.mem_fieldRange.2 ⟨z₁, hz₁⟩))
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLogRegular_comapSubalgebra_of_isHorizontalChart h L B c d y W hB S Y hYf Z hZ hcl ?_ ?_ ?_ ?_ ?_
  · intro P₀ _ i hi hS
    obtain ⟨B', iB, t', φ, h1, h2, h3, _, h5, h6⟩ := H P₀ i hi hS
    exact ⟨B', iB, t', φ, h1, h2, h3, h5, h6⟩
  · intro e he
    exact hup _ (by
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ he))))
  · intro i
    exact hup _ (by
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  · intro i
    exact hup _ (by
      simp only [Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · intro b hb
    exact hup _ (by
      simp only [Finset.mem_union]
      exact Or.inr (Finset.mem_image_of_mem _ (hYf.mem_toFinset.2 hb)))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

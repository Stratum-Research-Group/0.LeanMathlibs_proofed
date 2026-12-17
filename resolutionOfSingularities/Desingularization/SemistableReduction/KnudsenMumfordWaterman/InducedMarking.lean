import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegerSpan
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.SpanImages
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedSubsets
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.InducedFamilyFaces

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem exists_eq_smul_add_sum_of_mem_finiteCone_insert {r : ℕ} {μ : RatVec r} {R : Finset (RatVec r)} {x : RatVec r}
    (hx : x ∈ finiteCone (insert μ R)) :
    ∃ ξ : ℚ, ∃ η : RatVec r → ℚ, 0 ≤ ξ ∧ (∀ a, 0 ≤ η a) ∧ x = ξ • μ + ∑ a ∈ R, η a • a := by
  obtain ⟨c, hc, rfl⟩ := hx
  by_cases hμ : μ ∈ R
  · exact ⟨0, c, le_rfl, hc, by rw [Finset.insert_eq_of_mem hμ]; simp⟩
  · exact ⟨c μ, c, hc μ, hc, by rw [Finset.sum_insert hμ]⟩

theorem mem_intSpan_subset_of_eq_sum {r : ℕ} {ρ R : Finset (RatVec r)} (hind : IsLinearIndep ρ) (hR : R ⊆ ρ) {d : RatVec r}
    (c : RatVec r → ℚ) (hc : d = ∑ v ∈ R, c v • v) (hd : d ∈ intSpan ρ) : d ∈ intSpan R := by
  obtain ⟨k, hk⟩ := exists_int_coeffs_sum_eq_of_mem_intSpan hd
  have hc' : ∑ v ∈ R, c v • v = ∑ v ∈ ρ, (if v ∈ R then c v else 0) • v := by
    rw [← Finset.sum_subset hR (fun v _ hv => by simp [hv])]
    exact Finset.sum_congr rfl (fun v hv => by simp [hv])
  have hz := eq_zero_of_sum_smul_eq_zero hind (fun v => (k v : ℚ) - (if v ∈ R then c v else 0)) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hc', ← hk, ← hc, sub_self])
  have hck : ∀ v ∈ R, c v = (k v : ℚ) := fun v hv => by
    have := hz v (hR hv)
    simp only [if_pos hv] at this
    linarith
  have hs : ∑ v ∈ R, c v • v = ∑ v ∈ R, (k v : ℚ) • v :=
    Finset.sum_congr rfl (fun v hv => by rw [hck v hv])
  rw [hc, hs]
  exact sum_smul_mem_intSpan R (fun v => (k v : ℚ)) (fun v _ => ⟨k v, rfl⟩)

theorem markedPoint_apply_mem_finiteCone {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) :
    D.markedPoint i ρ ∈ finiteCone ρ := by
  unfold SubdivisionStepData.markedPoint markedPointOf
  split_ifs with h
  · exact mem_finiteCone_of_mem_halfOpenBox h.some_mem.2
  · exact zero_mem_finiteCone_self ρ

open Classical in
theorem inducedFamily_inter_halfOpenBox_subsingleton (hLU : TightSimplexLatticeSaturated) (h25 : ConeInterEqConeInterOfTight) (hMarkedPointOfSubset : MarkedPointOfSubset) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (hBR : ExistsUniqueBoxRepresentative)
    {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {w' : (i : Fin n) → RatVec (r i) → ℚ}
    (hAdmissibleRefined' : D.IsAdmissibleRefinedWeights w') {M' : CellFamily n r} (hM' : IsCompatibleBoxSelection D.X D.s M') :
    ∀ i S, (WeightedPointConfig.mk (D.e * D.s.c) D.A' w').IsSimplex i S → (D.inducedFamily M' i ∩ halfOpenBox S).Subsingleton := by
  intro i S hS
  obtain ⟨ρ, R, hch, hT⟩ := hAdmissibleRefined'.2.2 i S hS
  have hI : IsLinearIndep S := hAdmissibleRefined'.2.1 i S hS
  have hρ : D.s.IsSimplex i ρ := hch.1.isTight
  have hρI : IsLinearIndep ρ := hD.simp i ρ hρ
  have hRρ : R ⊆ ρ := by
    rcases hch.2 with ⟨_, h⟩ | ⟨_, b, _, _, h⟩
    · exact h ▸ subset_rfl
    · exact h ▸ Finset.erase_subset b ρ
  have hGρ : ∀ v ∈ D.chartGenerators i ρ R, v ∈ finiteCone ρ := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact markedPoint_apply_mem_finiteCone D i ρ
    · exact self_mem_finiteCone_of_mem (hRρ hv)
  have hSG : ∀ a ∈ S, a ∈ finiteCone (D.chartGenerators i ρ R) := fun a ha => (Finset.mem_filter.1 (hT.1 ha)).2
  have hwit : ∀ m', m' ∈ D.inducedFamily M' i → m' ∈ halfOpenBox S → ∃ (ω₀ : Finset (RatVec (r i))) (m : RatVec (r i)),
      D.s.IsSimplex i ω₀ ∧ ¬ Marks D.M i ω₀ ∧ ω₀ ⊆ ρ ∧ m ∈ M' i ∧ m ∈ halfOpenBox ρ ∧ m' ∈ finiteCone ω₀ ∧
      m' - m ∈ intSpan ρ := by
    rintro m' ⟨-, ω, m, hω, hfree, hmM, hmbox, hcone, hdiff⟩ hb
    have hmρ : m' ∈ finiteCone ρ := finiteCone_subset_finiteCone_of_mem hGρ (finiteCone_subset_finiteCone_of_mem hSG (mem_finiteCone_of_mem_halfOpenBox hb))
    have hc0 : m' ∈ finiteCone (ω ∩ ρ) := by
      rw [← h25 (r i) (D.s.A i) ω ρ (D.s.w i) (hD.simp i) hω hρ]
      exact ⟨hcone, hmρ⟩
    have hsub : ω ∩ ρ ⊆ ω := Finset.inter_subset_left
    obtain ⟨hbox₀, hdiff₀⟩ := mem_halfOpenBox_and_mem_intSpan_of_subset (hD.simp i ω hω) hsub hmbox hc0 hdiff
    obtain ⟨hω₀, hfree₀⟩ := isSimplex_and_not_marks_of_subset hMarkedPointOfSubset hD.good hD.st hD.simp hD.mark hω hfree hsub
    exact ⟨ω ∩ ρ, m, hω₀, hfree₀, Finset.inter_subset_right, hmM,
      mem_halfOpenBox_of_subset Finset.inter_subset_right hbox₀, hc0,
      AddSubgroup.closure_mono (Finset.coe_subset.2 Finset.inter_subset_right) hdiff₀⟩
  have hR : ∀ m' (ω₀ : Finset (RatVec (r i))), D.s.IsSimplex i ω₀ → ¬ Marks D.M i ω₀ → m' ∈ finiteCone ω₀ →
      m' ∈ halfOpenBox S → ∃ η : RatVec (r i) → ℚ, m' = ∑ a ∈ R, η a • a := by
    intro m' ω₀ hω₀ hfree₀ hc hb
    obtain ⟨ξ, η, hξ, hη, hrep⟩ := exists_eq_smul_add_sum_of_mem_finiteCone_insert (finiteCone_subset_finiteCone_of_mem hSG (mem_finiteCone_of_mem_halfOpenBox hb))
    have hx0 := (hMarkedPointDecompOnSimplex n r D hD i ω₀ hω₀ m' hc).2.2.1 hfree₀
    by_cases hmk : Marks D.M i ρ
    · have hx := (hChartCoeffsOfCombination n r D hD i ρ R hch ξ η hξ hη (fun h => absurd hmk h)).1
      rw [← hrep, hx0] at hx
      exact ⟨η, by rw [hrep, ← hx, zero_smul, zero_add]⟩
    · have hmu : D.markedPoint i ρ = 0 := (not_marks_iff_markedPointOf_eq_zero hD.mark i ρ).1 hmk
      exact ⟨η, by rw [hrep, hmu, smul_zero, zero_add]⟩
  rintro m₁ ⟨hm₁, hb₁⟩ m₂ ⟨hm₂, hb₂⟩
  obtain ⟨ω₁, n₁, hω₁, hf₁, -, hn₁M, hn₁b, hc₁, hd₁⟩ := hwit m₁ hm₁ hb₁
  obtain ⟨ω₂, n₂, hω₂, hf₂, -, hn₂M, hn₂b, hc₂, hd₂⟩ := hwit m₂ hm₂ hb₂
  obtain rfl : n₁ = n₂ := hM'.one i ρ hρ ⟨hn₁M, hn₁b⟩ ⟨hn₂M, hn₂b⟩
  have hdρ : m₁ - m₂ ∈ intSpan ρ := by
    have := (intSpan ρ).sub_mem hd₁ hd₂
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨η₁, he₁⟩ := hR m₁ ω₁ hω₁ hf₁ hc₁ hb₁
  obtain ⟨η₂, he₂⟩ := hR m₂ ω₂ hω₂ hf₂ hc₂ hb₂
  have hdR : m₁ - m₂ ∈ intSpan R := mem_intSpan_subset_of_eq_sum hρI hRρ (fun a => η₁ a - η₂ a)
    (by rw [he₁, he₂, ← Finset.sum_sub_distrib]; simp [sub_smul]) hdρ
  have hdG : m₁ - m₂ ∈ intSpan (D.chartGenerators i ρ R) :=
    AddSubgroup.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ R)) hdR
  have hmN : ∀ m', m' ∈ D.inducedFamily M' i → m' ∈ halfOpenBox S → m' ∈ D.X.spanLattice i (D.e * D.s.c) S :=
    fun m' hm hb => ⟨hm.1, mem_ratSpan_of_mem_halfOpenBox hb⟩
  have hdN : m₁ - m₂ ∈ D.X.spanLattice i (D.e * D.s.c) S := (D.X.spanLattice i (D.e * D.s.c) S).sub_mem
    (hmN m₁ hm₁ hb₁) (hmN m₂ hm₂ hb₂)
  have hdN' : m₁ - m₂ ∈ D.X.lattice i (D.e * D.s.c) ∧ m₁ - m₂ ∈ ratSpan S := hdN
  have hdS := hLU n r D hD i ρ R hch S hT hI (m₁ - m₂) hdG hdN'.1 hdN'.2
  obtain ⟨q, _, huniq⟩ := hBR (r i) S m₁ hI (mem_ratSpan_of_mem_halfOpenBox hb₁)
  have e1 := huniq m₁ ⟨hb₁, by simp⟩
  have e2 := huniq m₂ ⟨hb₂, hdS⟩
  exact e1.trans e2.symm

theorem inducedFamilyIsMarking_of_tightSimplexLatticeSaturated (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) (hMarkedPointOfSubset : MarkedPointOfSubset) (hMarkedPointMapFace : MarkedPointMapFace) (h25 : ConeInterEqConeInterOfTight) (hMarkedPointDecompOnSimplex : MarkedPointDecompositionOnSimplex) (hChartCoeffsOfCombination : ChartCoeffsOfCombination)
    (hLU : TightSimplexLatticeSaturated) (hBR : ExistsUniqueBoxRepresentative) : InducedFamilyIsMarking := by
  intro n r D hD w' hAdmissibleRefined' M' hM'
  exact ⟨mem_lattice_cellCone_ne_zero_of_mem_inducedFamily hBR hD hM', fun j i hji => Set.Subset.antisymm (image_inducedFamily_subset_inter_faceCone hSimplicesCompatibleWithFaces hMarkedPointMapFace hD hM' hji)
    (inducedFamily_inter_faceCone_subset_image hSimplicesCompatibleWithFaces hMarkedPointOfSubset hMarkedPointMapFace hD hM' hji), inducedFamily_inter_halfOpenBox_subsingleton hLU h25 hMarkedPointOfSubset hMarkedPointDecompOnSimplex hChartCoeffsOfCombination hBR hD hAdmissibleRefined' hM'⟩

end Desingularization.SemistableReduction.RationalConeComplexes

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
universe u

section
variable {k : Type u} [CommRing k]

theorem exists_chart_pullToExtension_eq_spanIn (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hgr : GradingProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k)
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K}
    {N D : IdealSheaf k K} {r : ℕ} (hH : RadiusTorsorHypotheses F W V' N D r) {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K']
    [IsScalarTower k K K'] {T : K'} (hTK : IntermediateField.adjoin K {T} = ⊤) {G' : TorusGrading k K' (j + 1)}
    (hG' : G'.pc = extendedGradingPiece F.G T) :
    ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, ∃ C : Subalgebra k K', ∃ S : Set K, IsNormalAffineChart C ∧ G'.IsHomogeneous C ∧ R' ∈ spec C ∧
      spec C ⊆ radiusTorsorOfIdeals F.G V' N D r T ∧ (∃ g ∈ S, g ≠ 0) ∧ (∀ g ∈ S, g ∈ F.G.pc 0) ∧
      algebraMap K K' '' S ⊆ C ∧ ∀ R'' ∈ spec C, pullToExtension V' (pullback F.X F.π) R'' = spanIn R'' (algebraMap K K' '' S) := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  intro R' hR'
  obtain ⟨hMod, hOpen, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  have hWvar : IsNormalVariety W := (hm.var hMod).1
  have hover : LiesOver W F.X := (hm.var hMod).2.2.1.1
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
  obtain ⟨h₁, h₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  have hc := isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK (T := T)
  obtain ⟨hloc', hnorm', -⟩ := hb.pt ⟨_, hc, hRA⟩
  have hAle : A ≤ comapBase R' := fun a ha => le_of_mem_spec hRA (mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩)
  obtain ⟨R, ⟨hRA', hRd⟩, -⟩ := hb.centre (CubeExtension.isLocalSubalgebra_comapBase hloc') hAle
  have hRV : R ∈ V' := hD.2.2.1 hRA'
  obtain ⟨R₀, hR₀X, hR₀d⟩ := hover R (hOpen.1 hRV)
  obtain ⟨A₀, hA₀, hA₀inv, hR₀A₀, hA₀X, S, hSA₀, hS0, hSπ⟩ := F.πdeg0 R₀ hR₀X
  have hA₀R : A₀ ≤ R := (le_of_mem_spec hR₀A₀).trans hR₀d.1
  obtain ⟨f, hfA, hfh, hfU, hA₀f⟩ := hgr.spread hD.2.1 hA₀inv hA₀.1 hRA' hA₀R
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hA'c, hA'spec⟩ := hb.away_chart hD.1 hfA hf0
  have hAA' : A ≤ away A f := le_away A f
  have hA'inv : F.G.IsHomogeneous (away A f) := isHomogeneous_away hgr hD.2.1 hfh
  have hsub' : spec (away A f) ⊆ spec A := by rw [hA'spec]; exact fun R h => h.1
  have hD' : IsRadiusTorsorChartData F.G V' N D (away A f) m₁ m₂ :=
    ⟨hA'c, hA'inv, fun R h => hD.2.2.1 (hsub' h), hAA' hD.2.2.2.1, hAA' hD.2.2.2.2.1, hD.2.2.2.2.2.1,
      hD.2.2.2.2.2.2.1, fun R h => hD.2.2.2.2.2.2.2 R (hsub' h)⟩
  have hq' : m₁ / m₂ ∈ away A f := hAA' hq
  have hCc := isNormalAffineChart_radiusTorsorChart hnf hA'c h₁ h₂ hr hq' hTK (T := T)
  have hCinv := radiusTorsorChart_isHomogeneous hgr hni hD' h₁ h₂ hr hq' hTK hG'
  have hA'R : away A f ≤ R := by
    unfold away
    rw [Algebra.adjoin_le_iff]
    exact Set.union_subset (le_of_mem_spec hRA') (Set.singleton_subset_iff.2 hfU.2.2)
  have hCR' : radiusTorsorChart (away A f) m₁ m₂ r T ≤ R' :=
    radiusTorsorChart_le_of_isIntegrallyClosed hnorm' (hA'R.trans hRd.1) (le_of_mem_spec hRA (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1)
      (le_of_mem_spec hRA (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2)
  have hR'C : R' ∈ spec (radiusTorsorChart (away A f) m₁ m₂ r T) := hb.mid hRA (radiusTorsorChart_mono hAA' m₁ m₂ r T) hCR'
  refine ⟨radiusTorsorChart (away A f) m₁ m₂ r T, S, hCc, hCinv, hR'C, fun R'' h => ⟨away A f, m₁, m₂, hD', h⟩,
    ?_, hS0, ?_, ?_⟩
  · obtain ⟨S₁, -, -, ⟨g, hgS₁, hg0⟩, hS₁⟩ := F.idl A₀ hA₀ hA₀X
    by_contra hne
    push Not at hne
    have hg : g ∈ spanIn R₀ S := by
      rw [← hSπ R₀ hR₀A₀, hS₁ R₀ hR₀A₀]; exact Submodule.subset_span hgS₁
    have hbot : Submodule.span R₀ S = ⊥ := Submodule.span_eq_bot.2 hne
    have hg' : g ∈ Submodule.span R₀ S := hg
    rw [hbot, Submodule.mem_bot] at hg'
    exact hg0 hg'
  · rintro _ ⟨s, hs, rfl⟩
    exact mapToExtensionField_le_radiusTorsorChart (away A f) m₁ m₂ r T ⟨s, hA₀f (hSA₀ hs), rfl⟩
  · intro R'' hR''
    have hloc'' : IsLocalSubalgebra R'' := (hb.spec_iff.1 hR'').1
    have hA'd : away A f ≤ comapBase R'' := fun a ha =>
      le_of_mem_spec hR'' (mapToExtensionField_le_radiusTorsorChart (away A f) m₁ m₂ r T ⟨a, ha, rfl⟩)
    obtain ⟨R₁, ⟨hR₁A', hR₁d⟩, -⟩ := hb.centre (CubeExtension.isLocalSubalgebra_comapBase hloc'') hA'd
    have hR₁V : R₁ ∈ V' := hD'.2.2.1 hR₁A'
    have hloc₁ : IsLocalSubalgebra R₁ := (hb.spec_iff.1 hR₁A').1
    obtain ⟨R₂, ⟨hR₂A₀, hR₂d⟩, -⟩ := hb.centre hloc₁ (hA₀f.trans (le_of_mem_spec hR₁A'))
    have hup : ∀ a ∈ R₁, algebraMap K K' a ∈ R'' := fun a ha => hR₁d.1 ha
    apply Set.Subset.antisymm
    · show ((Submodule.span R'' _ : Submodule R'' K') : Set K') ⊆ ((Submodule.span R'' _ : Submodule R'' K') : Set K')
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨g, ⟨R₃, hR₃V, hd₃, hg⟩, rfl⟩
      have hR₃ : R₃ = R₁ := hv.dom_eq hWvar (hOpen.1 hR₃V) (hOpen.1 hR₁V) (CubeExtension.isLocalSubalgebra_comapBase hloc'') hd₃ hR₁d
      rw [hR₃] at hg
      have hgS : g ∈ spanIn R₁ S := by
        refine spanIn_subset_spanIn ?_ hg
        rintro g' ⟨R₄, hR₄X, hd₄, hg'⟩
        have hR₄ : R₄ = R₂ := hv.dom_eq F.var hR₄X (hA₀X hR₂A₀) hloc₁ hd₄ hR₂d
        rw [hR₄, hSπ R₂ hR₂A₀] at hg'
        exact spanIn_mono hR₂d.1 subset_rfl hg'
      exact CubeExtension.algebraMap_mem_spanIn_image hup hgS
    · show ((Submodule.span R'' _ : Submodule R'' K') : Set K') ⊆ ((Submodule.span R'' _ : Submodule R'' K') : Set K')
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      apply Submodule.subset_span
      refine ⟨s, ⟨R₁, hR₁V, hR₁d, ?_⟩, rfl⟩
      exact Submodule.subset_span ⟨R₂, hA₀X hR₂A₀, hR₂d, by rw [hSπ R₂ hR₂A₀]; exact Submodule.subset_span hs⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorChart

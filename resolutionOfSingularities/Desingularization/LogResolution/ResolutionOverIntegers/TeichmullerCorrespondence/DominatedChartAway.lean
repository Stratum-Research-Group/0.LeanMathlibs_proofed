import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LaurentChartGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh]

theorem mem_spec_of_dominates (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {A S R : Subalgebra Λ K}
    (hAX : spec A ⊆ X) (hS : IsLocalSubalgebra S) (hAS : A ≤ S) (hR : R ∈ X) (hdom : Dominates S R) : R ∈ spec A := by
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hS hAS
  have heq := hVar.dom_eq hX (hAX hR₁) hR hS hd₁ hdom
  rw [← heq]
  exact hR₁

theorem exists_chart_adjoinCoords_away_of_dominates (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj')
    (O' : PointSpace Λ K) (hO : IsOpenSubspace O' F.X) (hLocallyProduct : IsZariskiLocallyProduct F.X Fh.X) {R'h : Subalgebra Λ Kh} (hR'h : R'h ∈ Fh.X)
    {R : Subalgebra Λ K} (hR : R ∈ O') (hdom : Dominates (comapBase R'h) R) :
    ∃ (Ach : Subalgebra Λ K) (n : ℕ) (z : Fin n → Kh) (_ : AlgebraicIndependent K z) (D₀ : Kh) (f : K),
      IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ F.X ∧ D₀ ∈ adjoinCoords Ach z ∧ D₀ ≠ 0 ∧ IsUnitIn R'h D₀ ∧ f ∈ Ach ∧ IsUnitIn R f ∧
      spec (away Ach f) ⊆ O' ∧ IsNormalAffineChart (away (adjoinCoords Ach z) (D₀ * algebraMap K Kh f)) ∧
      spec (away (adjoinCoords Ach z) (D₀ * algebraMap K Kh f)) ⊆ preimageSpace Fh.X O' ∧
      R'h ∈ spec (away (adjoinCoords Ach z) (D₀ * algebraMap K Kh f)) := by
  obtain ⟨Ach, e₁, e₂, z, h, hAch, hAX, hz, hh, h0, hR'B, hBX⟩ := hLocallyProduct R'h hR'h
  have hz0 : ∀ i, z i ≠ 0 := fun i => hz.ne_zero i
  obtain ⟨N, hN⟩ := exists_unitCoordsProd_pow_mul_mem_adjoinCoords Ach z hz0 hh
  set D₀ := unitCoordsProd z ^ N * h * unitCoordsProd z with hD₀
  have hzm0 : unitCoordsProd z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz0 _
  have hD₀0 : D₀ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hzm0) h0) hzm0
  have hD₀L : D₀ ∈ adjoinCoords Ach z := Subalgebra.mul_mem _ hN (unitCoordsProd_mem_adjoinCoords Ach z)
  have hBeq := adjoin_laurentChartGenerators_inv_eq_away Ach z hz0 h0 N hN
  change R'h ∈ spec (Algebra.adjoin Λ (laurentChartGenerators Ach z ∪ {h⁻¹})) at hR'B
  change spec (Algebra.adjoin Λ (laurentChartGenerators Ach z ∪ {h⁻¹})) ⊆ Fh.X at hBX
  rw [hBeq] at hR'B hBX
  obtain ⟨hlocR'h, hBle, -⟩ := (hB.spec_iff (A := away (adjoinCoords Ach z) D₀) (R := R'h)).mp hR'B
  have hLpR'h : adjoinCoords Ach z ≤ R'h := (le_away _ _).trans hBle
  have hupK : ∀ a ∈ Ach, algebraMap K Kh a ∈ adjoinCoords Ach z := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩))
  have hAS : Ach ≤ comapBase R'h := fun a ha => hLpR'h (hupK a ha)
  have hRA : R ∈ spec Ach := mem_spec_of_dominates hB hVar F.var hAX (isLocalSubalgebra_comapBase hlocR'h) hAS (hO.1 hR) hdom
  obtain ⟨f, hfA, hfu, hfO⟩ := hVar.basis hO hR hAch hRA
  have hf0 : f ≠ 0 := hfu.2.1
  set f' := algebraMap K Kh f
  have hf'0 : f' ≠ 0 := fun h => hf0 ((map_eq_zero_iff _ (algebraMap K Kh).injective).mp h)
  have hf'L : f' ∈ adjoinCoords Ach z := hupK f hfA
  have hDeq : away (adjoinCoords Ach z) (D₀ * f') = away (away (adjoinCoords Ach z) D₀) f' :=
    away_mul _ hD₀L hf'L hD₀0 hf'0
  have hsub : spec (away (adjoinCoords Ach z) (D₀ * f')) ⊆ Fh.X := by
    rw [hDeq]
    exact (spec_away_subset hB (le_away _ _ hf'L) hf'0).trans hBX
  have hf'inv : ∀ R'' ∈ spec (away (adjoinCoords Ach z) (D₀ * f')), f'⁻¹ ∈ R'' := by
    intro R'' hR''
    have hle := ((hB.spec_iff (A := away (adjoinCoords Ach z) (D₀ * f')) (R := R'')).mp hR'').2.1
    apply hle
    rw [hDeq]
    exact inv_self_mem_away _ _
  have hR'hin : R'h ∈ spec (away (adjoinCoords Ach z) (D₀ * f')) := by
    apply hVar.chart_mem Fh.var hsub hR'h
    apply Algebra.adjoin_le
    rintro x (hx | rfl)
    · exact hLpR'h hx
    · rw [mul_inv]
      refine Subalgebra.mul_mem _ (hBle (inv_self_mem_away _ _)) ?_
      have hfi : (f⁻¹ : K) ∈ comapBase R'h := hdom.1 hfu.2.2
      rw [mem_comapBase, map_inv₀] at hfi
      exact hfi
  have hchart : IsNormalAffineChart (away (adjoinCoords Ach z) (D₀ * f')) :=
    isNormalAffineChart_of_spec_subset hB hVar Fh.var (fg_away (adjoinCoords_fg hAch.1 z) _) ⟨R'h, hR'hin⟩ hsub
  refine ⟨Ach, e₁ + e₂, z, hz, D₀, f, hAch, hRA, hAX, hD₀L, hD₀0,
    ⟨hLpR'h hD₀L, hD₀0, hBle (inv_self_mem_away _ _)⟩, hfA, hfu, hfO, hchart, ?_, hR'hin⟩
  intro R'' hR''
  refine ⟨hsub hR'', ?_⟩
  obtain ⟨hloc'', hle'', -⟩ := (hB.spec_iff (A := away (adjoinCoords Ach z) (D₀ * f')) (R := R'')).mp hR''
  have hAS'' : Ach ≤ comapBase R'' := fun a ha => hle'' (le_away _ _ (hupK a ha))
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc'') hAS''
  refine ⟨R₁, hfO ?_, hd₁⟩
  rw [(hB.away_chart hAch hfA hf0).2]
  refine ⟨hR₁, ?_⟩
  by_contra hnu
  have hfR₁ : f ∈ R₁ := ((hB.spec_iff (A := Ach) (R := R₁)).mp hR₁).2.1 hfA
  have hnon : f ∈ nonUnitsIn (comapBase R'') := hd₁.2 ⟨hfR₁, hnu⟩
  apply hnon.2
  refine ⟨hAS'' hfA, hf0, ?_⟩
  rw [mem_comapBase, map_inv₀]
  exact hf'inv R'' hR''

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct

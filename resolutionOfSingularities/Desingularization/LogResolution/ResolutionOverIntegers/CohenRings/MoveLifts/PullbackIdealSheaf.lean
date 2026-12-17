import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WeightedGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartComap
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N j : ℕ}

def pullbackIdealSheaf (ι : Kb →ₐ[k] K) (π : IdealSheaf k Kb) : IdealSheaf k K := fun R' => spanIn R' (ι '' π (R'.comap ι))

theorem isGradedSubalgebra_bot (G : TorusGrading k K j) : G.IsGradedSubalgebra (⊥ : Subalgebra k K) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨?_, hx⟩)
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one

theorem isGradedSubalgebra_productChart (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (hgen : IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤) (G : TorusGrading k Kb j)
    (w : Fin N → Fin j → ℤ) {A : Subalgebra k Kb} (hA : G.IsGradedSubalgebra A) {h : K} (hh : h ∈ weightComponent ι β G w 0) :
    (weightedGrading ι β hind hgen G w).IsGradedSubalgebra (productChart ι β A h) := by
  have hG := homogeneousDecomposition_of_spec k (subalgebraSpec_properties k)
  let S : Set K := (ι '' {a | a ∈ A ∧ ∃ l, a ∈ G.pc l}) ∪ Set.range β ∪ {h⁻¹}
  have hS : ∀ f ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous (weightedGrading ι β hind hgen G w) f := by
    rintro f ((⟨a, ⟨-, l, hl⟩, rfl⟩ | ⟨b, rfl⟩) | rfl)
    · exact ⟨l, map_mem_weightComponent ι β w hl⟩
    · exact ⟨w b, var_mem_weightComponent ι β G w b⟩
    · exact ⟨-0, inv_mem_weightComponent 0 h hh⟩
  have heq : productChart ι β A h = Algebra.adjoin k (((⊥ : Subalgebra k K) : Set K) ∪ S) := by
    apply le_antisymm
    · rw [productChart, Algebra.adjoin_le_iff]
      rintro x ((⟨a, ha, rfl⟩ | hx) | hx)
      · have ha' := hA ha
        refine Submodule.iSup_induction _ (motive := fun a =>
          ι a ∈ Algebra.adjoin k (((⊥ : Subalgebra k K) : Set K) ∪ S)) ha' ?_ (by simp) ?_
        · intro l a hal
          rw [Submodule.mem_inf] at hal
          exact Algebra.subset_adjoin (Or.inr (Or.inl (Or.inl ⟨a, ⟨hal.2, l, hal.1⟩, rfl⟩)))
        · intro a a' h1 h2
          rw [map_add]; exact add_mem h1 h2
      · exact Algebra.subset_adjoin (Or.inr (Or.inl (Or.inr hx)))
      · exact Algebra.subset_adjoin (Or.inr (Or.inr hx))
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | ((⟨a, ⟨ha, -⟩, rfl⟩ | hx) | hx))
      · exact (Subalgebra.mem_carrier.1 hx |> fun h' => (bot_le : (⊥ : Subalgebra k K) ≤ _) h')
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
      · exact Algebra.subset_adjoin (Or.inr hx)
  rw [heq]
  exact hG.adjoin (isGradedSubalgebra_bot _) hS

theorem map_comap_le (ι : Kb →ₐ[k] K) (R' : Subalgebra k K) : (R'.comap ι).map ι ≤ R' := by
  rintro _ ⟨y, hy, rfl⟩
  exact hy

theorem pullbackIdealSheaf_isGeneratedOn (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β) (π : IdealSheaf k Kb)
    {A : Subalgebra k Kb} {h : K} (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) {T : Set Kb} (hTA : T ⊆ A)
    (hT : ∀ R ∈ spec A, π R = spanIn R T) : IsGeneratedOn (productChart ι β A h) (pullbackIdealSheaf ι π) (ι '' T) := by
  refine ⟨?_, fun R' hR' => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, hTA ha, rfl⟩))
  · have hc := comap_mem_spec_of_mem_spec_productChart ι β hind A hh h0 hR'
    change spanIn R' (ι '' π (R'.comap ι)) = spanIn R' (ι '' T)
    rw [hT _ hc]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts.spanIn_image_spanIn ι (map_comap_le ι R') T

theorem pullbackIdealSheaf_eq_spanIn_singleton (ι : Kb →ₐ[k] K) (π : IdealSheaf k Kb) (R' : Subalgebra k K) {g : Kb}
    (hg : π (R'.comap ι) = spanIn (R'.comap ι) {g}) : pullbackIdealSheaf ι π R' = spanIn R' {ι g} := by
  change spanIn R' (ι '' π (R'.comap ι)) = _
  rw [hg]
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts.spanIn_image_spanIn_singleton ι (map_comap_le ι R') g

theorem one_mem_comap_of_one_mem_pullbackIdealSheaf (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (π : IdealSheaf k Kb) {A : Subalgebra k Kb} {h : K} (hh : h ∈ adjoinVars ι β A) (h0 : h ≠ 0) {T : Set Kb} (hTA : T ⊆ A)
    (hT : ∀ R ∈ spec A, π R = spanIn R T) {R' : Subalgebra k K} (hR' : R' ∈ spec (productChart ι β A h))
    (h1 : (1 : K) ∈ pullbackIdealSheaf ι π R') : (1 : Kb) ∈ π (R'.comap ι) := by
  have hB := subalgebraSpec_properties k
  have hc := comap_mem_spec_of_mem_spec_productChart ι β hind A hh h0 hR'
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  have hAR : A ≤ R'.comap ι := (hB.spec_iff.1 hc).2.1
  by_contra hn
  have hsub : ι '' π (R'.comap ι) ⊆ nonUnitsIn R' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hT _ hc] at hx hn
    have hxR : x ∈ R'.comap ι := by
      have : spanIn (R'.comap ι) T ⊆ (R'.comap ι : Set Kb) := by
        intro y hy
        refine Submodule.span_induction (p := fun y _ => y ∈ R'.comap ι) (fun z hz => hAR (hTA hz)) (zero_mem _)
          (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r _ _ h2 => ?_) hy
        rw [Subalgebra.smul_def]; exact mul_mem r.2 h2
      exact this hx
    refine ⟨hxR, fun hu => hn ?_⟩
    have hu' := isUnitIn_comap ι hu
    have : x⁻¹ * x ∈ spanIn (R'.comap ι) T := by
      have := Submodule.smul_mem (Submodule.span (R'.comap ι) T) (⟨x⁻¹, hu'.2.2⟩ : R'.comap ι) hx
      rwa [Subalgebra.smul_def] at this
    rwa [inv_mul_cancel₀ hu'.2.1] at this
  have h2 : spanIn R' (ι '' π (R'.comap ι)) ⊆ nonUnitsIn R' := by
    rw [← hB.nonU_add hloc]
    exact Submodule.span_mono hsub
  exact (h2 h1).2 ⟨one_mem _, one_ne_zero, by simp⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProjectionPreservesSncPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.RegularLocalRingComap
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartRingConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ProductPullbackNormAndSncPrincipal
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

def PartOfRegularSystemOfParametersAscends (k : Type u) [Field k] : Prop :=
  ∀ (Kb K : Type u) [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ} (ι : Kb →ₐ[k] K) (β : Fin N → K),
    AlgebraicIndependent ι.fieldRange β → IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤ →
    ∀ (A : Subalgebra k Kb) (h : K) (R' : Subalgebra k K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A →
    h ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β) → h ≠ 0 → R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ι β A h) →
    ∀ [IsLocalRing (R'.comap ι)] [IsLocalRing R'] [IsRegularLocalRing (R'.comap ι)] {s : ℕ} (x : Fin s → R'.comap ι),
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x → Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => (⟨ι (x l), (x l).2⟩ : R'))

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radicalIn_spanIn_singleton_eq_of_dvd {R : Subalgebra k K} {a b : K} (hab : ∃ r ∈ R, a = r * b)
    (hba : ∃ M : ℕ, ∃ r ∈ R, b ^ M = r * a) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {a}) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R {b} := by
  obtain ⟨r, hr, hab⟩ := hab
  obtain ⟨M, r', hr', hba⟩ := hba
  ext f
  constructor
  · rintro ⟨hf, n, hn⟩
    rw [globalSpanIn_globalSpanIn_of_le le_rfl] at hn
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨hf, n, Submodule.mem_span_singleton.2 ⟨t * ⟨r, hr⟩, ?_⟩⟩
    rw [← ht, Subalgebra.smul_def, Subalgebra.smul_def, hab]
    simp only [MulMemClass.coe_mul]; ring
  · rintro ⟨hf, n, hn⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨hf, n * M, Submodule.subset_span (Submodule.mem_span_singleton.2 ⟨t ^ M * ⟨r', hr'⟩, ?_⟩)⟩
    rw [pow_mul, ← ht]
    simp only [Subalgebra.smul_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow, smul_eq_mul]
    rw [mul_pow, hba]
    ring
end

theorem isSncProdChartOfIsSnc_of_regularParamsAscend (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hC : PartOfRegularSystemOfParametersAscends k) : TiltSeminormPointsCoverOfMoveRefinement.IsSncProdChartOfIsSnc k := by
  intro Kb K _ _ _ _ N ι β hind hgen A h R' g hA hh h0 hR' hgA hs
  classical
  have hB0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hG0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) hB0
  have hV0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := k) hB0 hG0
  have hI0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := k) hB0 hG0 hV0
  have hAB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hc : R'.comap ι ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A := WeightedProductChart.comap_mem_spec_of_mem_spec_productChart ι β hind A hh h0 hR'
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨C, -⟩ := hs
    obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
    set m : Kb := ((∏ i, C.e i ^ a₀ i : Kbˣ) : Kb) with hm
    have hmR : m ∈ R'.comap ι := C.mem a₀ ha₀
    have hmm : m ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (R'.comap ι) {m} := ⟨hmR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [← hrad] at hmm
    obtain ⟨-, n, hn⟩ := hmm
    have hz : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ι) {(0 : Kb)}, y ∈ (⊥ : Submodule (R'.comap ι) Kb) := fun y hy => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [smul_zero]; exact Submodule.zero_mem _
    have h0' := (Submodule.span_le.2 hz) hn
    rw [Submodule.mem_bot] at h0'
    exact Units.ne_zero _ (pow_eq_zero_iff'.1 h0').1
  have hX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) := hV0.spec_var hA
  have hπ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) :=
    hI0.loc (fun R hR => ⟨A, {g}, hA, hR, ⟨Set.singleton_subset_iff.2 hgA, fun _ _ => rfl⟩, g, rfl, hg0⟩)
  obtain ⟨_, hreg, s, x, α, hx, hα, hπx⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc k) _ _ _ hX hc hπ ⟨hs, g, rfl⟩
  have hlocR' : IsLocalRing R' := hAB.loc_iff.1 (hAB.spec_iff.1 hR').1
  have hreg' : IsRegularLocalRing R' := WeightedProductChart.isRegularLocalRing_of_isRegularLocalRing_comap ι β hind hgen hA hh h0 hR' hreg
  have hx' := hC Kb K ι β hind hgen A h R' hA hh h0 hR' x hx
  obtain ⟨c, y, -, hspan, hdim⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_complement_of_isPartOfRegularSystemOfParameters _ hx'
  have hch := (WeightedProductChart.isAffineChart_productChart_and_spec_eq ι β hind hgen A hA h hh h0).1
  set x' : Fin s → R' := fun l => ⟨ι (x l), (x l).2⟩ with hx'def
  have hrange : Set.range (Fin.append x' y) = Set.range x' ∪ Set.range y := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · left; exact ⟨l, (Fin.append_left x' y l).symm⟩
      · right; exact ⟨l, (Fin.append_right x' y l).symm⟩
    · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨Fin.castAdd c l, Fin.append_left x' y l⟩
      · exact ⟨Fin.natAdd s l, Fin.append_right x' y l⟩
  have hprod : ((∏ i ∈ Finset.univ.map ⟨Fin.castAdd c, Fin.castAdd_injective s c⟩, Fin.append x' y i : R') : K) =
      ∏ l, ι (x l) := by
    rw [Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, Fin.append_left, SubmonoidClass.coe_finsetProd, hx'def]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : R'.comap ι, g = (u₀ : Kb) * ((∏ l, x l ^ α l : R'.comap ι) : Kb) := by
    have : g ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ι) {g} := Submodule.subset_span rfl
    rw [hπx] at this
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨t, ht.symm⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : R'.comap ι, ((∏ l, x l ^ α l : R'.comap ι) : Kb) = (u₁ : Kb) * g := by
    have : ((∏ l, x l ^ α l : R'.comap ι) : Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ι) {g} := by
      rw [hπx]; exact Submodule.subset_span rfl
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨t, ht.symm⟩
  have hιprod : ι ((∏ l, x l ^ α l : R'.comap ι) : Kb) = ∏ l, ι (x l) ^ α l := by
    simp only [SubmonoidClass.coe_finsetProd, map_prod, SubmonoidClass.coe_pow, map_pow]
  have hxR : ∀ l, ι (x l) ∈ R' := fun l => (x l).2
  refine (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions.strictNormalCrossingsRegular k K _ R' ⟨_, hch, hR'⟩).2 ⟨hreg', _, Fin.append x' y,
    Finset.univ.map ⟨Fin.castAdd c, Fin.castAdd_injective s c⟩, by rw [hrange]; exact hspan, hdim, ?_⟩
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.radicalIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ι g}) = _
  rw [hprod]
  apply radicalIn_spanIn_singleton_eq_of_dvd
  · refine ⟨ι u₀ * ∏ l, ι (x l) ^ (α l - 1), R'.mul_mem u₀.2 (prod_mem fun l _ => pow_mem (hxR l) _), ?_⟩
    rw [hu₀, map_mul, hιprod, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [← pow_succ, Nat.sub_add_cancel (hα l)]
  · refine ⟨∑ l, α l, (∏ l, ι (x l) ^ (∑ l', α l' - α l)) * ι u₁,
      R'.mul_mem (prod_mem fun l _ => pow_mem (hxR l) _) u₁.2, ?_⟩
    rw [mul_assoc, ← map_mul, ← hu₁, hιprod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))]

theorem projectionPreservesNormAndSncPrincipal_of_regularParamsAscend (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hN : NormalizedBlowupCommutesWithProjection kb) (hC : PartOfRegularSystemOfParametersAscends kb)
    (hD : SncDescendsFromProductChart kb) : ProjectionPreservesNormAndSncPrincipal kb :=
  projectionPreservesNormAndSncPrincipal_of_isSncProdChartOfIsSnc kb hN (isSncProdChartOfIsSnc_of_regularParamsAscend kb hC) hD

end ProductPullbackNormAndSncPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelSncPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.AffineCoverCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartTorusProperties
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularLocalRingNormalCrossings
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

open Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

universe u

theorem isRegular_principal_snc_of_isSimpleNormalCrossingsAt {k K : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] {X : Scheme.{u}} [IsIntegral X]
    [QuasiSeparatedSpace X] (M₀ : FunctionFieldModel X k K) (D : Set X) (I₀ : X.IdealSheafData)
    (hsupp : ∀ y, y ∈ I₀.support ↔ y ∈ D ∨ ¬ IsRegularLocalRing (X.presheaf.stalk y))
    (hrad : I₀ = Scheme.IdealSheafData.vanishingIdeal I₀.support) (x : X) (hx : StrictLogResolution.IsSimpleNormalCrossingsAt X D x) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧ IsPrincipalAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) ∧ IsSimpleNormalCrossingsAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) := by
  classical
  obtain ⟨hreg, m, z, S, hspan, hdim, hD⟩ := hx
  haveI := hreg
  refine ⟨hreg, ?_⟩
  set g : X.presheaf.stalk x := ∏ i ∈ S, z i with hgdef
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let V' : X.affineOpens := ⟨V, hV⟩
  have hxV' : x ∈ (V' : X.Opens) := hxV
  set I := I₀.ideal V' with hIdef
  have hI : I.radical = I := by
    have h1 : I₀.radical = I₀ := by
      rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← hrad]
    rw [hIdef]
    conv_rhs => rw [← h1]
    rfl
  have hopen : IsOpen {y : X | IsRegularLocalRing (X.presheaf.stalk y)} :=
    isOpenRegularLocus_of_dimensionFormula k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.dimensionFormula k) K X M₀
  have hkey : ∀ (y : X) (h : y ⤳ x) (hy : y ∈ V),
      (∀ b ∈ I, ¬ IsUnit ((X.presheaf.germ V y hy).hom b)) ↔
        ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom g) := by
    intro y h hy
    have hy' : y ∈ (V' : X.Opens) := hy
    have hregy : IsRegularLocalRing (X.presheaf.stalk y) := h.mem_open hopen hreg
    have e1 : y ∈ I₀.support ↔ ∀ b ∈ I, ¬ IsUnit ((X.presheaf.germ V y hy).hom b) := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hy', Scheme.mem_zeroLocus_iff]
      refine forall₂_congr fun b _ => ?_
      rw [Scheme.mem_basicOpen X b y hy]
    rw [← e1, hsupp y, ← hD y h]
    simp [hregy]
  have hg : (Ideal.span {g}).radical = Ideal.span {g} := RegularLocalStalks.radical_span_prod_eq_of_span_eq_maximalIdeal z hspan hdim S
  have hJ := RegularLocalStalks.map_germ_eq_span_singleton_of_radical_eq hV hxV I hI g hkey hg
  set R := M₀.stalkSubalgebra x with hRdef
  haveI hRl : IsLocalRing R := SimpleNormalCrossingsStalks.isLocalRing_stalkSubalgebra M₀ x
  let e := VarietyCharts.stalkEquiv M₀ x
  set c : K := (e g : K) with hcdef
  let T := VarietyCharts.sectionsToField M₀ (V' : X.Opens) (VarietyCharts.genericPoint_mem hxV') '' (I : Set Γ(X, (V' : X.Opens)))
  have hTx : M₀.idealOfSheaf I₀ R = spanIn R T := VarietyCharts.idealOfSheaf_stalkSubalgebra M₀ I₀ V' x hxV'
  have hψ : ∀ a : Γ(X, V), VarietyCharts.sectionsToField M₀ (V' : X.Opens) (VarietyCharts.genericPoint_mem hxV') a = (e ((X.presheaf.germ V x hxV).hom a) : K) := by
    intro a
    rw [SimpleNormalCrossingsStalks.coe_stalkEquiv]
    exact (VarietyCharts.stalkToField_germ M₀ (V' : X.Opens) x hxV' a).symm
  have hprin : M₀.idealOfSheaf I₀ R = spanIn R {c} := by
    rw [hTx]
    apply le_antisymm
    · show ((Submodule.span R T : Submodule R K) : Set K) ⊆ (Submodule.span R {c} : Submodule R K)
      apply Submodule.span_le.2
      rintro _ ⟨a, ha, rfl⟩
      have hm : (X.presheaf.germ V x hxV).hom a ∈ Ideal.span {g} := hJ ▸ Ideal.mem_map_of_mem _ ha
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hm
      rw [hψ, ← hr, map_mul]
      have : ((e r * e g : R) : K) = e r • c := by
        rw [Subalgebra.coe_mul, hcdef]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · show ((Submodule.span R {c} : Submodule R K) : Set K) ⊆ (Submodule.span R T : Submodule R K)
      apply Submodule.span_le.2
      rintro _ rfl
      let N : Ideal (X.presheaf.stalk x) :=
        Ideal.comap (e : X.presheaf.stalk x →+* R) ((Submodule.span R T).comap (Algebra.linearMap R K))
      have hIN : Ideal.map (X.presheaf.germ V x hxV).hom I ≤ N := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        show (Algebra.linearMap R K) (e ((X.presheaf.germ V x hxV).hom a)) ∈ Submodule.span R T
        exact Submodule.subset_span ⟨a, ha, (hψ a)⟩
      have hgN : g ∈ N := hIN (hJ ▸ Ideal.mem_span_singleton_self g)
      exact hgN
  refine ⟨⟨c, hprin⟩, ?_⟩
  have hpt : IsPoint R := RegularLocalStalks.isPoint_stalkSubalgebra_of_isRegularLocalRing M₀ x hreg
  haveI hRreg : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv e
  refine ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k) K (M₀.idealOfSheaf I₀) R hpt).2 ⟨hRreg, m, fun i => e (z i), S, ?_, ?_, ?_⟩
  · have h1 : Ideal.map e (Ideal.span (Set.range z)) = Ideal.span (Set.range fun i => e (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [← Ideal.comap_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [← ringKrullDim_eq_of_ringEquiv e, hdim]
  · have hp : (∏ i ∈ S, e (z i) : R) = e g := by rw [hgdef, map_prod]
    rw [hp, hprin]
    ext f
    simp only [radicalIn, spanIn, Set.mem_ofPred_eq, Submodule.span_eq]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

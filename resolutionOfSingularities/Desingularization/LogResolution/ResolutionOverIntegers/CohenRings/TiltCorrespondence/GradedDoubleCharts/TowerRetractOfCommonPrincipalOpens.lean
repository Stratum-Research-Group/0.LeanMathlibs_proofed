import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductTiltInvertibleIdealRoot
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalTrivialityOfPrincipalOpens
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.NonHomogeneousTowerRetract
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
universe u
variable {p : ℕ} [Fact p.Prime]

theorem towerRetractOverNonHomogeneous_of_hasCommonPrincipalOpens (Λ : Type u) [CommRing Λ] (hDP : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasCommonHomogeneousPrincipalOpens Λ) {m : ℕ} (t : Fin m → Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TowerRetractOverNonHomogeneous (p := p) Λ t := by
  intro K K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι X₃ hT hι _
  have hLA := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality.locallyTrivialOverEveryChartOfSome_of_hasCommonHomogeneousPrincipalOpens Λ hDP
  obtain ⟨-, ⟨-, -, hon1, hltg1, -, -, hgr1, -⟩, ⟨-, -, hon2, hltg2, -, -, -, -, -, -, hgr2, -⟩,
    ⟨hchAA, hF₃X, hon3, hltg3, -, -, hgr3, -⟩⟩ := hT
  have hLT1 := hLA K K₁ jj jj F.G F₁.G F.X F₁.X F.var F₁.var hltg1
  have hLT2 := hLA K₁ K₂ jj (jj + r) F₁.G F₂.G F₁.X F₂.X F₁.var F₂.var hltg2
  have hLT3 := hLA K₂ K₃ (jj + r) (jj + r) F₂.G F₃.G F₂.X F₃.X F₂.var F₃.var hltg3
  intro zc R₀ hzc hR₀
  obtain ⟨h₁, e₁, e₂, z₁, P₁, R₁, hh₁, hh₁0, hR₀h₁, hB₁c, hB₁i, hB₁X, hm₁, hR₁, hu₁⟩ :=
    exists_awayMixedLaurentExtension_chart_over F₁.var hLT1 hon1.2 id (fun l x hx => hgr1 l x hx) zc.chart hzc.1 zc.sub hR₀
  obtain ⟨h₂, e₃, e₄, z₂, P₂, R₂, hh₂, hh₂0, hR₁h₂, hB₂c, hB₂i, hB₂X, hm₂, hR₂, hu₂⟩ :=
    exists_awayMixedLaurentExtension_chart_over F₂.var hLT2 hon2.2 (extendWeight jj r) (fun l x hx => hgr2 l x hx) hB₁c hB₁i hB₁X hR₁
  obtain ⟨h₃, e₅, e₆, z₃, P₃, R₃, hh₃, hh₃0, hR₂h₃, -, -, hB₃X, hm₃, -, -⟩ :=
    exists_awayMixedLaurentExtension_chart_over F₃.var hLT3 hon3.2 id (fun l x hx => hgr3 l x hx) hB₂c hB₂i hB₂X hR₂
  obtain ⟨-, hu₂U⟩ := hu₁ h₂ (isUnitIn_of_mem_spec_adjoinInverse hh₂ hh₂0 hR₁h₂)
  have hu₂A := (hm₁ h₂ hh₂).2
  obtain ⟨-, hv₃U⟩ := hu₂ h₃ (isUnitIn_of_mem_spec_adjoinInverse hh₃ hh₃0 hR₂h₃)
  have hv₃B := (hm₂ h₃ hh₃).2
  obtain ⟨-, hu₃U⟩ := hu₁ _ hv₃U
  have hf₁ : ∀ c : Λ, algebraMap K K₁ (algebraMap Λ K c) = algebraMap Λ K₁ c :=
    fun c => (IsScalarTower.algebraMap_apply Λ K K₁ c).symm
  have hf₂ : ∀ c : Λ, algebraMap K₁ K₂ (algebraMap Λ K₁ c) = algebraMap Λ K₂ c :=
    fun c => (IsScalarTower.algebraMap_apply Λ K₁ K₂ c).symm
  have hM1 := P₁.mapsTo_adjoin_inv hf₁ (T := Algebra.adjoin Λ ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h₁ : Set K) ∪ {(P₁.E h₂)⁻¹}))
    (P₁.mapsTo_mono hm₁ le_rfl (fun x hx => Algebra.subset_adjoin (Or.inl hx))) hh₂ hu₂U.2.1
    (Algebra.subset_adjoin (Or.inr rfl))
  have hu₃A := (hM1 _ hv₃B).2
  obtain ⟨h, hhA, hh0, hR₀h, hle, hi2, hi3⟩ := exists_adjoinInverse_inv_mem hR₀ hh₁ hh₁0 hR₀h₁ hu₂A hu₂U hu₃A hu₃U
  have hM1' := P₁.mapsTo_adjoin_inv hf₁ (T := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h) (P₁.mapsTo_mono hm₁ le_rfl hle) hh₂ hu₂U.2.1 hi2
  have hM1'' := P₁.mapsTo_adjoin_inv hf₁ hM1' hv₃B hu₃U.2.1 hi3
  have hM2 := P₂.mapsTo_adjoin_inv hf₂ (T := Algebra.adjoin Λ ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse (awayMixedLaurentExtension zc.A h₁ z₁) h₂ : Set K₁) ∪ {(P₂.E h₃)⁻¹}))
    (P₂.mapsTo_mono hm₂ le_rfl (fun x hx => Algebra.subset_adjoin (Or.inl hx))) hh₃ hv₃U.2.1
    (Algebra.subset_adjoin (Or.inr rfl))
  have hM123 := RetractingPlace.mapsTo_comp hm₃ (RetractingPlace.mapsTo_comp hM2 hM1'')
  set Pl := (P₁.comp P₂).comp P₃ with hPl
  have hιF : ∀ x, ι x = ((algebraMap K₂ K₃).comp ((algebraMap K₁ K₂).comp (algebraMap K K₁))) x :=
    fun x => by rw [hι]; rfl
  have hEι : ∀ x, Pl.E (ι x) = x := fun x => by rw [hιF]; exact Pl.E_f x
  have hfΛ : ∀ c : Λ, ((algebraMap K₂ K₃).comp ((algebraMap K₁ K₂).comp (algebraMap K K₁))) (algebraMap Λ K c) =
      algebraMap Λ K₃ c := fun c => by rw [← hιF]; exact ι.commutes c
  have hιA : ∀ a ∈ zc.A, ι a ∈ awayMixedLaurentExtension (awayMixedLaurentExtension (awayMixedLaurentExtension zc.A h₁ z₁) h₂ z₂) h₃ z₃ := fun a ha => by
    rw [hι]; exact algebraMap_mem_awayMixedLaurentExtension _ _ (algebraMap_mem_awayMixedLaurentExtension _ _ (algebraMap_mem_awayMixedLaurentExtension _ _ ha))
  have hιh := hιA h hhA
  have hιh0 : ι h ≠ 0 := (map_ne_zero ι).2 hh0
  have hMapsToAdjoinInv := Pl.mapsTo_adjoin_inv hfΛ (T := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h) hM123 hιh (by rw [hEι]; exact hh0)
    (by rw [hEι]; exact Algebra.subset_adjoin (Or.inr rfl))
  let _ : Algebra K K₃ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Λ K K₃ := IsScalarTower.of_algebraMap_eq (fun c => (ι.commutes c).symm)
  have hdn : ∀ R' ∈ spec AA, ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R := by
    intro R' hR'
    rw [← hF₃X] at hR'
    obtain ⟨S₂, hS₂, hd₂⟩ := hon3.1 R' hR'
    obtain ⟨S₁, hS₁, hd₁⟩ := hon2.1 S₂ hS₂
    obtain ⟨S₀, hS₀, hd₀⟩ := hon1.1 S₁ hS₁
    refine ⟨S₀, hS₀, ?_⟩
    have e : comapBase (K := K) R' = comapBase (K := K) (comapBase (K := K₁) (comapBase (K := K₂) R')) := by
      ext x
      show ι x ∈ R' ↔ algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)) ∈ R'
      rw [hι]
    rw [e]
    have d1 := dominates_trans (dominates_comapBase_of_le (K := K₁) hd₂.1 hd₂.2) hd₁
    exact dominates_trans (dominates_comapBase_of_le (K := K) d1.1 d1.2) hd₀
  have hAhX : spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h) ⊆ F.X := by
    intro R hR
    have hR' : R ∈ spec (Algebra.adjoin Λ ((zc.A : Set K) ∪ {h⁻¹})) := hR
    rw [spec_adjoin_inv_eq hhA hh0] at hR'
    exact zc.sub hR'.1
  have hspec := spec_adjoin_mapToExtensionField (K := K) (K' := K₃) F.var (AA := AA) (A := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h) hAhX hdn
  have hPch := isNormalAffineChart_adjoin_mapToExtensionField F.var hchAA (by rw [← hF₃X]; exact F₃.var) (fg_adjoinInverse zc.chart.1 h) hAhX hdn
  have hQP : spec (Algebra.adjoin Λ ((awayMixedLaurentExtension (awayMixedLaurentExtension (awayMixedLaurentExtension zc.A h₁ z₁) h₂ z₂) h₃ z₃ : Set K₃) ∪ {(ι h)⁻¹})) ⊆
      spec (Algebra.adjoin Λ ((AA : Set K₃) ∪ (mapToExtensionField (K' := K₃) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h) : Set K₃))) := by
    intro R hR
    rw [hspec]
    have hQR := (mem_spec_iff_isLocalSubalgebra.1 hR).2.1
    rw [spec_adjoin_inv_eq hιh hιh0] at hR
    refine ⟨by rw [← hF₃X]; exact hB₃X hR.1, fun a ha => hQR ?_⟩
    have hle' : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h ≤ (Algebra.adjoin Λ ((awayMixedLaurentExtension (awayMixedLaurentExtension (awayMixedLaurentExtension zc.A h₁ z₁) h₂ z₂) h₃ z₃ : Set K₃) ∪
        {(ι h)⁻¹})).comap ι := by
      refine Algebra.adjoin_le (Set.union_subset (fun b hb => Algebra.subset_adjoin (Or.inl (hιA b hb))) ?_)
      rw [Set.singleton_subset_iff, SetLike.mem_coe, Subalgebra.mem_comap, map_inv₀]
      exact Algebra.subset_adjoin (Or.inr rfl)
    exact hle' ha
  have hPQ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset hQP
  let ρ : Algebra.adjoin Λ ((AA : Set K₃) ∪ (mapToExtensionField (K' := K₃) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h) : Set K₃)) →ₐ[Λ] Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc.A h :=
    { toFun := fun x => ⟨Pl.E x, (hMapsToAdjoinInv x (hPQ x.2)).2⟩
      map_one' := Subtype.ext (by simpa using Pl.residueMap_one)
      map_mul' := fun x y => Subtype.ext (Pl.E_mul (hMapsToAdjoinInv x (hPQ x.2)).1 (hMapsToAdjoinInv y (hPQ y.2)).1)
      map_zero' := Subtype.ext (by simpa using Pl.residueMap_zero)
      map_add' := fun x y => Subtype.ext (Pl.E_add (hMapsToAdjoinInv x (hPQ x.2)).1 (hMapsToAdjoinInv y (hPQ y.2)).1)
      commutes' := fun c => Subtype.ext (by
        show Pl.E (algebraMap Λ K₃ c) = algebraMap Λ K c
        rw [← hfΛ c, Pl.E_f]) }
  refine ⟨h, _, ρ, hhA, hh0, hR₀h, hPch, ?_, fun a ha => Subtype.ext (hEι (a : K))⟩
  rw [hspec, hF₃X]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

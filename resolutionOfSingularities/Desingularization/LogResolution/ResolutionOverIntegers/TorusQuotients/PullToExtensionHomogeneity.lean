import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem pullToExtension_eq_spanIn_image (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {J : IdealSheaf k K} {A₀ : Subalgebra k K} (hA₀X : spec A₀ ⊆ X) {S₀ : Set K}
    (hgen : ∀ R ∈ spec A₀, J R = spanIn R S₀) {A : Subalgebra k K'} (hle : mapToExtensionField (K' := K') A₀ ≤ A) :
    ∀ R'' ∈ spec A, pullToExtension X J R'' = spanIn R'' ((algebraMap K K') '' S₀) := by
  intro R'' hR''
  have hloc : IsLocalSubalgebra R'' := (hB.spec_iff.1 hR'').1
  have hlocd : IsLocalSubalgebra (comapBase (K := K) R'') := CubeExtension.isLocalSubalgebra_comapBase hloc
  have hAR := le_of_mem_spec hR''
  have hA₀d : A₀ ≤ comapBase (K := K) R'' := by
    intro a ha
    have : algebraMap K K' a ∈ R'' := hAR (hle ⟨a, ha, rfl⟩)
    simpa [comapBase] using this
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre hlocd hA₀d
  apply Set.Subset.antisymm
  · unfold pullToExtension spanIn
    intro f hf
    refine (Submodule.span_le.2 ?_) hf
    rintro _ ⟨g, ⟨R₀, hR₀, hd, hg⟩, rfl⟩
    have := hVr.dom_eq hX hR₀ (hA₀X hR₂) hlocd hd hd₂
    subst this
    rw [hgen R₀ hR₂] at hg
    exact map_mem_spanIn_image_of_le_comapBase hd.1 g hg
  · unfold pullToExtension spanIn
    apply Submodule.span_mono
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨h, ⟨R₂, hA₀X hR₂, hd₂, ?_⟩, rfl⟩
    rw [hgen R₂ hR₂]
    exact Submodule.subset_span hh

end

section
variable (k : Type u) [CommRing k]

theorem pullToExtensionIsCoherentHomogeneous_of_chartAxioms (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k)
    (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) : PullToExtensionIsCoherentHomogeneous k := by
  intro K K' _ _ _ _ _ _ _ _ F₀ l X' J hJ
  have loc : ∀ R' ∈ X'.F.X, ∃ (A : Subalgebra k K') (S : Set K'), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ X'.F.G.IsHomogeneous A ∧ R' ∈ spec A ∧
      IsGeneratedOn A (pullToExtension F₀.X J) S ∧ (∀ f ∈ S, IsHomogeneous X'.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
    intro R' hR'
    obtain ⟨-, R, hR, hdR⟩ := FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB K K' F₀ l X' R' hR'
    obtain ⟨A₀, hA₀, hRA₀, hA₀X⟩ := exists_isNormalAffineChart_of_mem F₀.var hR
    obtain ⟨S₀, -, hS₀A, ⟨f₀, hf₀, hf₀0⟩, hgen⟩ := hJ A₀ hA₀ hA₀X
    obtain ⟨A₁, hA₁, hA₁inv, hR'A₁, -⟩ := X'.F.inv R' hR'
    have hBinv : X'.F.G.IsHomogeneous (mapToExtensionField (K' := K') A₀) := by
      rintro x hx
      have hx0 : x ∈ X'.F.G.pc 0 := by
        obtain ⟨a, -, rfl⟩ := hx
        simpa using X'.deg0 a
      exact Submodule.mem_iSup_of_mem 0 ⟨hx0, hx⟩
    have hBfg : (mapToExtensionField (K' := K') A₀).FG := hA₀.1.map _
    have hBR : mapToExtensionField (K' := K') A₀ ≤ R' := by
      rintro _ ⟨a, ha, rfl⟩
      have : a ∈ comapBase (K := K) R' := hdR.1 (le_of_mem_spec hRA₀ ha)
      simpa [comapBase] using this
    obtain ⟨f, hfA, hfH, hfU, hBle⟩ := hG.spread hA₁inv hBinv hBfg hR'A₁ hBR
    have hf0 : f ≠ 0 := hfU.2.1
    obtain ⟨hAc, hspec⟩ := hB.away_chart hA₁ hfA hf0
    refine ⟨away A₁ f, (algebraMap K K') '' S₀, hAc, VarietyProperties.isHomogeneous_away hG hA₁inv hfH, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hspec]
      exact ⟨hR'A₁, hfU⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact hBle ⟨h, hS₀A hh, rfl⟩
    · exact pullToExtension_eq_spanIn_image hB hVr F₀.var hA₀X hgen hBle
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨0, by simpa using X'.deg0 h⟩
    · exact ⟨_, ⟨f₀, hf₀, rfl⟩, fun h => hf₀0 ((map_eq_zero_iff _ (algebraMap K K').injective).1 h)⟩
  refine ⟨hI.loc (fun R' hR' => ?_), hI.inv_loc (fun R' hR' => ?_)⟩
  · obtain ⟨A, S, hA, -, hRA, hgen, -, hne⟩ := loc R' hR'
    exact ⟨A, S, hA, hRA, hgen, hne⟩
  · obtain ⟨A, S, hA, hinv, hRA, hgen, hhom, -⟩ := loc R' hR'
    exact ⟨A, S, hA, hinv, hRA, hgen, hhom⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma

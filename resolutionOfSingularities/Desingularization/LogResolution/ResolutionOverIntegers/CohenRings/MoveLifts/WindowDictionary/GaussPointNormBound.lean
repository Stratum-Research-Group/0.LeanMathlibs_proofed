import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ValuationSubalgebraOfSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open MvPowerSeries

universe u

namespace TorusGaussNorm

theorem gaussNorm_le_one_of_hasCoeffsIn {k K : Type u} [Field k] [Field K] [Algebra k K] (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K)
    {R : Subalgebra k K} (hc : w.HasCenterOn R) {σ : Type} (F : MvPowerSeries σ K) (hF : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) F) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F ≤ 1 :=
  ciSup_le fun d => (hc.2 _ (hF d)).1

theorem idealNormGaussPointLeOfGenerators (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hCh : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k) (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) : IdealNormGaussPointLeOfGenerators k := by
  intro A w η R l hRX hwR hRη hηX hl hv hηt J A' S hA'c hA'i hA'X hRA' hSA hJS t ht hst
  have hk : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set A.K) ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion l).τ f) :=
    Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousCells.hasCoeffsIn_wordExpansion l (fun p hp =>
      (hCh.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hRX ((hCh.word_ok A.c hRX hl).1 p hp)).1)
  have hη1 : ∀ f ∈ R, η.v f ≤ 1 := fun f hf => by
    rw [hv f hf]; exact gaussNorm_le_one_of_hasCoeffsIn w hwR _ (hk f hf)
  have hA'R : A' ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA'
    exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A' q
  have hA'O : A' ≤ valuationSubalgebra η := fun x hx => ⟨hRη (hA'R hx), hη1 x (hA'R hx)⟩
  obtain ⟨R₁, ⟨hR₁, hd⟩, -⟩ := hB.centre (isLocalSubalgebra_valuationSubalgebra η) hA'O
  have hc₁ : η.HasCenterOn R₁ := hasCenter_of_dominates_valuationSubalgebra η hd
  apply Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport.idealNorm_le ht
  intro R' hR'X hc' g hg
  obtain rfl := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.eq_of_hasCenter_of_mem A.F.var hR'X (hA'X hR₁) hc' hc₁
  rw [hJS R' hR₁] at hg
  have hSR' : S ⊆ R' := fun s hs => by
    obtain ⟨q, -, rfl⟩ := hR₁
    exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A' q (hSA hs)
  have key : ∀ g ∈ Submodule.span R' S, g ∈ R' ∧ η.v g ≤ t := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      refine ⟨hSR' hy, ?_⟩
      rw [hv y (hA'R (hSA hy))]
      exact hst y hy
    | zero => exact ⟨R'.zero_mem, by rw [toFun_zero]; exact ht⟩
    | add a b _ _ ha hb =>
      exact ⟨R'.add_mem ha.1 hb.1, (η.add a (hc'.1 ha.1) b (hc'.1 hb.1)).trans (max_le ha.2 hb.2)⟩
    | smul r a _ ha =>
      simp only [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨R'.mul_mem r.2 ha.1, ?_⟩
      rw [η.mul _ (hc'.1 r.2) a (hc'.1 ha.1)]
      calc η.v r * η.v a ≤ 1 * t := mul_le_mul (hc'.2 _ r.2).1 ha.2 (η.nonneg a) zero_le_one
        _ = t := one_mul t
  exact (key g hg).2

end TorusGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

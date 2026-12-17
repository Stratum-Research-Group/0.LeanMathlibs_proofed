import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryNormalizedBlowup
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.TrivialGradingFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.ToricResolution
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

namespace PowerInequalities
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pow_add_le_pow_of_le_one {R : Subalgebra k K} (I : Submodule R K) (hI : I ≤ 1) (n : ℕ) :
    ∀ m, I ^ (n + m) ≤ I ^ n
  | 0 => le_rfl
  | m + 1 => by
    rw [← add_assoc, pow_succ]
    calc I ^ (n + m) * I ≤ I ^ (n + m) * 1 := mul_le_mul_right hI _
      _ = I ^ (n + m) := mul_one _
      _ ≤ I ^ n := pow_add_le_pow_of_le_one I hI n m

end PowerInequalities

open Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.UnitIdealDescent Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.PowerInequalities in
theorem levelBlowupProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (p : ℕ) [Fact p.Prime] [CharP k p] : LevelBlowupProperties k := by
  intro K _ _ X π σ G N hS hσ hσpr hoffσ hgoodσ hN0 hGX hGle l
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hI := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k
  have hNb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k
  have hBlowupPreservesBoundary := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.normalizedBlowupPreservesPrincipalBoundary k
  have hMonomialIdeal := (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.monomialIdealProperties k)
  have hX := hS.var
  have hπ := hS.idl
  have hpow : ∀ m, IsCoherentIdeal X (powIdeal σ m) := (hI.ops hσ hσ).2.2.1
  have hl : IsCoherentIdeal X l := (hI.ops (hpow (2 * N)) hπ).2.1
  have hoffl : IsUnitOffBoundary X π l := by
    intro R _ h1
    exact Submodule.subset_span (Set.mem_union_right _ h1)
  obtain ⟨hNX, hMod, hlpr, -⟩ := hNb.var hX hl
  have hOver : LiesOver (normalizedBlowup X l) X := hMod.1
  obtain ⟨hSU1, hSU2, hSU3, hSU4, -⟩ := hBlowupPreservesBoundary K X π l hX hπ hS.good hl hoffl
  have hpr' := hSU2 hS.pr
  have hσpr' : ∀ R' ∈ normalizedBlowup X l, IsPrincipalAt (pullback X σ) R' := by
    intro R' hR'
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    obtain ⟨g, hg⟩ := hσpr R hR
    refine ⟨g, ?_⟩
    rw [hI.pull_at hX hR (isLocalSubalgebra_of_mem hB hV hNX hR') hd, hg, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hd.1]
  let F : TorusVarietyWithBoundary k K 0 := TorusVarietyWithBoundary.mk X FunctionFieldModels.trivialGrading π hX (TrivialGrading.isCoveredByGradedCharts_trivialGrading hX) hπ (TrivialGrading.isHomogeneousIdeal_trivialGrading hπ) hS.good
  let A : LocalizedFrame k := ⟨K, 0, F, FunctionFieldModels.trivialChain F, hS.pr⟩
  have hMonomialIdealA := hMonomialIdeal A
  have hQ : ∀ J, IsCoherentIdeal X J → IsUnitOffBoundary X π J → F.IsAdmissibleIdeal X J := by
    intro J hJ hOffJ
    refine ⟨hJ, TrivialGrading.isHomogeneousIdeal_trivialGrading hJ, ?_⟩
    intro R hR
    rw [hI.pull_self hX hπ hR]
    exact MinorsIdealIsStable.isCosupportedIn_of_one_mem hB hV hX hJ hπ hOffJ R hR
  have hoffpow : ∀ m, IsUnitOffBoundary X π (powIdeal σ m) := by
    intro m R hR h1
    have h1σ := hoffσ R hR h1
    have : (1 : K) ^ m ∈ ((Submodule.span R (σ R)) ^ m : Submodule R K) :=
      Submodule.pow_mem_pow _ (Submodule.subset_span h1σ) m
    rw [one_pow] at this
    exact this
  refine ⟨hl, hoffl, hSU1 hpr', (hI.pull_idl hX (isOpenIn_self hV hNX) hOver hσ).1, hσpr', ?_, ?_, ?_, ?_, ?_⟩
  · intro R' hR' h1
    obtain ⟨hR'X, h1R⟩ := hSU4 R' hR' h1
    rw [hI.pull_self hX hσ hR'X]
    exact hoffσ R' hR'X h1R
  · intro R' hR' h1
    obtain ⟨R, hR, hd⟩ := hOver R' hR'
    have h1R : (1 : K) ∉ σ R := by
      intro h
      apply h1
      rw [hI.pull_at hX hR (isLocalSubalgebra_of_mem hB hV hNX hR') hd]
      exact Submodule.subset_span h
    have hgR : IsLogRegular π R := hgoodσ R hR h1R
    have hmσ : IsMonomialIdeal π σ R := hMonomialIdealA.2.2.2.2.1 σ (hQ σ hσ hoffσ) R hR (hσpr R hR)
    have hmπ : IsMonomialIdeal π π R :=
      hMonomialIdealA.2.2.2.2.1 π (hQ π hπ (fun _ _ h => h)) R hR (hS.pr R hR)
    have hmp : IsMonomialIdeal π (powIdeal σ (2 * N)) R := (hMonomialIdealA.2.2.2.1 R hR σ σ hmσ hmσ).2.2 (2 * N)
    have hml : IsMonomialIdeal π l R := (hMonomialIdealA.2.2.2.1 R hR _ _ hmp hmπ).2.1
    exact (hMonomialIdealA.2.2.1 l (hQ l hl hoffl) R hR hgR hml).2 R' hR' hd
  · intro R hRG
    have hR := hGX hRG
    rw [hNb.of_princ hX hl hR]
    obtain ⟨g, hg⟩ := hS.pr R hR
    refine ⟨g, ?_⟩
    have hsub : σ R ⊆ R := (hI.at_pt (isOpenIn_self hV hX) hσ hR).1
    have hle1 : Submodule.span R (σ R) ≤ 1 := by
      rw [Submodule.span_le]
      intro x hx
      exact Submodule.mem_one.2 ⟨⟨x, hsub hx⟩, rfl⟩
    have h2 : powIdeal σ (2 * N) R ⊆ π R := by
      intro x hx
      apply hGle R hRG
      have := pow_add_le_pow_of_le_one (Submodule.span R (σ R)) hle1 N N
      rw [show N + N = 2 * N by ring] at this
      exact this hx
    show spanIn R (powIdeal σ (2 * N) R ∪ π R) = _
    rw [Set.union_eq_self_of_subset_left h2, ← hg]
    have := (hI.at_pt (isOpenIn_self hV hX) hπ hR).2.1
    rw [hg] at this ⊢
    exact this
  · intro R hRG
    have hR := hGX hRG
    have hdom : Dominates R R := ⟨le_rfl, subset_rfl⟩
    rw [← (hI.pull_ops (I := σ) (J := σ) hX (isLocalSubalgebra_of_mem hB hV hX hR) ⟨R, hR, hdom⟩).2.2 N,
      hI.pull_self hX (hpow N) hR, hI.pull_self hX hπ hR]
    exact hGle R hRG
  · intro R' hR'
    have hex : ∃ R ∈ X, Dominates R' R := hOver R' hR'
    have hl' := isLocalSubalgebra_of_mem hB hV hNX hR'
    have e1 := (hI.pull_ops (I := σ) (J := σ) hX hl' hex).2.2 (2 * N)
    have e2 := (hI.pull_ops (I := powIdeal σ (2 * N)) (J := π) hX hl' hex).2.1
    obtain ⟨g, hg⟩ := hlpr R' hR'
    refine ⟨g, ?_⟩
    show spanIn R' (powIdeal (pullback X σ) (2 * N) R' ∪ pullback X π R') = _
    rw [← e1]
    exact e2.symm.trans hg

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

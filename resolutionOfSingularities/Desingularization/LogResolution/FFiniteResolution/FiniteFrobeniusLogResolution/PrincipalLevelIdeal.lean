import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelProperties
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.MonomialIdealArithmetic
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculusOfCubes
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.ToricResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ToricPrincipalization
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.TrivialGradingFrame
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryNormalizedBlowup
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.TransverseClosures
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

open Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.IdealOperations in
theorem logRegularModelOfPrincipalLevelIdeal_of_relRes (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
    (hER : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) : LogRegularModelOfPrincipalLevelIdeal k n := by
  intro K _ _ X π σ G N htr hS hσ hσpr hσOff hσgood hN0 hGX hG hlev
  have hCalc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.OrderCalculus k := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.orderCalculus_of_cubeProperties (generalProperties k) (familyHypotheses k)
    (cubeProperties k) (cubePreservesLogRegular k) (cubePullbackIdeals k)
  have hES : Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable k := sncModelOfResolvable k
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hI := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k
  have hN := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k
  have hM := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.modelProperties k
  have hIc := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.integralClosureProperties k
  have hPt := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.valuativePointProperties k
  obtain ⟨F, pp, hFX, hFπ, hn, hst, hst', -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution.principalBoundaryVarietyIsFrame k K X π n hS htr
  subst hFX hFπ
  have hX := hS.var
  have hπ := hS.idl
  have hXo : IsOpenIn F.X F.X := UnitIdealDescent.isOpenIn_self hV hX
  have hERu := hER ⟨K, 0, F, FunctionFieldModels.trivialChain F, pp⟩ hn
  have hs2I : IsCoherentIdeal F.X (powIdeal σ (2 * N)) := (hI.ops hσ hσ).2.2.1 (2 * N)
  have hs2Off : IsUnitOffBoundary F.X F.π (powIdeal σ (2 * N)) := fun R hR h1 => one_mem_powIdeal (hσOff R hR h1) _
  have hπOff : IsUnitOffBoundary F.X F.π F.π := fun _ _ h => h
  obtain ⟨a, haSt, hasnc, hamono⟩ := hES ⟨K, 0, F, FunctionFieldModels.trivialChain F, pp⟩ F.π (powIdeal σ (2 * N)) hERu
    (hst F.π hπ hπOff) ⟨hst _ hs2I hs2Off, fun R hR => isPrincipalAt_powIdeal (hσpr R hR) _⟩
    (fun R hR h1 => ⟨hσgood R hR (fun h => h1 (one_mem_powIdeal h _)), hS.pr R hR⟩)
  obtain ⟨haI, -⟩ := hst' a haSt
  have haQ : F.IsAdmissibleIdeal F.X a := haSt.1
  obtain ⟨M₀, hM₀⟩ := hM.piPow K 0 F a haQ
  set c : ℕ := 2 * M₀ + 1 with hc
  have hPcI : IsCoherentIdeal F.X (powIdeal F.π c) := (hI.ops hπ hπ).2.2.1 c
  have hScI : IsCoherentIdeal F.X (powIdeal σ (c * N)) := (hI.ops hσ hσ).2.2.1 (c * N)
  have hMulI : IsCoherentIdeal F.X (mulIdeal a (powIdeal σ (c * N))) := (hI.ops haI hScI).1
  set I' : IdealSheaf k K := addIdeal (powIdeal F.π c) (mulIdeal a (powIdeal σ (c * N))) with hI'
  have hI'I : IsCoherentIdeal F.X I' := (hI.ops hPcI hMulI).2.1
  have hI'Off : IsUnitOffBoundary F.X F.π I' := fun R _ h1 => Submodule.subset_span (Or.inl (one_mem_powIdeal h1 c))
  have hQI' : F.IsAdmissibleIdeal F.X I' := (hst I' hI'I hI'Off).1
  have hScOff : IsUnitOffBoundary F.X F.π (powIdeal σ (c * N)) := fun R hR h1 => one_mem_powIdeal (hσOff R hR h1) _
  have hQSc : F.IsAdmissibleIdeal F.X (powIdeal σ (c * N)) := (hst _ hScI hScOff).1
  have hQπ : F.IsAdmissibleIdeal F.X F.π := (hM.self F).2
  have hkeep : G ⊆ normalizedBlowup F.X I' := by
    intro R hR
    have hRX := hGX hR
    refine (hN.of_princ hX hI'I hRX).2 ?_
    have e : I' R = powIdeal F.π c R :=
      addIdeal_eq_powIdeal_of_powIdeal_le (hI.at_pt hXo haI hRX).1 (by
        have h := hG R hR
        show ((Submodule.span R (σ R) ^ N : Submodule R K) : Set K) ⊆ F.π R
        exact h)
    obtain ⟨g, hg⟩ := isPrincipalAt_powIdeal (hS.pr R hRX) c
    exact ⟨g, e.trans hg⟩
  have hgood : ∀ T ∈ normalizedBlowup F.X I', IsLogRegular (pullback F.X F.π) T := by
    intro T hT
    obtain ⟨R₀, hR₀, hd₀⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.exists_dominates_of_mem_normalizedBlowup hT
    obtain ⟨⟨w, hw, -, hwT⟩, -⟩ := hM.surj (F := F) (W := normalizedBlowup F.X I') ⟨I', hQI', rfl⟩ hT
    have hwR₀ : w.HasCenterOn R₀ := ListProductIdeals.hasCenter_of_dominates hwT hd₀
    have hR₀π : R₀ ∈ normalizedBlowup F.X F.π := (hN.of_princ hX hπ hR₀).2 (hS.pr R₀ hR₀)
    have hCnR₀ : IsCenterOnBlowup F F.π w R₀ := ⟨hR₀π, hwR₀⟩
    have hCnT : IsCenterOnBlowup F I' w T := ⟨hT, hwT⟩
    have hloc : IsLocalSubalgebra R₀ := UnitIdealDescent.isLocalSubalgebra_of_mem hB hV hX hR₀
    have hTloc : IsLocalSubalgebra T := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.isLocalSubalgebra_of_mem_normalizedBlowup hB hT
    have hpR₀ : pullback F.X F.π R₀ = F.π R₀ := hI.pull_self hX hπ hR₀
    obtain ⟨g, hg⟩ := hlev R₀ hR₀
    have hπsp : spanIn R₀ (F.π R₀) = F.π R₀ := (hI.at_pt hXo hπ hR₀).2.1
    rcases subset_or_subset_of_span_union_eq_span_singleton hloc (spanIn_powIdeal (2 * N)) hπsp hg with hA | hB'
    · have hgood₀ : IsLogRegular F.π R₀ := by
        by_cases h1 : (1 : K) ∈ F.π R₀
        · exact hS.good R₀ hR₀ h1
        · exact hσgood R₀ hR₀ (fun h => h1 (hA (one_mem_powIdeal h _)))
      have hmono := hamono R₀ hR₀ hA
      have hprP : IsPrincipalAt (pullback F.X (powIdeal F.π c)) R₀ := by
        rw [isPrincipalAt_congr (hI.pull_self hX hPcI hR₀)]; exact isPrincipalAt_powIdeal (hS.pr R₀ hR₀) c
      have hprS : IsPrincipalAt (pullback F.X (powIdeal σ (c * N))) R₀ := by
        rw [isPrincipalAt_congr (hI.pull_self hX hScI hR₀)]; exact isPrincipalAt_powIdeal (hσpr R₀ hR₀) _
      obtain ⟨m₁, hm₁, hm₁e, -⟩ := hCalc.cn.pr_mono (F := F) hQπ ((hM.qops (hM.self F).1 hXo hQπ hQπ).2.2.1 c) hR₀π hprP
      obtain ⟨m₂, hm₂, hm₂e, -⟩ := hCalc.cn.pr_mono (F := F) hQπ hQSc hR₀π hprS
      rw [hI.pull_self hX hPcI hR₀] at hm₁e
      rw [hI.pull_self hX hScI hR₀] at hm₂e
      have hMo := monomials_congr (R := R₀) hpR₀
      rw [hMo] at hm₁ hm₂
      have hicl := integralClosureIdeal_span_union_mul_eq_of_monomial hIc (π := F.π) (a := a R₀) hm₁e hm₂e hmono
      have hLogBlowupPoint := hCalc.lb.mono (F := F) (T := {m₁} ∪ (fun t => m₂ * t) '' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R₀ (a R₀) ∩ monomials F.π R₀)) hQπ hQI' hw hCnR₀ hCnT hd₀
        (by rw [hMo]; exact insert_image_mul_subset_monomials hm₁ hm₂) (by rw [hI.pull_self hX hI'I hR₀]; exact hicl)
      exact (hCalc.lb.good pp hQπ hQI' hw hCnR₀ hCnT ((isLogRegular_congr hpR₀).2 hgood₀) hLogBlowupPoint).1
    · have hσR : σ R₀ ⊆ R₀ := (hI.at_pt hXo hσ hR₀).1
      have hI'eq : I' R₀ = mulIdeal a (powIdeal σ (c * N)) R₀ :=
        addIdeal_eq_mulIdeal_of_le_powIdeal hσR hB' (hM₀ M₀ le_rfl R₀ hR₀)
      have hprT : IsPrincipalAt (pullback F.X (mulIdeal a (powIdeal σ (c * N)))) T := by
        obtain ⟨g', hg'⟩ := (hN.var hX hI'I).2.2.1 T hT
        refine ⟨g', ?_⟩
        rw [hI.pull_at hX hR₀ hTloc hd₀, ← hI'eq, ← hI.pull_at hX hR₀ hTloc hd₀]; exact hg'
      have hpraT : IsPrincipalAt (pullback F.X a) T := ((hCalc.cn.pr_mul hQI' haQ hQSc hT).1 hprT).1
      obtain ⟨S, hCnS, -⟩ := hCalc.cn.ex haQ hw
      have hdTS : Dominates T S := (hCalc.cn.dom haQ hQI' hw hCnS hCnT).2 hpraT
      have hSa : S ∈ normalizedBlowup F.X a := hCnS.1
      have hSloc : IsLocalSubalgebra S := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.isLocalSubalgebra_of_mem_normalizedBlowup hB hSa
      obtain ⟨R₁, hR₁, hd₁⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.exists_dominates_of_mem_normalizedBlowup hSa
      have hR₁e : R₁ = R₀ := hPt.cen_uniq hX hR₁ hR₀ (ListProductIdeals.hasCenter_of_dominates hCnS.2 hd₁) hwR₀
      subst hR₁e
      obtain ⟨C, -⟩ := (hasnc S hSa).1
      have hgoodS : IsLogRegular (pullback F.X F.π) S := ⟨C⟩
      have hprS : IsPrincipalAt (pullback F.X I') S := by
        have e : pullback F.X I' S = pullback F.X (mulIdeal a (powIdeal σ (c * N))) S := by
          rw [hI.pull_at hX hR₁ hSloc hd₁, hI'eq, ← hI.pull_at hX hR₁ hSloc hd₁]
        rw [isPrincipalAt_congr e]
        refine (hCalc.cn.pr_mul haQ haQ hQSc hSa).2 ⟨(hN.var hX haI).2.2.1 S hSa, ?_⟩
        show ∃ g, pullback F.X (powIdeal σ (c * N)) S = spanIn S {g}
        rw [hI.pull_at hX hR₁ hSloc hd₁]
        obtain ⟨g', hg'⟩ := isPrincipalAt_powIdeal (hσpr R₁ hR₁) (c * N)
        exact ⟨g', by rw [hg', Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.SimplicialLogBlowups.spanIn_spanIn_of_le hd₁.1]⟩
      obtain ⟨m, hm, hmS, -⟩ := hCalc.cn.pr_mono haQ hQI' hSa hprS
      have hLogBlowupPoint := hCalc.lb.mono haQ hQI' hw hCnS hCnT hdTS (Set.singleton_subset_iff.2 hm)
        (by rw [hmS]; exact hIc.span.2.1)
      exact (hCalc.lb.good pp haQ hQI' hw hCnS hCnT hgoodS hLogBlowupPoint).1
  exact ⟨I', hI'I, hI'Off, hgood, hkeep⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

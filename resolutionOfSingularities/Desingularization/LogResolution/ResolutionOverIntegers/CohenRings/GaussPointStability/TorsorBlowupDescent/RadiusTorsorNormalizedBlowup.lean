import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.NumeratorDenominatorPowers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
namespace RadiusTorsorOfBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}
variable [FaithfulSMul Λ K]

theorem radiusTorsorHypotheses_normalizedBlowup_of_isRegularInvariantOpen {mt : ℕ} {t : Fin mt → Λ} (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ)
    (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup Λ t) {F : EquivariantBoundaryVariety Λ K j} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) {I : IdealSheaf Λ K} {U : PointSpace Λ K}
    {m : RationalPowerRatio F} (hleaf : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F I U) (hgen : HasMonomialGeneratorsNumDen F U m) :
    InvariantMonomialIdeal.IsInvariantMonomialIdeal F U (numPowAddDenPowIdeal F m) ∧ IsNormalVariety U ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X ∧ IsNormalVariety (normalizedBlowup U (numPowAddDenPowIdeal F m)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup U (numPowAddDenPowIdeal F m)) U ∧ (normalizedBlowup U (numPowAddDenPowIdeal F m)).Nonempty ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup U (numPowAddDenPowIdeal F m)) ∧
    (∀ R ∈ normalizedBlowup U (numPowAddDenPowIdeal F m), IsLogRegularPrincipal (pullback F.X F.π) R) ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F (normalizedBlowup U (numPowAddDenPowIdeal F m)) (pullback U (numPowIdeal F m)) (pullback U (numPowAddDenPowIdeal F m)) := by
  obtain ⟨hIq, hUo, hUne, hUinv, hUsnc⟩ := hleaf
  obtain ⟨hW0var, hW0mod, -, -⟩ := hN.var F.var hIq.1
  have hUvar : IsNormalVariety U := hv.openVar _ _ _ hW0var hUo hUne
  have hUover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X := fun R hR => hW0mod.1 R (hUo.1 hR)
  have hpn := (hI.ops m.num.q.1 m.num.q.1).2.2.1 m.den.D
  have hpd := (hI.ops m.den.q.1 m.den.q.1).2.2.1 m.num.D
  have hpni := (hI.ops_inv m.num.q.1 m.num.q.2.1 m.num.q.2.1).2.2.1 m.den.D
  have hpdi := (hI.ops_inv m.den.q.1 m.den.q.2.1 m.den.q.2.1).2.2.1 m.num.D
  have hNpP := hI.pull_idl F.var (isOpenSubspace_self hv hUvar) hUover hpn
  have hDpP := hI.pull_idl F.var (isOpenSubspace_self hv hUvar) hUover hpd
  have hNpI : IsCoherentIdeal U (numPowIdeal F m) := hNpP.1
  have hDpI : IsCoherentIdeal U (denPowIdeal F m) := hDpP.1
  have hNpinv : F.G.IsHomogeneousIdeal U (numPowIdeal F m) := hNpP.2.2 F.G F.inv hUinv hpni
  have hDpinv : F.G.IsHomogeneousIdeal U (denPowIdeal F m) := hDpP.2.2 F.G F.inv hUinv hpdi
  have hm0I : IsCoherentIdeal U (numPowAddDenPowIdeal F m) := (hI.ops hNpI hDpI).2.1
  have hm0inv : F.G.IsHomogeneousIdeal U (numPowAddDenPowIdeal F m) := (hI.ops_inv hNpI hNpinv hDpinv).2.1
  have hm0mono : ∀ R ∈ U, IsMonomialIdealAt (pullback F.X F.π) (numPowAddDenPowIdeal F m) R := by
    intro R hR
    obtain ⟨⟨m₁, h₁, e₁⟩, m₂, h₂, e₂⟩ := hgen R hR
    exact isMonomialIdealAt_idealAdd e₁ e₂ h₁ h₂
  obtain ⟨hU0var, hU0mod, hU0pr, hU0inv⟩ := hN.var hUvar hm0I
  have hU0inv' := hU0inv F.G hUinv hm0inv
  have hU0over : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup U (numPowAddDenPowIdeal F m)) U := hU0mod.1
  have hW0 : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hIq, rfl⟩
  refine ⟨⟨hm0I, hm0inv, hm0mono⟩, hUvar, hUover, hU0var, hU0over, ?_, hU0inv', ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hUne
    obtain ⟨R', hR', -⟩ := hN2.surj hUvar hU0mod (fun R' hR' => isLocalSubalgebra_of_mem hb hv hU0var hR') hR
    exact ⟨R', hR'⟩
  · exact hLG K j F hsc (normalizedBlowup F.X I) U (numPowAddDenPowIdeal F m) hW0 hUo (fun R hR => isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal (hUsnc R hR)) hm0I hm0mono
  have hNnP := hI.pull_idl hUvar (isOpenSubspace_self hv hU0var) hU0over hNpI
  have hDdP := hI.pull_idl hUvar (isOpenSubspace_self hv hU0var) hU0over hm0I
  refine ⟨hNnP.1, hDdP.1, hNnP.2.2 F.G hUinv hU0inv' hNpinv, hDdP.2.2 F.G hUinv hU0inv' hm0inv,
    fun S _ => pullback_mono (fun R _ => numPowIdeal_subset_numPowAddDenPowIdeal F m R) S, fun S hS => ?_⟩
  obtain ⟨R, hR, hd⟩ := hU0over S hS
  have hloc : IsLocalSubalgebra S := isLocalSubalgebra_of_mem hb hv hU0var hS
  obtain ⟨⟨m₁, h₁, e₁⟩, m₂, h₂, e₂⟩ := hgen R hR
  have hπS : pullback F.X F.π S = spanIn S (pullback F.X F.π R) := by
    rw [← hI.pull_pull F.var hUvar hUover hloc ⟨R, hR, hd⟩, hI.pull_at hUvar hR hloc hd]
  have monoS : ∀ {g : K}, g ∈ boundaryMonoid (pullback F.X F.π) R → g ∈ boundaryMonoid (pullback F.X F.π) S := by
    intro g ⟨hgR, hg0, hgr⟩
    refine ⟨hd.1 hgR, hg0, ?_⟩
    rw [hπS]
    exact spanIn_subset_radicalIn (hd.1 hgR) (fun x hx => radicalIn_mono hd.1 (hgr hx))
  have eN : pullback U (numPowIdeal F m) S = spanIn S {m₁} := by
    rw [hI.pull_at hUvar hR hloc hd]
    show spanIn S (pullback F.X (idealPow m.num.J m.den.D) R) = _
    rw [e₁, spanIn_spanIn_of_le hd.1]
  have eD : pullback U (numPowAddDenPowIdeal F m) S = spanIn S {m₁, m₂} := by
    rw [hI.pull_at hUvar hR hloc hd]
    show spanIn S (spanIn R (pullback F.X (idealPow m.num.J m.den.D) R ∪ pullback F.X (idealPow m.den.J m.num.D) R)) = _
    rw [e₁, e₂, spanIn_spanIn_of_le hd.1, spanIn_union_spanIn_of_le hd.1]; rfl
  refine ⟨⟨m₁, monoS h₁, eN⟩, ?_⟩
  obtain ⟨g, hg⟩ := hU0pr S hS
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hm : m₁ ∈ pullback U (numPowAddDenPowIdeal F m) S := by rw [eD]; exact subset_spanIn (by simp)
    rw [hg] at hm
    have : m₁ ∈ Submodule.span S ({0} : Set K) := hm
    rw [Submodule.span_singleton_eq_bot.2 rfl] at this
    exact h₁.2.1 ((Submodule.mem_bot _).1 this)
  rw [eD] at hg
  obtain ⟨t, ht, -, htg⟩ := hb.gen_of_princ hloc hg0 hg
  rcases ht with rfl | ht
  · exact ⟨t, monoS h₁, eD.trans htg⟩
  · rw [Set.mem_singleton_iff] at ht; subst ht
    exact ⟨t, monoS h₂, eD.trans htg⟩

end
end RadiusTorsorOfBlowup
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice

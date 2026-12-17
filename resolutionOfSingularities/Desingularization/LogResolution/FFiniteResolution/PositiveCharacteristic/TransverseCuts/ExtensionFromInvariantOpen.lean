import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DominationOfLocalSubalgebras
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
universe u

namespace LocalizationPreservesProperties
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt (unitIdeal : IdealSheaf k K) R := by
  refine ⟨1, Set.ext fun x => ?_⟩
  show x ∈ R ↔ x ∈ Submodule.span R {(1 : K)}
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, by show x * 1 = x; exact mul_one x⟩
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ R
    rw [mul_one]
    exact a.2

theorem normalizedBlowup_unitIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π) : normalizedBlowup X unitIdeal = X := by
  have h1 : IsCoherentIdeal X unitIdeal := (hI.ops hπ hπ).2.2.2.2
  have hin : ∀ R ∈ X, R ∈ normalizedBlowup X unitIdeal := fun R hR => (hN.of_princ hX h1 hR).2 (isPrincipalAt_unitIdeal R)
  refine Set.ext fun R => ⟨fun hR => ?_, hin R⟩
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
  have heq : R = R₁ := hV.dom_eq (hN.var hX h1).1 hR (hin R₁ hR₁) hRl (dominates_refl R) hd
  exact heq ▸ hR₁

theorem mem_integralClosureIdeal_of_mem (hIc : IntegralClosureProperties k) {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ∈ I) : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I :=
  (hIc.span).2.2.1 (Submodule.subset_span hf)

end LocalizationPreservesProperties

theorem extendFromInvariantOpenIsStable_of_stableIdealClosure {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hM : ModelProperties k) (hStableIdealClosureProperties : GlobalPresentations.StableIdealClosureProperties k)
    (hLF : BallAppending.LocalizationProperties k) : ExtendFromInvariantOpenIsStable k := by
  intro A F' c' hL I' hI'
  obtain ⟨-, -, -, hpull, -, -, -⟩ := hLF A unitIdeal F' c' hL
  have hop : IsOpenIn F'.X A.space := by
    have h0 := hL.op
    rwa [normalizedBlowup_unitIdeal hB hV hI hN A.F.var A.F.idl] at h0
  have hne : F'.X.Nonempty := ⟨⊤, hV.top F'.var⟩
  have hinv : A.F.G.IsCoveredByGradedCharts F'.X := hL.G_eq ▸ F'.inv
  have hqI : A.F.IsAdmissibleIdeal F'.X I' := by
    refine ⟨hI'.1.1, hL.G_eq ▸ hI'.1.2.1, fun R hR => ?_⟩
    have h := hI'.1.2.2 R hR
    rwa [(hpull R (isLocalSubalgebra_of_mem hB hV F'.var hR) ⟨R, hR, dominates_refl R⟩).1] at h
  have hmX : A.F.IsNormalizedBlowup A.space := (hM.self A.F).1
  have hq : A.F.IsAdmissibleIdeal F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I') := (hM.qops hmX hop hqI hqI).2.2.2.1
  obtain ⟨hqc, hceq⟩ := hM.closeUp A.K A.j A.F A.space F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I') hmX hop hne hinv hq
  have hSS' : ∀ m' ∈ c'.M, m'.StrictlyStabilizesIdeal F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I') :=
    ((hStableIdealClosureProperties A.K A.j F' F'.X F'.X c' (hM.self F').1 (isOpenIn_self hV F'.var) F'.inv).1 I' hI').2
  have hSS : ∀ m ∈ A.c.M, m.StrictlyStabilizesIdeal F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I') := by
    intro m hm R hR p hp
    obtain ⟨m', hm', hmm⟩ := exists_of_forall₂_of_mem_left hL.lifts m hm
    exact hSS' m' hm' R hR p (hmm R hR ▸ hp)
  have hSSX := (hStableIdealClosureProperties A.K A.j A.F A.space A.space A.c hmX (isOpenIn_self hV A.F.var) A.F.inv).2.1 F'.X (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I')
    hop hne hinv hq hSS
  refine ⟨⟨hqc, fun m hm R hR p hp f hf => fun d => mem_integralClosureIdeal_of_mem hIc (hSSX m hm R hR p hp f hf d)⟩,
    fun R hR => hceq R hR, ?_⟩
  rw [← (hN.res A.F.var hqc.1 hop).1, hN.congr hceq]
  refine hN2.icl F'.var hI'.1.1 (hIc.idl hI'.1.1) fun R _ => ?_
  exact ((hIc.span).2.2.2).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

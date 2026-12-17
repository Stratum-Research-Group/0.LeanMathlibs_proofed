import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.DominationOfNormalizedBlowup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
universe u

namespace LocalizationPreserves
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPrincipalAt_oneIdeal (R : Subalgebra k K) : IsPrincipalAt (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) R := by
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

theorem normalizedBlowup_oneIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {π : Desingularization.LogRegularModels.IdealSheaf k K} (hπ : Desingularization.LogRegularModels.IsCoherentIdeal X π) : Desingularization.LogRegularModels.normalizedBlowup X oneIdeal = X := by
  have h1 : Desingularization.LogRegularModels.IsCoherentIdeal X oneIdeal := (hI.ops hπ hπ).2.2.2.2
  have hin : ∀ R ∈ X, R ∈ Desingularization.LogRegularModels.normalizedBlowup X oneIdeal := fun R hR => (hN.of_princ hX h1 hR).2 (isPrincipalAt_oneIdeal R)
  refine Set.ext fun R => ⟨fun hR => ?_, hin R⟩
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
  have : R = R₁ := hV.dom_eq (hN.var hX h1).1 hR (hin R₁ hR₁) hRl (dominates_refl R) hd
  exact this ▸ hR₁

theorem mem_integralClosureIdeal_of_mem (hIc : IntegralClosureProperties k) {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ∈ I) : f ∈ Desingularization.LogRegularModels.integralClosureIdeal R I :=
  (hIc.span).2.2.1 (Submodule.subset_span hf)

end LocalizationPreserves

theorem invariantOpenClosureStable_of_localizationProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hM : NormalizedBlowupModelProperties k) (hStableIdealClosure : BallPresentations.StableIdealClosureProperties k)
    (hLF : Cubes.LocalizationProperties k) : InvariantOpenClosureStable k := by
  intro A F' c' hL I' hI'
  obtain ⟨-, -, -, hpull, -, -, -⟩ := hLF A oneIdeal F' c' hL
  have hop : Desingularization.LogRegularModels.IsOpenSubspace F'.X A.space := by
    have := hL.op
    rwa [normalizedBlowup_oneIdeal hB hV hI hN A.F.var A.F.idl] at this
  have hne : F'.X.Nonempty := ⟨⊤, hV.top F'.var⟩
  have hinv : A.F.G.IsCoveredByInvariantCharts F'.X := hL.G_eq ▸ F'.inv
  have hqI : A.F.IsAdmissibleIdeal F'.X I' := by
    refine ⟨hI'.1.1, hL.G_eq ▸ hI'.1.2.1, fun R hR => ?_⟩
    have h := hI'.1.2.2 R hR
    rwa [(hpull R (isLocalSubalgebra_of_mem_of_isNormalVariety hB hV F'.var hR) ⟨R, hR, dominates_refl R⟩).1] at h
  have hmX : A.F.IsNormalizedBlowupModel A.space := (hM.self A.F).1
  have hq : A.F.IsAdmissibleIdeal F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') := (hM.qops hmX hop hqI hqI).2.2.2.1
  obtain ⟨hqc, hceq⟩ := hM.closeUp A.K A.j A.F A.space F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') hmX hop hne hinv hq
  have hSS' : ∀ m' ∈ c'.M, m'.IsStrictlyStable F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') :=
    ((hStableIdealClosure A.K A.j F' F'.X F'.X c' (hM.self F').1 (isOpenSubspace_self hV F'.var) F'.inv).1 I' hI').2
  have hSS : ∀ m ∈ A.c.M, m.IsStrictlyStable F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I') := by
    intro m hm R hR p hp
    obtain ⟨m', hm', hmm⟩ := exists_mem_of_forall₂_of_mem_left hL.lifts m hm
    exact hSS' m' hm' R hR p (hmm R hR ▸ hp)
  have hSSX := (hStableIdealClosure A.K A.j A.F A.space A.space A.c hmX (isOpenSubspace_self hV A.F.var) A.F.inv).2.1 F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I')
    hop hne hinv hq hSS
  refine ⟨⟨hqc, fun m hm R hR p hp f hf => fun d => mem_integralClosureIdeal_of_mem hIc (hSSX m hm R hR p hp f hf d)⟩,
    fun R hR => hceq R hR, ?_⟩
  rw [← (hN.res A.F.var hqc.1 hop).1, hN.congr hceq]
  refine hN2.icl F'.var hI'.1.1 (hIc.idl hI'.1.1) fun R _ => ?_
  exact ((hIc.span).2.2.2).symm

end Desingularization.SemistableReduction.SingularLocusIdeals

import Mathlib
import Foliation.AllRanks.Global.Assembly.TopLevelSetting
import Foliation.Curves.GlobalStep.ModelComparisonConclusion

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Foliation.Compat.Algebra Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

def UnitLocusIsAdapted : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K), LocalGoodness.FoliationSetting K F X π →
    ∀ W : Model k K, IsNormalizedBlowupModel X π W → IsNormalVariety W →
      LocalGoodness.IsAdaptedToKummerRoots K F X π {R | R ∈ W ∧ (1 : K) ∈ pullback X π R} (Fin.elim0 : Fin 0 → E) 1

def GenericPointIsStronglyVeryGood : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K), LocalGoodness.FoliationSetting K F X π →
    IsStronglyVeryGood K F (Statement.mapToExtension K (⊤ : Subalgebra k K)) (LocalGoodness.toEFamily (Fin.elim0 : Fin 0 → K))
      (Fin.elim0 : Fin 0 → E) 1 (((1 : K) : K) : E)

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_top_eq_univ {S : Set K} {f : K} (hf : f ∈ S) (hf0 : f ≠ 0) :
    spanIn (⊤ : Subalgebra k K) S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hfsp : f ∈ spanIn (⊤ : Subalgebra k K) S := Submodule.subset_span hf
  have : x = (⟨x * f⁻¹, trivial⟩ : (⊤ : Subalgebra k K)) • f := by
    rw [Subalgebra.smul_def]; simp [hf0]
  rw [this]
  exact Submodule.smul_mem _ _ hfsp

end

theorem existsNormalizedBlowupFrame_of_unitLocusIsAdapted_genericPointIsStronglyVeryGood (hAd : UnitLocusIsAdapted.{u}) (hVG : GenericPointIsStronglyVeryGood.{u}) : ExistsNormalizedBlowupFrame.{u} := by
  intro k E _ _ _ K F X π hS
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero' k
  have hXv : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hrad : ∀ R ∈ X, radical R (π R) = π R := hS.2.2.2.2.2.2.2.1
  obtain ⟨sX, AX, hXeq, hXc, -⟩ := hS.2.2.2.2.2.2.2.2.2.2.1

  have htopX : (⊤ : Subalgebra k K) ∈ X := by
    have hpos : 0 < sX := hXc.1.1
    rw [hXeq]
    exact (mem_spaceOfAffineCharts_iff AX ⊤).2 ⟨⟨0, hpos⟩, ⊥, Ideal.isPrime_bot,
      (localizationAt_bot_eq_top (AX ⟨0, hpos⟩) (hXc.1.2 _).2).symm⟩
  have hopenX : IsOpenSubspace X X := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hTeq⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopenX hπ htopX
  have hπtop : π ⊤ = spanIn (⊤ : Subalgebra k K) {1} := by
    rw [hTeq, spanIn_top_eq_univ hfT hf0, spanIn_top_eq_univ (Set.mem_singleton 1) one_ne_zero]
  have hvar := (ChartProperties.normalizedBlowupChartDescription k).var hXv hπ
  have hWv : IsNormalVariety (normalizedBlowup X π) := hvar.1
  have htopW : (⊤ : Subalgebra k K) ∈ normalizedBlowup X π := ((ChartProperties.normalizedBlowupChartDescription k).of_princ hXv hπ htopX).2 ⟨1, hπtop⟩
  have hmodel : IsNormalizedBlowupModel X π (normalizedBlowup X π) := by
    refine ⟨π, hπ, fun R hR => by rw [hrad R hR], rfl, fun R hR => ?_⟩
    obtain ⟨g, hg⟩ := hvar.2.2.1 R hR
    refine ⟨g, fun hg0 => ?_, hg⟩
    obtain ⟨R₀, hR₀, j, hj, hj0, -, -, -, hdom⟩ := hR
    have hjp : j ∈ pullback X π R := Submodule.subset_span ⟨R₀, hR₀, hdom, hj⟩
    rw [hg, hg0] at hjp
    have : j ∈ (Submodule.span R ({0} : Set K) : Set K) := hjp
    rw [Submodule.span_singleton_eq_bot.2 rfl] at this
    exact hj0 this
  have hpull_top : pullback X π ⊤ = spanIn (⊤ : Subalgebra k K) {1} := by
    rw [(ChartProperties.idealSheafAxioms k).pull_self hXv hπ htopX, hπtop]
  have hpidl : IsCoherentIdeal (normalizedBlowup X π) (pullback X π) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hXv ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hWv hR⟩ hvar.2.1.1 hπ).1
  have hUo : IsOpenSubspace {R | R ∈ normalizedBlowup X π ∧ (1 : K) ∈ pullback X π R} (normalizedBlowup X π) :=
    ((ChartProperties.idealSheafAxioms k).unit_open ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hWv hR⟩ hpidl).1
  have hvg := hVG k E K F X π hS
  have hone : (1 : K) ∈ pullback X π ⊤ := by
    rw [hpull_top]; exact Submodule.subset_span rfl
  have had := hAd k E K F X π hS (normalizedBlowup X π) hmodel hWv
  exact ⟨{ model := normalizedBlowup X π, isNormalizedBlowupModel := hmodel, isNormalVariety := hWv, ξ := ⊤, hξ := htopW, numEquations := 0, equations := Fin.elim0,
                rootDegree := 1, roots := Fin.elim0, fπ := 1, hfπ := hpull_top, isStronglyVeryGood_atCenter := hvg,
                Vξ := {R | R ∈ normalizedBlowup X π ∧ (1 : K) ∈ pullback X π R}, isOpenIn_adaptedNbhd := hUo, mem_adaptedNbhd := ⟨htopW, hone⟩,
                adapted := had, adaptedNbhd_eq_of_numEquations_eq_zero := fun _ => rfl }, rfl, rfl, rfl, rfl⟩

end Foliation.AllRanks.Global.Assembly

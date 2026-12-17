import Mathlib
import Foliation.AllRanks.Global.Assembly.TrivialisedKummerModelStatements
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Foliation.Compat.Algebra Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem localizationAt_bot_eq_top (A : Subalgebra k K) (hfr : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    Desingularization.LogRegularModels.localizationAt A ⊥ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
  have h1 : a ∈ Desingularization.LogRegularModels.localizationAt A ⊥ := Algebra.subset_adjoin (Or.inl ha)
  have h2 : b⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A ⊥ := by
    refine Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩)
    intro hbot
    rw [Ideal.mem_bot] at hbot
    exact hb0 (congrArg Subtype.val hbot)
  rw [div_eq_mul_inv]
  exact (Desingularization.LogRegularModels.localizationAt A ⊥).mul_mem h1 h2

theorem trdeg_finite_of_fg_of_fractionField (A : Subalgebra k K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hfg : A.FG) :
    ∃ n : ℕ, Algebra.trdeg k K = n := by
  obtain ⟨t, ht⟩ := hfg
  subst ht
  haveI : IsFractionRing (Algebra.adjoin k (t : Set K)) K := Localizations.isFractionRing_of_spansFractionField hfrac
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set K)) K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors (Algebra.adjoin k (t : Set K)))
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (t : Set K)
  have hlt : Algebra.trdeg k K < Cardinal.aleph0 :=
    lt_of_le_of_lt h (Cardinal.lt_aleph0_of_finite _)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt
  exact ⟨n, hn⟩

theorem derivationSubmodule_fg_of_fg_of_fractionField (A : Subalgebra k K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hfg : A.FG)
    (F : Submodule K (Derivation k K K)) : F.FG := by
  haveI : IsFractionRing A K := Localizations.isFractionRing_of_spansFractionField hfrac
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  haveI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  haveI : Module.Finite K (Derivation k K K) :=
    Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k K)
  exact IsNoetherian.noetherian F

end

theorem foliationSettingOfRadicalIdeal_of_isFreeSGTangentAtIffIsFreeStronglyGoodAt (hGG : IsFreeSGTangentAtIffIsFreeStronglyGoodAt.{u}) : FoliationSettingOfRadicalIdeal.{u} := by
  intro k E _ _ _ _ _ _ K hKE F sX AX π hT hrad
  obtain ⟨hinv, hX, hs, -, hπ, hGGK⟩ := hT
  have hpos : 0 < sX := hX.1.1
  let j0 : Fin sX := ⟨0, hpos⟩
  have hfr := (hX.1.2 j0).2
  have hfg := (hX.1.2 j0).1
  have htop : (⊤ : Subalgebra k K) ∈ spaceOfAffineCharts AX :=
    (mem_spaceOfAffineCharts_iff AX ⊤).2 ⟨j0, ⊥, Ideal.isPrime_bot, (localizationAt_bot_eq_top (AX j0) hfr).symm⟩
  refine ⟨inferInstance, inferInstance, inferInstance, hKE, isVariety_spaceOfAffineCharts hX hs,
    fun R hR => hs R hR, hπ, hrad, ⟨⊤, htop, ?_⟩, fun R hR h1 => (hGG k E K hKE F R).1 (hGGK R hR h1),
    ⟨sX, AX, rfl, hX, hs⟩, hinv, trdeg_finite_of_fg_of_fractionField (AX j0) hfr hfg, derivationSubmodule_fg_of_fg_of_fractionField (AX j0) hfr hfg F⟩

  have hch : IsAffineChart (AX j0) := isChart_of_isSmoothModel hX.1 hs j0
  have hsub : spec (AX j0) ⊆ spaceOfAffineCharts AX := fun R hR => (mem_spaceOfAffineCharts_iff AX R).2 ⟨j0, hR⟩
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hSeq⟩ := hπ (AX j0) hch hsub
  have htopA : (⊤ : Subalgebra k K) ∈ spec (AX j0) :=
    ⟨⊥, Ideal.isPrime_bot, (localizationAt_bot_eq_top (AX j0) hfr).symm⟩
  rw [hSeq ⊤ htopA]
  have hfsp : f ∈ spanIn (⊤ : Subalgebra k K) S := Submodule.subset_span hfS
  have : (1 : K) = (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k K)) • f := by
    rw [Subalgebra.smul_def]; simp [hf0]
  rw [this]
  exact Submodule.smul_mem _ _ hfsp

end Foliation.AllRanks.Global.Assembly

import Mathlib
import Foliation.AllRanks.Global.Assembly.RegularAndGoodOnAffineChart

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Assembly

open AlgebraicGeometry CategoryTheory IsLocalRing Statement RationalCharts Local.GoodLocus

theorem kaehler_free_finite_of_isRegularLocalRing_localization (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime] (h : IsRegularLocalRing (Localization.AtPrime Q)) :
    Module.Free (Localization.AtPrime Q) (KaehlerDifferential k (Localization.AtPrime Q)) ∧
      Module.Finite (Localization.AtPrime Q) (KaehlerDifferential k (Localization.AtPrime Q)) := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k
  exact ⟨(Compat.Regularity.isRegularLocalRing_localization_iff_free_kaehler k A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k) Q).1 h, inferInstance⟩

theorem goodLocus_contains_basicOpen (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (T : Submodule A (Derivation k A A)) (Q : Ideal A) [Q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime Q)) (hC : ∃ C, IsCompl (localizeDerivationModule T Q) C) :
    ∃ g : A, g ∉ Q ∧ ∀ (Q' : Ideal A) [Q'.IsPrime], g ∉ Q' →
      IsRegularLocalRing (Localization.AtPrime Q') ∧ ∃ C, IsCompl (localizeDerivationModule T Q') C := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k
  obtain ⟨hfree, hfin⟩ := kaehler_free_finite_of_isRegularLocalRing_localization k A Q hreg
  haveI := hfree
  haveI := hfin
  obtain ⟨g2, hg2Q, hg2⟩ := Foliation.AllRanks.Global.Assembly.exists_basicOpen_isCompl_localizeDerivationModule T Q hC
  have hopen := Compat.Regularity.isOpen_regularLocus k A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)
  obtain ⟨_, ⟨g1, rfl⟩, hQV, hVsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := (⟨Q, inferInstance⟩ : PrimeSpectrum A)) hreg hopen
  have hg1Q : g1 ∉ Q := (PrimeSpectrum.mem_basicOpen _ _).1 hQV
  refine ⟨g1 * g2, fun hm => (Ideal.IsPrime.mem_or_mem inferInstance hm).elim hg1Q hg2Q, ?_⟩
  intro Q' _ hQ'
  have h1 : g1 ∉ Q' := fun hm => hQ' (Q'.mul_mem_right g2 hm)
  have h2 : g2 ∉ Q' := fun hm => hQ' (Q'.mul_mem_left g1 hm)
  refine ⟨?_, hg2 Q' h2⟩
  exact hVsub (show (⟨Q', inferInstance⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen g1 from
    (PrimeSpectrum.mem_basicOpen _ _).2 h1)

theorem localizeDerivationModule_free_finite_isStronglyGood_of_regular_isChartCompletionMap (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (T : Submodule A (Derivation k A A)) (Q : Ideal A) [Q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime Q)) (hC : ∃ C, IsCompl (localizeDerivationModule T Q) C) :
    Module.Free (Localization.AtPrime Q) (localizeDerivationModule T Q) ∧ Module.Finite (Localization.AtPrime Q) (localizeDerivationModule T Q) ∧
      IsStronglyGood (localizeDerivationModule T Q) := by
  obtain ⟨hfree, hfin⟩ := kaehler_free_finite_of_isRegularLocalRing_localization k A Q hreg
  haveI := hfree
  haveI := hfin
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  obtain ⟨C, hC⟩ := hC
  exact derivation_summand_free_finite_isStronglyGood_of_isCompl hC

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f]
  (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))

theorem isFreeStronglyGoodStalk_of_isRegularPointOfFoliation (x : X) (h : IsRegularPointOfFoliation f F x) : IsFreeStronglyGoodStalk f F x := by
  letI := functionFieldAlgebra f
  obtain ⟨U, hU, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  have hU' : IsAffineOpen U := hU
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  haveI : Algebra.FiniteType k (sectionSubalgebra f U) :=
    (Subalgebra.fg_iff_finiteType _).1 (sectionSubalgebra_fg f U hU')
  obtain ⟨hreg, hC⟩ := (isRegularPointOfFoliation_iff_sectionSubalgebra_localization f F U hU' x hxU).1 h
  exact (isFreeStronglyGoodStalk_iff_sectionSubalgebra_localization f F U hU' x hxU).2 (localizeDerivationModule_free_finite_isStronglyGood_of_regular_isChartCompletionMap k _ _ _ hreg hC)

theorem isClosed_singularLocus : IsClosed (singularLocus f F) := by
  letI := functionFieldAlgebra f
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have h : IsRegularPointOfFoliation f F x := by
    by_contra hn
    exact hx hn
  obtain ⟨U, hU, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  have hU' : IsAffineOpen U := hU
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  haveI : Algebra.FiniteType k (sectionSubalgebra f U) :=
    (Subalgebra.fg_iff_finiteType _).1 (sectionSubalgebra_fg f U hU')
  obtain ⟨hreg, hC⟩ := (isRegularPointOfFoliation_iff_sectionSubalgebra_localization f F U hU' x hxU).1 h
  obtain ⟨g, hgQ, hg⟩ := goodLocus_contains_basicOpen k _ (foliationTangentSubmodule F (sectionSubalgebra f U)) _ hreg hC
  obtain ⟨s, rfl⟩ := sectionToSubalgebra_surjective f U g
  refine ⟨X.basicOpen s, fun y hy => ?_, (X.basicOpen s).isOpen, ?_⟩
  · have hyU : y ∈ U := X.basicOpen_le s hy
    have hgy : sectionToSubalgebra f U s ∉ vanishingPrimeOfPoint f U y hyU :=
      fun hm => (sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff f U y hyU s).1 hm hy
    obtain ⟨hr, hc⟩ := hg (vanishingPrimeOfPoint f U y hyU) hgy
    have hy' : IsRegularPointOfFoliation f F y := (isRegularPointOfFoliation_iff_sectionSubalgebra_localization f F U hU' y hyU).2 ⟨hr, hc⟩
    exact fun hs => hs hy'
  · by_contra hxs
    exact hgQ ((sectionToSubalgebra_mem_vanishingPrimeOfPoint_iff f U x hxU s).2 hxs)

end Main

end Foliation.AllRanks.Global.Assembly

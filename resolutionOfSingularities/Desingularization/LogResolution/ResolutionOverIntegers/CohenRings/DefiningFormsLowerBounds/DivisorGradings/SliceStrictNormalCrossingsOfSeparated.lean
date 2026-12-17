import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceGeneralizationOfRegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealImageAsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryMonoidUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImageSpanSingleton
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SliceStrictNormalCrossings
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.sliceIsStrictNormalCrossings_of_sliceClosureSeparated (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (s : Fin e → Λ) (φ : Λ →+* Λ) (hM : ModelProperties Λ)
    (hVan : FormIdealVanishesAtGenericPoint Λ p κ red s t φ) (hSep : SliceClosureSeparated Λ p κ red s t φ) : SliceIsStrictNormalCrossings Λ p κ red s t φ := by
  intro hMB D P x hx hxη m f' hm hf' hgen ⟨L, hL, hf'L⟩
  haveI := hMB.isNoetherianRing_of_frobeniusLiftBase; haveI := hMB.isDomain
  obtain ⟨i₀, hi₀⟩ := hf'L
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  have hV : IsNormalVariety D.blowupSpace := (hM.var hmod).1
  have hxpt := isChartPoint_of_mem hV hx
  have hηpt := isChartPoint_of_mem hV P.ηmem
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hxpt
  have := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hxpt
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hηpt
  have := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hηpt
  have hspec : P.η ∈ spec x := mem_spec_of_le hV hx P.ηmem hxη
  have hmu := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isUnitIn_of_mem_boundaryMonoid hM P hx hxη hm
  have hf'η := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.not_isUnitIn_of_pullback_formIdeal_eq_spanIn hM P (hVan hMB D P) hxη hmu hgen
  have hspan := MonomialDegreeIdeal.span_maximalIdealGenerators L hL
  have hf := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal L hL
  have hdim' : ringKrullDim x = ((Fintype.card (Fin L.r ⊕ Fin L.c) : ℕ) : WithBot ℕ∞) := by rw [L.dim]; simp
  have hreg := MonomialDegreeIdeal.isRegularLocalRing_of_span_eq_maximalIdeal _ hspan hdim'
  have hli := MonomialDegreeIdeal.linearIndependent_toCotangent_of_span_eq_maximalIdeal _ hf hspan hdim'
  have hfam_i : MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inr i₀) = ⟨f', hf'⟩ := Subtype.ext hi₀
  have hprime : (Ideal.span {(⟨f', hf'⟩ : x)}).IsPrime := by
    have := MonomialDegreeIdeal.isPrime_span_image_of_isRegularLocalRing _ hf hli hreg {Sum.inr i₀}
    rwa [Set.image_singleton, hfam_i] at this
  have hf'0 : (⟨f', hf'⟩ : x) ≠ 0 := by
    intro h0
    apply hli.ne_zero (Sum.inr i₀)
    rw [Ideal.toCotangent_eq_zero]
    show MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inr i₀) ∈ maximalIdeal x ^ 2
    rw [hfam_i, h0]
    exact zero_mem _
  have hfη : P.f ∈ P.η := by
    have h : P.f ∈ spanIn P.η {P.f} := Submodule.subset_span rfl
    rw [← P.ηmax] at h; exact h.1
  have hmaxη : maximalIdeal P.η = Ideal.span {(⟨P.f, hfη⟩ : P.η)} := by
    ext z
    rw [ToricExtensionRegularity.mem_maximalIdeal_iff_mem_nonUnitsIn (chartAxioms_of_isNoetherianRing Λ), P.ηmax, ToricExtensionRegularity.mem_ideal_span_iff_mem_spanIn, Set.image_singleton]
  have hker : ∀ z : x, ¬ IsUnitIn P.η (z : D.Hp.K) → z ∈ Ideal.span {(⟨f', hf'⟩ : x)} :=
    mem_span_of_not_isUnitIn hxη hspec hfη hmaxη ⟨f', hf'⟩ hprime hf'0 hf'η
  have hσ0 : ∀ z : x, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη z = 0 ↔ z ∈ Ideal.span {(⟨f', hf'⟩ : x)}) := by
    intro z; constructor
    · intro hz; apply hker
      have h0 : P.ρ ⟨z, hxη z.2⟩ = 0 := congrArg Subtype.val hz
      exact (P.ker _).1 h0
    · intro hz
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      apply Subtype.ext
      show P.ρ ⟨_, _⟩ = 0
      rw [P.ker]
      intro hu
      apply hf'η
      have hu' : IsUnitIn P.η (f' * (w : D.Hp.K)) := by
        have e : ((w * ⟨f', hf'⟩ : x) : D.Hp.K) = f' * w := by
          rw [Subalgebra.coe_mul, mul_comm]
        rw [← e]; exact hu
      exact NormalAffineChart.IsUnitIn.of_mul_left hu' (hxη hf') (hxη w.2)
  have hσker : RingHom.ker (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη).toRingHom = Ideal.span {(⟨f', hf'⟩ : x)} := by
    ext z; rw [RingHom.mem_ker]; exact hσ0 z
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isLocalRing_imageInResidueField P.η P.ρ hxη
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isNoetherianRing_imageInResidueField P.η P.ρ hxη
  have e : (x ⧸ Ideal.span {(⟨f', hf'⟩ : x)}) ≃+* imageInResidueField P.η P.ρ x :=
    (Ideal.quotEquivOfEq hσker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη).toRingHom) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage_surjective P.η P.ρ hxη))
  have hdq : ringKrullDim (x ⧸ Ideal.span {(⟨f', hf'⟩ : x)}) + 1 = ringKrullDim x :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf'0) (hfam_i ▸ hf (Sum.inr i₀))
  have hc := i₀.pos
  have hdimR : ringKrullDim (imageInResidueField P.η P.ρ x) = ((L.r + (L.c - 1) : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv e]
    apply withBot_eq_of_add_one_eq_succ
    rw [hdq, L.dim]; congr 1; omega
  have hxloc : IsLocalSubalgebra x := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hxpt).1
  have hmemσ : ∀ z : x, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη z ∈ maximalIdeal (imageInResidueField P.η P.ρ x) ↔ z ∈ maximalIdeal x := by
    intro z
    rw [mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit, mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.coe_residueOnImage]
    exact not_congr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.isUnitIn_imageInResidueField_iff P.ker hxη (oneAddIsUnitOfNonUnit_of_isLocalSubalgebra hxloc) ⟨z, hxη z.2⟩ z.2)
  let famR : Fin L.r ⊕ Fin (L.c - 1) → imageInResidueField P.η P.ρ x :=
    Sum.elim (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη (MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inl i)))
      (fun j => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη (MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inr (indicesExcept i₀ j))))
  have hmaxR : Ideal.span (Set.range famR) = maximalIdeal (imageInResidueField P.η P.ρ x) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      cases k with
      | inl i => exact (hmemσ _).2 (hf _)
      | inr j => exact (hmemσ _).2 (hf _)
    · intro w hw
      obtain ⟨z, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage_surjective P.η P.ρ hxη w
      have hz := (hmemσ z).1 hw
      rw [← hspan] at hz
      have h2 := Ideal.mem_map_of_mem (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη).toRingHom hz
      rw [Ideal.map_span] at h2
      refine (Ideal.span_le.2 ?_) h2
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      cases k with
      | inl i => exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
      | inr j =>
        by_cases hj : j = i₀
        · subst hj
          have h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη (MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inr j)) = 0 :=
            (hσ0 _).2 (by rw [hfam_i]; exact Ideal.mem_span_singleton_self _)
          show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη (MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inr j)) ∈ _
          rw [h0]; exact zero_mem _
        · obtain ⟨j', rfl⟩ := exists_indicesExcept_eq_of_ne i₀ j hj
          exact Ideal.subset_span ⟨Sum.inr j', rfl⟩
  let xs : Fin L.r → P.K' := fun i => (famR (Sum.inl i) : P.K')
  let ys : Fin (L.c - 1) → P.K' := fun j => (famR (Sum.inr j) : P.K')
  have hmaxN : nonUnitsIn (imageInResidueField P.η P.ρ x) = spanIn (imageInResidueField P.η P.ρ x) (Set.range xs ∪ Set.range ys) := by
    rw [nonUnitsIn_eq_spanIn_of_span_eq_maximalIdeal famR hmaxR, ← Set.Sum.elim_range]
    congr 2
    funext k; cases k <;> rfl
  have hx0 : ∀ i, xs i ≠ 0 := by
    intro i h0
    have h1 : famR (Sum.inl i) = 0 := Subtype.ext h0
    have h2 := (hσ0 _).1 h1
    rw [← hfam_i, ← Set.image_singleton] at h2
    exact MonomialDegreeIdeal.notMem_span_image_of_notMem _ hf hli (S := {Sum.inr i₀}) (i := Sum.inl i) (by simp) h2
  obtain ⟨g, hg⟩ := (D.snc x hx).2
  obtain ⟨hgη, hπ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.boundaryIdeal_image_eq_spanIn_residue hM P hx hxη (fun R hR hRη h => hSep hMB D P x hx R hR hxη hRη h) hg
  have hgp : g ∈ pullback D.Hp.F.X D.Hp.F.π x := by rw [hg]; exact Submodule.subset_span rfl
  have hgx : g ∈ x := pullback_subset (fun R0 hR0 => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing.subset_of_isCoherentIdeal D.Hp.F.var D.Hp.F.idl hR0) x hgp
  obtain ⟨a₀, ha₀, hord, hrad0⟩ := L.bdry
  obtain ⟨hE1, M, hM2⟩ := prod_chartUnits_zpow_mem_spanIn_and_exists_pow L hL a₀ ha₀ hord
  have hEx : ((∏ i, L.e i ^ a₀ i : D.Hp.Kˣ) : D.Hp.K) ∈ x := L.mem a₀ ha₀
  have hgrad : g ∈ radicalIn x (pullback D.Hp.F.X D.Hp.F.π x) := ⟨hgx, 1, by rw [pow_one]; exact Submodule.subset_span hgp⟩
  rw [hrad0] at hgrad
  obtain ⟨-, N, hN⟩ := hgrad
  have hErad : ((∏ i, L.e i ^ a₀ i : D.Hp.Kˣ) : D.Hp.K) ∈ radicalIn x {((∏ i, L.e i ^ a₀ i : D.Hp.Kˣ) : D.Hp.K)} :=
    ⟨hEx, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad0] at hErad
  obtain ⟨-, M', hM'⟩ := hErad
  have hsp : spanIn x (pullback D.Hp.F.X D.Hp.F.π x) = spanIn x {g} := by rw [hg, spanIn_spanIn]
  rw [hsp] at hM'
  have hPx : (∏ i, L.boundaryEquation i) ∈ x := Subalgebra.prod_mem _ fun i _ => MonomialDegreeIdeal.boundaryEquation_mem L hL i
  have hA : g ^ N ∈ spanIn x {∏ i, L.boundaryEquation i} := mem_spanIn_singleton_trans hN hE1
  have hB : (∏ i, L.boundaryEquation i) ^ (M * M') ∈ spanIn x {g} := by
    rw [pow_mul]; exact mem_spanIn_singleton_trans (pow_mem_spanIn_singleton_pow hM2 M') hM'
  have hA' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage_mem_spanIn_singleton P.η P.ρ hxη (u := ⟨g, hgx⟩ ^ N) (v := ⟨∏ i, L.boundaryEquation i, hPx⟩) hA
  have hB' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage_mem_spanIn_singleton P.η P.ρ hxη (u := ⟨∏ i, L.boundaryEquation i, hPx⟩ ^ (M * M')) (v := ⟨g, hgx⟩) hB
  have hprod : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residueOnImage P.η P.ρ hxη ⟨∏ i, L.boundaryEquation i, hPx⟩ : imageInResidueField P.η P.ρ x) : P.K') = ∏ i, xs i := by
    have e : (⟨∏ i, L.boundaryEquation i, hPx⟩ : x) = ∏ i, MonomialDegreeIdeal.maximalIdealGenerators L (MonomialDegreeIdeal.boundaryEquation_mem L hL) (Sum.inl i) := by
      apply Subtype.ext; simp [MonomialDegreeIdeal.maximalIdealGenerators]
    rw [e, map_prod]; simp [xs, famR]
  rw [map_pow, SubmonoidClass.coe_pow, hprod] at hA'
  rw [map_pow, SubmonoidClass.coe_pow, hprod] at hB'
  have hrad : radicalIn (imageInResidueField P.η P.ρ x) (P.boundaryIdeal (imageInResidueField P.η P.ρ x)) = radicalIn (imageInResidueField P.η P.ρ x) {∏ i, xs i} := by
    rw [hπ', radicalIn_spanIn]
    exact radicalIn_singleton_eq_of_pow_mem N (M * M') hA' hB'
  exact ⟨isSncAt_of_span_eq_nonUnitsIn xs ys (fun i => (famR _).2) (fun j => (famR _).2) hx0 hmaxN hdimR hrad, _, hπ'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

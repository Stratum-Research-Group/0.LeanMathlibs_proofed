import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChainRegularity
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.BlowupChartAgreement
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescent
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSpans
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.RefinedChartJacobians
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X : Subalgebra A K) (G : Set K) (g : K) :
    X ≤ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X : Set K) G g := fun x hx =>
  (integralClosure (Algebra.adjoin A ((X : Set K) ∪ (fun n => n * Ring.inverse g) '' G)) K).algebraMap_mem
    ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.isRegularLocalRing_at_of_localization_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (IS : Ideal A) (V : Subalgebra A K → Set K) (X' Xg : Subalgebra A K) (G J0 : Set K) (j t t' : K) (hjG : j ∈ G)
    (hjnz : j ∈ nonZeroDivisors K) (ht : t ∈ X') (hu : IsUnit t)
    (hloc : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t')
    (hB : V (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) = (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K))
    (hA2 : V (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') = (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0 : Set K))
    (hA1 : ∀ j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0, j ∈ nonZeroDivisors K →
      ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t' : Set K) J0 j)) [Pp.IsPrime],
        IS.map (algebraMap A _) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp))
    (P : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j)) [hPp : P.IsPrime]
    (hIS : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j)) ≤ P)
    (htP : (⟨t, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra X' G j ht⟩ : _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j) ∉ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hspanEq : (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K) = Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0 := by
    rw [← hB, hloc, hA2]
  have hS : (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K) = Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) J0 :=
    hspanEq.trans (_root_.Desingularization.FunctorialResolution.ChainConstruction.span_congr_ring hloc.symm J0)
  have hjmem : j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0 := by
    have h1 : j ∈ (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K) := Submodule.subset_span hjG
    rw [hspanEq] at h1
    exact h1
  have hchart : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j : Set K) ∪ {Ring.inverse t}) =
      _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t' : Set K) J0 j := by
    have e1 : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j : Set K) ∪ {Ring.inverse t}) =
        _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t : Set K) G j :=
      _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_inverse_normalizedBlowup X' G j ht hu
    rw [e1, ← hloc]
    exact congrArg (fun B : Subalgebra A K => (integralClosure B K).restrictScalars A)
      (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_eq_of_span _ _ _ j hS)
  have hreg := _root_.Desingularization.FunctorialResolution.ChainConstruction.regular_transport_of_eq hchart IS (hA1 j hjmem hjnz)
  obtain ⟨P', hP', hPP', ⟨eqv⟩⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.exists_prime_adjoin_inverse_equiv (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra X' G j ht) hu P htP
  have hISP' : IS.map (algebraMap A (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j : Set K) ∪
      {Ring.inverse t}))) ≤ P' := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact hPP' _ (hIS (Ideal.mem_map_of_mem _ ha))
  have := @hreg P' hP' hISP'
  exact IsRegularLocalRing.of_ringEquiv eqv.symm

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.chain_regularOver_of_setup {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [IsArtinianRing K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (𝔈 : Submodule A K) (IS : Ideal A)
    (s : Finset ℕ) (e : ℕ → K) (mc : ℕ) (cc : Fin mc → K) (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K)
    (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K)
    (hXp : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG)
    (hJG : ∀ i l l', JG i l l' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ∧ JG i l l' ∈ nonZeroDivisors K)
    (hPr : ∀ (i : Fin mc) (R : Subalgebra A K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ R → ∀ (P : Ideal R) [P.IsPrime],
      ∃ t ∈ nonZeroDivisors (Localization.AtPrime P), IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t})
    (hB : ∀ i l, ∀ x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l, x ∈ nonZeroDivisors K →
        _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) =
          (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) (Set.range (JG i l)) : Set K))
    (hA : ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
      ∀ (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K →
        ∀ x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g, x ∈ nonZeroDivisors K →
          _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x) =
            (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x)
              (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) : Set K) ∧
          ∀ j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x)
              (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)), j ∈ nonZeroDivisors K →
            ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x)
                (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) j)) [Pp.IsPrime],
              IS.map (algebraMap A _) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularOverCenter IS (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) := by
  intro i l l' P hPi hIS
  have hle1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ≤ (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K).thirdChartAlgebra i l l' :=
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) (JG i l l')
  have hle0 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K).thirdChartAlgebra i l l' :=
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) _ _).trans hle1
  refine ⟨?_, hPr i _ hle0 P⟩
  have hIS𝔓 : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)) ≤ P.comap (Subalgebra.inclusion hle1) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact hIS (Ideal.mem_map_of_mem _ ha)
  obtain ⟨c, c', hc, hc', hc𝔈, hc'𝔈, hu, ρ, hXX, g, hg, hgnz, t, ht, t', ht𝔓, htnz, ht'nz, ht'Xg, hloc⟩ :=
    hXp i l (P.comap (Subalgebra.inclusion hle1)) inferInstance hIS𝔓
  have hBt := hB i l t ht htnz
  have hAt := hA c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz t' ht'Xg ht'nz
  have htP : (⟨t, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra _ _ _ ht⟩ : _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) (Set.range (JG i l))
      (JG i l l')) ∉ P := by
    intro h
    apply ht𝔓
    rw [Ideal.mem_comap, Subalgebra.inclusion_mk]
    exact h
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.isRegularLocalRing_at_of_localization_eq IS (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)
    (Set.range (JG i l)) (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) (JG i l l') t t' ⟨l', rfl⟩
    (hJG i l l').2 ht (IsArtinianRing.isUnit_of_mem_nonZeroDivisors htnz) hloc hBt hAt.1 hAt.2 P (hPp := hPi) hIS htP

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.jacobianValueSet_localization_refinedChart_of_setup {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (mc : ℕ) (cc : Fin mc → K) (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K)
    (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K)
    (hJG : ∀ i l l', JG i l l' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ∧ JG i l l' ∈ nonZeroDivisors K)
    (hV : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)) (i : Fin mc) (l : Fin (mn i)) (x : K)
    (hL : _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) ⊆
      (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x)
        (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) : Set K)) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) =
      (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) (Set.range (JG i l)) : Set K) := by
  have hle : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)
  apply Set.Subset.antisymm
  · refine hL.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨f, hf, rfl⟩
    have h1 : (f : K) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) :=
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_span_jetGenerator_iff S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ hV i l f f.2).2 ⟨f.2, hf⟩
    exact _root_.Desingularization.FunctorialResolution.ChainConstruction.span_mono_ring hle _ h1
  · apply _root_.Desingularization.FunctorialResolution.ChainConstruction.span_valuationBoundedSet_subset
    rintro _ ⟨l', rfl⟩
    have hm : JG i l l' ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) :=
      Submodule.subset_span ⟨l', rfl⟩
    obtain ⟨hJ1, hJ2⟩ := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_span_jetGenerator_iff S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ hV i l _ (hJG i l l').1).1 hm
    refine ⟨hle hJ1, ?_⟩
    intro κ _ _ hκ P t P₀ hGood hO i₀ y hy
    exact hJ2 κ hκ P t (P₀.comp (Subalgebra.inclusion hle).toRingHom) hGood
      ⟨fun f' => hO.1 (Subalgebra.inclusion hle f'), fun f' => hO.2 (Subalgebra.inclusion hle f')⟩ i₀ y hy

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jacobianValueSet_localization_refinedChart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSetEqJetSpanOfLocalization.{u} := by
  intro hL k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hDim hFF hP mc cc hspan hunit mn nnG mJ JG hN hXp hJG hV i l x hx hxn
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.jacobianValueSet_localization_refinedChart_of_setup S Ach J d mc cc mn nnG mJ JG hJG hV i l x
    (hL k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP mc cc hspan hunit
      mn nnG hN hXp i l x hx hxn)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chain_regularOver_of_chartLocalization_descent_jacobianIdeal : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChainRegularOverCenterOfParts.{u} := by
  intro hX hD hB k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hDim hFF hP mc cc hspan hunit mn nnG mJ JG hN hXp hJG hV
  have : IsArtinianRing K := hR.1
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.chain_regularOver_of_setup S Ach J d 𝔈 IS s e mc cc mn nnG mJ JG hXp hJG (hX A K 𝔈 IS mc cc hspan hunit).2
    (hB k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP mc cc hspan hunit mn
      nnG mJ JG hN hXp hJG hV)
    (hD k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP mc cc hspan hunit)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chain_regularOver_of_chartLocalization_descent_jacobianLocalization : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChainRegularOverCenterOfLocalization.{u} := fun hX hD hL => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chain_regularOver_of_chartLocalization_descent_jacobianIdeal hX hD (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jacobianValueSet_localization_refinedChart hL)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chain_regularOver_of_descent_of_jacobianLocalization (hD : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescendsToLocalizedCharts.{u}) (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizes.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChainRegularOverCenter.{u} := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chain_regularOver_of_chartLocalization_descent_jacobianLocalization _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupCharts_locally_agree_and_ideal_principal hD hL

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.RefinedChartJacobians

import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

theorem le_normalizedBlowupSubalgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X : Subalgebra A K) (G : Set K) (g : K) :
    X ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X : Set K) G g := by
  intro x hx
  rw [Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1,
    Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  have hx' : x ∈ Algebra.adjoin A ((X : Set K) ∪ (fun n => n * Ring.inverse g) '' G) :=
    Algebra.subset_adjoin (Or.inl hx)
  exact (isIntegral_algebraMap :
    IsIntegral (Algebra.adjoin A ((X : Set K) ∪ (fun n => n * Ring.inverse g) '' G))
      (algebraMap (Algebra.adjoin A ((X : Set K) ∪ (fun n => n * Ring.inverse g) '' G)) K ⟨x, hx'⟩))

theorem regular_transport_of_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {S S' : Subalgebra A K} (h : S = S')
    (IS : Ideal A) (H : ∀ (Pp : Ideal S') [Pp.IsPrime], IS.map (algebraMap A S') ≤ Pp →
      IsRegularLocalRing (Localization.AtPrime Pp)) :
    ∀ (Pp : Ideal S) [Pp.IsPrime], IS.map (algebraMap A S) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp) := by
  subst h
  exact H

theorem span_congr_ring {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {R R' : Subalgebra A K} (h : R = R')
    (G : Set K) : (Submodule.span R G : Set K) = Submodule.span R' G := by
  subst h
  rfl

theorem isRegularLocalRing_at_chart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
    (IS : Ideal A) (V : Subalgebra A K → Set K) (X' Xg : Subalgebra A K) (G J0 : Set K) (j t t' : K) (hjG : j ∈ G)
    (hjnz : j ∈ nonZeroDivisors K) (ht : t ∈ X') (htnz : t ∈ nonZeroDivisors K)
    (hloc : adjoinInverse X' t = adjoinInverse Xg t')
    (hB : V (adjoinInverse X' t) = (Submodule.span (adjoinInverse X' t) G : Set K))
    (hA2 : V (adjoinInverse Xg t') = (Submodule.span (adjoinInverse Xg t') J0 : Set K))
    (hA1 : ∀ j ∈ Submodule.span (adjoinInverse Xg t') J0, j ∈ nonZeroDivisors K →
      ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (adjoinInverse Xg t' : Set K) J0 j)) [Pp.IsPrime],
        IS.map (algebraMap A _) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp))
    (P : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j)) [hPp : P.IsPrime]
    (hIS : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j)) ≤ P)
    (htP : (⟨t, le_normalizedBlowupSubalgebra X' G j ht⟩ : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j) ∉ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  classical
  have htu : IsUnit t := SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) htnz
  have htN : t ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j :=
    le_normalizedBlowupSubalgebra X' G j ht
  obtain ⟨P', hP', hPP', ⟨eqv⟩⟩ :=
    SubalgebraLocalization.exists_prime_adjoin_inverse_equiv
      (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j) htN htu P htP
  
  rw [hloc] at hB
  have hspan : (Submodule.span (adjoinInverse Xg t') G : Set K) = Submodule.span (adjoinInverse Xg t') J0 :=
    hB.symm.trans hA2
  have hjJ0 : j ∈ Submodule.span (adjoinInverse Xg t') J0 := by
    have hj1 : j ∈ (Submodule.span (adjoinInverse Xg t') G : Set K) := Submodule.subset_span hjG
    rw [hspan] at hj1
    exact hj1
  
  have hS : Algebra.adjoin A
      (((_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j : Subalgebra A K) : Set K) ∪
        {Ring.inverse t}) =
      _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (adjoinInverse Xg t' : Set K) J0 j := by
    have h1 := SubalgebraLocalization.adjoin_inverse_normalizedBlowup X' G j ht htu
    have h2 := SubalgebraLocalization.adjoin_eq_of_span (adjoinInverse Xg t') G J0 j hspan
    rw [Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1,
      Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1]
    rw [h1]
    have h3 : Algebra.adjoin A ((X' : Set K) ∪ {Ring.inverse t}) = adjoinInverse Xg t' := by
      rw [← hloc, adjoinInverse.eq_1]
    rw [h3, h2]
  have hISP' : IS.map (algebraMap A (Algebra.adjoin A
      (((_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (X' : Set K) G j : Subalgebra A K) : Set K) ∪
        {Ring.inverse t}))) ≤ P' := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap]
    have ha1 := hPP' _ (hIS (Ideal.mem_map_of_mem _ ha))
    convert ha1 using 1
    exact Subtype.ext rfl
  haveI : IsRegularLocalRing (Localization.AtPrime P') :=
    regular_transport_of_eq hS IS (hA1 j hjJ0 hjnz) P' hISP'
  exact IsRegularLocalRing.of_ringEquiv eqv.symm

theorem regularity_of_local_descent_ideal (hX : DoubleChartLocalization.{u}) (hA : RegularityDescends.{u}) (hB : RegularIdealSpans.{u}) : ChainRegularOverIdeal.{u} := by
  unfold ChainRegularOverIdeal
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet
    mc cc hspan hnzd mn nnG mJ JG hcov hlocs hJG hval
  unfold RegularOverSingularIdeal
  intro i l l' P hPprime hP
  have hX' := hX
  unfold DoubleChartLocalization at hX'
  have hle2 : secondChart cc nnG i l ≤ (⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain A K).thirdChart i l l' :=
    le_normalizedBlowupSubalgebra (secondChart cc nnG i l) (Set.range (JG i l)) (JG i l l')
  have hle1 : centerChart (K := K) cc (cc i) ≤ secondChart cc nnG i l :=
    le_normalizedBlowupSubalgebra (centerChart (K := K) cc (cc i)) (Set.range (nnG i)) (nnG i l)
  refine ⟨?_, (hX' A K 𝔠 IS mc cc hspan hnzd).2 i ((⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain A K).thirdChart i l l') (hle1.trans hle2) P⟩
  
  have hmap : IS.map (algebraMap A (secondChart cc nnG i l)) ≤ P.comap (Subalgebra.inclusion hle2) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, AlgHom.commutes]
    exact hP (Ideal.mem_map_of_mem _ ha)
  obtain ⟨c, c', hc, hc', hc𝔠, hc'𝔠, hnz, ρ, hinv, g, hg, hgnz, t, ht, t', htP, htnz, ht'nz, ht'X, hloceq⟩ :=
    hlocs i l (P.comap (Subalgebra.inclusion hle2)) (Ideal.comap_isPrime _ _) hmap
  have hBs := hB k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc hspan hnzd
    mn nnG mJ JG hcov hlocs hJG hval i l t ht htnz
  obtain ⟨hA2, hA1⟩ := hA k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc hspan hnzd
    c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hinv g hg hgnz t' ht'X ht'nz
  exact isRegularLocalRing_at_chart (hPp := hPprime) IS (valuationBoundedSet S Ach J d) (secondChart cc nnG i l)
    (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) (Set.range (JG i l))
    (valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)) (JG i l l') t t'
    ⟨l', rfl⟩ (hJG i l l').2 ht htnz hloceq hBs hA2 hA1 P hP (fun h => htP (Ideal.mem_comap.2 h))

end

end Desingularization.FunctorialResolution.ChainConstruction

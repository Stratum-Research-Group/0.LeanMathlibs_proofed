import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularity
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartIso
import Desingularization.FunctorialResolution.ChainConstruction.RegularChartDescent
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.IntegralTransport
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSpans
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.JetValuationStep
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private theorem jet_valuation_step_of_regular (IS : Ideal A) (Xg : Subalgebra A K) (hXg : ∀ z : K, IsIntegral Xg z → z ∈ Xg) (J0 : Set K)
    (hJ0 : J0 ⊆ Xg) (hJ0s : (Submodule.span Xg J0 : Set K) ⊆ J0) {N0 : Type u} [CommRing N0] (φ : N0 ≃+* Xg)
    (t₀ : N0) (tK : K) (hφt : ((φ t₀ : Xg) : K) = tK)
    (hA : _root_.Desingularization.FunctorialResolution.NormalizedBlowupRegularOver (Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}) t₀)
    (htIS : ∀ M : Subalgebra A K, Xg ≤ M → ∀ 𝔓 : Ideal M, IS.map (algebraMap A M) ≤ 𝔓 → ∃ h : tK ∈ M, ⟨tK, h⟩ ∈ 𝔓)
    (x : K) (hx : x ∈ Xg) (hxu : IsUnit x) (j : K) (hj : j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) J0)
    (hju : IsUnit j) (Pp : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x : Set K) J0 j)) [hPp : Pp.IsPrime]
    (hIS : IS.map (algebraMap A _) ≤ Pp) : IsRegularLocalRing (Localization.AtPrime Pp) := by
  obtain ⟨n, hn⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.exists_pow_mul_mem_span Xg hx hxu J0 hj
  have hj₁ : x ^ n * j ∈ J0 := hJ0s hn
  have hj₁u : IsUnit (x ^ n * j) := (hxu.pow n).mul hju
  set y₁ := φ.symm ⟨x ^ n * j, hJ0 hj₁⟩ with hy₁d
  have hy₁ : ((φ y₁ : Xg) : K) = x ^ n * j := by rw [hy₁d, RingEquiv.apply_symm_apply]
  set I := Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0} with hI
  have himg : (fun y => ((φ y : Xg) : K)) '' (I : Set N0) = J0 := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      induction hy using Submodule.span_induction with
      | mem z hz => exact hz
      | zero => dsimp only; rw [map_zero]; exact hJ0s (zero_mem _)
      | add y₁ y₂ _ _ h₁ h₂ =>
        dsimp only
        rw [map_add, Subalgebra.coe_add]
        exact hJ0s (add_mem (Submodule.subset_span h₁) (Submodule.subset_span h₂))
      | smul r z _ h =>
        dsimp only
        rw [smul_eq_mul, map_mul, Subalgebra.coe_mul]
        exact hJ0s (Submodule.smul_mem _ (φ r) (Submodule.subset_span h))
    · intro hw
      refine ⟨φ.symm ⟨w, hJ0 hw⟩, Ideal.subset_span ?_, by simp⟩
      show ((φ (φ.symm ⟨w, hJ0 hw⟩) : Xg) : K) ∈ J0
      rw [RingEquiv.apply_symm_apply]; exact hw
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.exists_normalizedChart_transport Xg hXg φ I y₁ (by rw [hy₁]; exact hj₁u)
  obtain ⟨ψ', hψ'⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.exists_equiv_of_eq (T₂ := _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Xg : Set K) J0 (x ^ n * j))
    (by rw [himg, hy₁]) ⟨ψ, hψ⟩
  have hinvL : Ring.inverse (x ^ n) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x := by
    rw [← Ring.inverse_pow]
    exact pow_mem (show Ring.inverse x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x from Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))) n
  have hN : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x : Set K) J0 j =
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Xg : Set K) J0 (x ^ n * j) : Set K) ∪ {Ring.inverse x}) := by
    calc _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x : Set K) J0 j = _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x : Set K) J0 (x ^ n * j) :=
          congrArg (fun B : Subalgebra A K => (integralClosure B K).restrictScalars A)
            (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoin_div_rescale (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) J0 (hxu.pow n) (pow_mem (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse Xg hx) n) hinvL)
      _ = _ := (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_inverse_normalizedBlowup Xg J0 (x ^ n * j) hx hxu).symm
  refine _root_.Desingularization.FunctorialResolution.ChainConstruction.regular_transport_of_eq hN IS ?_ Pp hIS
  intro Pp' _ hIS'
  obtain ⟨𝔓, h𝔓, hmem, ⟨e1⟩⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.exists_prime_localization_equiv (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Xg : Set K) J0 (x ^ n * j))
    (_root_.Desingularization.FunctorialResolution.ChainConstruction.le_normalizedBlowupSubalgebra Xg J0 _ hx) hxu Pp'
  have hIS𝔓 : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Xg : Set K) J0 (x ^ n * j))) ≤ 𝔓 := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact hmem _ (hIS' (Ideal.mem_map_of_mem _ ha))
  obtain ⟨htM, ht𝔓⟩ := htIS _ (_root_.Desingularization.FunctorialResolution.ChainConstruction.le_normalizedBlowupSubalgebra Xg J0 _) 𝔓 hIS𝔓
  have hψt : ψ' (algebraMap N0 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I y₁) t₀) = ⟨tK, htM⟩ := by
    apply Subtype.ext
    rw [hψ']
    erw [IsLocalization.lift_eq]
    exact hφt
  have hQt : algebraMap N0 (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I y₁) t₀ ∈ 𝔓.comap ψ' := by
    rw [Ideal.mem_comap, hψt]; exact ht𝔓
  have hreg := hA y₁ (Ideal.subset_span (show ((φ y₁ : Xg) : K) ∈ J0 by rw [hy₁]; exact hj₁))
    ⟨𝔓.comap ψ', inferInstance⟩ hQt
  obtain ⟨e2⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.atPrime_ringEquiv ψ' 𝔓
  haveI : IsRegularLocalRing (Localization.AtPrime (𝔓.comap ψ')) := hreg
  haveI : IsRegularLocalRing (Localization.AtPrime 𝔓) := IsRegularLocalRing.of_ringEquiv e2
  exact IsRegularLocalRing.of_ringEquiv e1

private theorem adjoin_le_nblKcG (X G : Set K) (g : K) :
    Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) X G g := by
  intro x hx
  exact (Subalgebra.mem_restrictScalars _).2
    (isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) (A := K)
      (x := ⟨x, hx⟩))

private theorem mul_inverse_mem_generatedAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) {a : K} (ha : a ∈ Submodule.span A (Set.range cc)) :
    a * Ring.inverse b ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b := by
  refine adjoin_le_nblKcG (A := A) (Set.range (algebraMap A K)) (Set.range cc) b ?_
  induction ha using Submodule.span_induction with
  | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hy r

private theorem mul_ofIdeal_le (𝔈 : Submodule A K) (IS : Ideal A) : 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 := by
  refine Submodule.mul_le.2 fun m hm n hn => ?_
  obtain ⟨i, -, rfl⟩ := hn
  rw [Algebra.linearMap_apply, mul_comm, ← Algebra.smul_def]
  exact 𝔈.smul_mem i hm

end

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_valuation_step_of_isomorphism (hI : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartEquivChartAlgebra.{u}) (hD : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularOverCenter.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalizedChartRegular.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hE hEI hDim hFF hP mc
    cc hspan hccu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz x hx hxnz j hj hjnz Pp hPpI hIS
  have hunit : ∀ z : K, z ∈ nonZeroDivisors K → IsUnit z := fun z hz =>
    (haveI : IsArtinianRing K := hR.1; IsArtinianRing.isUnit_of_mem_nonZeroDivisors hz)
  have hgu := hunit _ hgnz
  refine (hI k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hE hEI hDim hFF hP mc cc hspan
    hccu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu).elim fun φ hφ => ?_
  have hcu : IsUnit c := isUnit_of_mul_isUnit_left hu
  have hc'E : c' ∈ 𝔈 := mul_ofIdeal_le 𝔈 IS hc'𝔈
  have hdiv : ∀ a ∈ 𝔈, a * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') := by
    intro a ha
    have h1 : (c * c') * Ring.inverse (c * c') = 1 := Ring.mul_inverse_cancel _ hu
    have h2 : c * Ring.inverse c = 1 := Ring.mul_inverse_cancel _ hcu
    have e : a * Ring.inverse c = a * c' * Ring.inverse (c * c') := by
      calc a * Ring.inverse c = a * Ring.inverse c * ((c * c') * Ring.inverse (c * c')) := by rw [h1, mul_one]
        _ = a * c' * Ring.inverse (c * c') * (c * Ring.inverse c) := by ring
        _ = a * c' * Ring.inverse (c * c') := by rw [h2, mul_one]
    rw [e]
    exact mul_inverse_mem_generatedAlgebra cc (c * c') (by rw [hspan]; exact Submodule.mul_mem_mul ha hc'𝔈)
  have hXKXg : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') ≤ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g :=
    _root_.Desingularization.FunctorialResolution.ChainConstruction.le_normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) _ _
  have htXg : c' * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := hXKXg (hdiv c' hc'E)
  have hφt : ((φ (φ.symm ⟨_, htXg⟩) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) : K) = c' * Ring.inverse c := by
    rw [RingEquiv.apply_symm_apply]
  have hA := hD k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hE hEI hDim hFF hP mc cc hspan
    hccu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu (φ.symm ⟨_, htXg⟩) (by rw [← hφ]; exact hφt)
  have hset : {y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g | _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu (y : Localization.Away g) ∈
      _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)} = {y : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g | ((φ y : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)} := by
    ext y; simp only [Set.mem_setOf_eq, hφ]
  rw [hset] at hA
  have htIS : ∀ M : Subalgebra A K, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g ≤ M → ∀ 𝔓 : Ideal M, IS.map (algebraMap A M) ≤ 𝔓 →
      ∃ h : c' * Ring.inverse c ∈ M, (⟨_, h⟩ : M) ∈ 𝔓 := by
    intro M hM 𝔓 h𝔓
    refine Submodule.mul_induction_on (C := fun a => ∃ h : a * Ring.inverse c ∈ M, (⟨_, h⟩ : M) ∈ 𝔓) hc'𝔈 ?_ ?_
    · intro a₁ ha₁ b₁ hb₁
      obtain ⟨i, hi, rfl⟩ := hb₁
      have h1 : a₁ * Ring.inverse c ∈ M := hM (hXKXg (hdiv a₁ ha₁))
      have e0 : a₁ * (Algebra.linearMap A K i) * Ring.inverse c = a₁ * Ring.inverse c * algebraMap A K i := by
        rw [Algebra.linearMap_apply]; ring
      have h2 : a₁ * (Algebra.linearMap A K i) * Ring.inverse c ∈ M := by
        rw [e0]; exact mul_mem h1 (M.algebraMap_mem i)
      refine ⟨h2, ?_⟩
      have e : (⟨_, h2⟩ : M) = ⟨_, h1⟩ * algebraMap A M i := Subtype.ext e0
      rw [e]
      exact Ideal.mul_mem_left _ _ (h𝔓 (Ideal.mem_map_of_mem _ hi))
    · intro a b ha hb
      refine ha.elim fun h1 h1' => hb.elim fun h2 h2' => ?_
      have h3 : (a + b) * Ring.inverse c ∈ M := by
        rw [add_mul]; exact add_mem h1 h2
      refine ⟨h3, ?_⟩
      have e : (⟨_, h3⟩ : M) = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext (add_mul a b _)
      rw [e]
      exact add_mem h1' h2'
  exact jet_valuation_step_of_regular IS (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.normalizedBlowup_integrallyClosed _ _ _)
    (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g))
    (fun z hz => ((_root_.Desingularization.FunctorialResolution.ChainConstruction.mem_valuationBoundedSet_iff S Ach J d _ z).1 hz).1) (_root_.Desingularization.FunctorialResolution.ChainConstruction.span_valuationBoundedSet_subset S Ach J d _ _ subset_rfl) φ _ _ hφt hA htIS
    x hx (hunit _ hxnz) j hj (hunit _ hjnz) Pp (hPp := hPpI) hIS

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.JetValuationStep

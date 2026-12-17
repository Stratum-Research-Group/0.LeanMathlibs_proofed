import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBoundGluing
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescent
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentAfterLocalization
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.PointExtension
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.RegularDescent
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.JetOverlaps
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma isIntegralOverSubmodule_ofIdeal_mul {I : Ideal A} {N : Submodule A K} {a : A} (ha : a ∈ I) {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I * N) (algebraMap A K a * x) := by
  obtain ⟨n, c, hc, h⟩ := hx
  have haI : algebraMap A K a ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) I := Submodule.mem_map_of_mem (f := Algebra.linearMap A K) ha
  refine ⟨n, fun i => algebraMap A K a ^ i * c i, fun i => ?_, ?_⟩
  · rw [mul_pow]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ haI i) (hc i)
  · have key : ∀ i ∈ Finset.range (n + 1), algebraMap A K a ^ (i + 1) * c (i + 1) * (algebraMap A K a * x) ^ (n - i)
        = algebraMap A K a ^ (n + 1) * (c (i + 1) * x ^ (n - i)) := by
      intro i hi
      have hi' : n + 1 = i + 1 + (n - i) := by have := Finset.mem_range.1 hi; omega
      rw [mul_pow, hi', pow_add]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, h, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.norm_lt_one_of_mem_centre_ideal {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
    {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {𝔈 : Submodule A K} {IS : Ideal A}
    (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {κ : Type u} [Field κ] [Algebra k κ] {P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)} {t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} (hG : S.IsGoodPoint P t)
    {X : Subalgebra A K} {P₀ : X →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ} (hO : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀) {a : A} (ha : a ∈ IS) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (algebraMap A X a)) < 1 := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  have hM : ∀ ν x, x ∈ Q.piece ν ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2) x := fun ν x => Set.ext_iff.1 (hR.2 ν) x
  have hν : ((n + 1, 0) + (0, n' + 1) : ℕ × ℕ) = (n + 1, n' + 1) := by simp
  have h12' := Q.mul_mem_piece _ _ _ _ h₁ h₂
  have h12 : m₁ * m₂ ∈ Q.piece (n + 1, n' + 1) := hν ▸ h12'
  have hy : algebraMap A K a * (m₁ * m₂) ∈ Q.piece (n, n' + 1 + 1) := by
    have h12i := (hM _ _).1 h12
    refine (hM _ _).2 ?_
    simp only at h12i ⊢
    have := isIntegralOverSubmodule_ofIdeal_mul (I := IS) ha h12i
    have e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS * (𝔈 ^ (n + 1 + (n' + 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (n' + 1)) =
        𝔈 ^ (n + (n' + 1 + 1)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS ^ (n' + 1 + 1) := by
      ring
    rwa [e] at this
  have hT := hG.2.1 n (n' + 1) _ hy
  have e1 : Q.generator (Q.piece_step n (n' + 1) hy) = algebraMap A Q.bigradedAlgebra a * (Q.generator h₁ * Q.generator h₂) := by
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_mul Q h₁ h₂, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_smul Q a h12']
    exact _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.homogeneousElement_congr Q hν.symm (Algebra.smul_def a (m₁ * m₂)).symm _ _
  rw [e1, map_mul] at hT
  have hu1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P.eval (Q.generator h₁) * P.eval (Q.generator h₂)) = 1 := _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.1 hu
  have hPa : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P.eval (algebraMap A Q.bigradedAlgebra a)) < 1 := by
    have h := congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm hT
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, map_mul, hu1, mul_one] at h
    rw [h]
    calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P.eval (Q.generator hy)) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t * 1 := mul_le_mul_of_nonneg_left (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hG.2.2.2.2
  have hu2 : IsUnit (P.eval (Q.generator h₂)) := isUnit_of_mul_isUnit_right hu
  have hs : a • m₂ ∈ Q.piece (0, n' + 1) := Submodule.smul_mem _ a h₂
  have hrep := hO.1 (algebraMap A X a) (0, n' + 1) (a • m₂) m₂ hs h₂
    (by rw [Algebra.smul_def]; rfl) hu2.ne_zero
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_smul Q a h₂, map_mul] at hrep
  have : P₀ (algebraMap A X a) = P.eval (algebraMap A Q.bigradedAlgebra a) := (hu2.mul_left_inj).1 hrep.symm
  rw [this]; exact hPa

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.point_localization : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcPointExtendsToLocalization.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP
    mc cc hspan hcu mn nnG hN hX i l κ _ _ hκ P t P₀ hG hO x hx hxn hPx
  have : IsArtinianRing K := hR.1
  exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_point_extension_to_localization P P₀ hO hx (IsArtinianRing.isUnit_of_mem_nonZeroDivisors hxn) hPx

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_valuation_localization_of_regular_descent (hD : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescendsToLocalizedCharts.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizes.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP
    mc cc hspan hcu mn nnG hN hX i l x hx hxn f hf
  have : IsArtinianRing K := hR.1
  have hxu : IsUnit x := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hxn
  have hfx : f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x := hf.1
  have hn₀' := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_pow_mul_mem_of_mem_localization hx hxu hfx
  refine hn₀'.elim fun n₀ hn₀ => ?_
  let T : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) :=
    {t | (t : K) ∈ nonZeroDivisors K ∧ ∃ N : ℕ, x ^ N * f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) t)}
  have key : ∀ 𝔪 : Ideal (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l), 𝔪.IsMaximal →
      IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)) ≤ 𝔪 → ∃ t ∈ T, t ∉ 𝔪 := by
    intro 𝔪 h𝔪 hIS
    obtain ⟨c, c', hc, hc', hc𝔈, hc'𝔈, hu, ρ, hXX, g, hg, hgn, t, ht, t', hrest⟩ := hX i l 𝔪 h𝔪.isPrime hIS
    obtain ⟨ht𝔪, htnz, ht'nz, hrest'⟩ := hrest
    have hXg : t' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g ∧
        _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) t = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) t' := hrest'
    obtain ⟨ht'Xg, heq⟩ := hXg
    refine ⟨⟨t, ht⟩, ⟨htnz, ?_⟩, ht𝔪⟩
    have ht'u : IsUnit t' := IsArtinianRing.isUnit_of_mem_nonZeroDivisors ht'nz
    have hxloc : x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) t' := heq ▸ _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem hx
    obtain ⟨kk, hkk⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_pow_mul_mem_of_mem_localization ht'Xg ht'u hxloc
    have hyXg : t' * (t' ^ kk * x) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := Subalgebra.mul_mem _ ht'Xg hkk
    have hx''u : IsUnit (t' ^ kk * x) := (ht'u.pow kk).mul hxu
    have hyu : IsUnit (t' * (t' ^ kk * x)) := ht'u.mul hx''u
    have hinvt' : Ring.inverse t' = (t' ^ kk * x) * Ring.inverse (t' * (t' ^ kk * x)) := by
      rw [Ring.mul_inverse_rev t' (t' ^ kk * x), Ring.mul_inverse_cancel_left _ _ hx''u]
    have hL1 : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) t' ≤
        _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) (t' * (t' ^ kk * x)) :=
      _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_le (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization _ _)
        (by rw [hinvt']; exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem hkk) (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _))
    have hinvx : Ring.inverse x = t' ^ (kk + 1) * Ring.inverse (t' * (t' ^ kk * x)) := by
      rw [show t' * (t' ^ kk * x) = t' ^ (kk + 1) * x by ring, Ring.mul_inverse_rev (t' ^ (kk + 1)) x,
        mul_left_comm (t' ^ (kk + 1)) (Ring.inverse x), Ring.mul_inverse_cancel _ (ht'u.pow _), mul_one]
    have hL2 : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x ≤
        _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) (t' * (t' ^ kk * x)) :=
      _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_le ((_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization _ t).trans ((le_of_eq heq).trans hL1)) (by
        rw [hinvx]
        exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem ht'Xg) _)
          (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _))
    have hfy := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationSet_mono S Ach J d hL2 hf
    rw [(hD k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP mc cc hspan hcu
      c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn _ hyXg hyu.mem_nonZeroDivisors).1] at hfy
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.exists_pow_mul_mem_span _ hyXg hyu _ hfy
    have hyM := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationSet_mono S Ach J d (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization _ t')
      (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_boundedValuationSet_of_mem_span S Ach J d hM)
    refine ⟨M, ?_⟩
    rw [heq]
    have eq1 : x ^ M * f = Ring.inverse t' ^ (M * (kk + 1)) * ((t' * (t' ^ kk * x)) ^ M * f) := by
      rw [show (t' * (t' ^ kk * x)) ^ M = t' ^ (M * (kk + 1)) * x ^ M by ring, ← mul_assoc, ← mul_assoc, ← mul_pow,
        Ring.inverse_mul_cancel _ ht'u, one_pow, one_mul]
    rw [eq1]
    exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mul_mem_boundedValuationSet S Ach J d (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _) _) hyM
  have hunit : Ideal.span (T ∪ algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) '' (IS : Set A)) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    have hIS : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)) ≤ 𝔪 :=
      Ideal.map_le_iff_le_comap.2 fun a ha => hle (Ideal.subset_span (Or.inr ⟨a, ha, rfl⟩))
    obtain ⟨t, htT, ht𝔪⟩ := key 𝔪 h𝔪 hIS
    exact ht𝔪 (hle (Ideal.subset_span (Or.inl htT)))
  have h1 : (1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∈
      Ideal.span (T ∪ algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) '' (IS : Set A)) := by
    rw [hunit]; trivial
  obtain ⟨rr, cf, gg, hsum⟩ := Submodule.mem_span_set'.1 h1
  have hNex : ∀ j, ∃ N : ℕ, (gg j : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∈ T →
      x ^ N * f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (gg j : K)) := fun j => by
    by_cases h : (gg j : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∈ T
    · obtain ⟨N, hN'⟩ := h.2; exact ⟨N, fun _ => hN'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Nf hNf using hNex
  obtain ⟨N, hNdef⟩ : ∃ N, N = n₀ + ∑ j, Nf j := ⟨_, rfl⟩
  have hmemX : x ^ N * f ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := by
    rw [show N = (N - n₀) + n₀ by omega, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx _) hn₀
  have hJV : (⟨x ^ N * f, hmemX⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) := by
    intro κ _ _ hκ P t P₀ hG hO i₀ y hy
    have hex : ∃ j, (gg j : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∈ T ∧ IsUnit (P₀ (gg j)) := by
      by_contra hno
      push_neg at hno
      have hlt : ∀ j, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (cf j • (gg j : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) < 1 := by
        intro j
        rw [smul_eq_mul, map_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
        have hgj : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (gg j)) < 1 := by
          rcases (gg j).2 with hT | ⟨a, ha, hea⟩
          · exact lt_of_le_of_ne (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _) fun h1 => hno j hT (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.2 h1)
          · rw [← hea]; exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.norm_lt_one_of_mem_centre_ideal hR.2.2.1 hG hO ha
        calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (cf j)) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (gg j)) ≤ 1 * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (gg j)) :=
              mul_le_mul_of_nonneg_right (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hgj
      have hs : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ (∑ j, cf j • (gg j : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) < 1 := by
        rw [map_sum]
        exact Finset.sum_induction _ (fun z => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm z < 1)
          (fun a b ha hb => lt_of_le_of_lt (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max a b) (max_lt ha hb)) (by rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; norm_num)
          (fun j _ => hlt j)
      rw [hsum, map_one, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_one] at hs
      exact lt_irrefl _ hs
    obtain ⟨j, hjT, hju⟩ := hex
    obtain ⟨P₁, hP₁, hO₁⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_point_extension_to_localization P P₀ hO (gg j : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l).2
      (IsArtinianRing.isUnit_of_mem_nonZeroDivisors hjT.1) hju
    have hle : Nf j ≤ N := by
      have := Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hNj : x ^ N * f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (gg j : K)) := by
      rw [show N = (N - Nf j) + Nf j by omega, pow_add, mul_assoc]
      exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mul_mem_boundedValuationSet S Ach J d (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem hx) _)
        (hNf j hjT)
    obtain ⟨hmem', H⟩ := hNj
    have hb := H κ hκ P t P₁ hG hO₁ i₀ y hy
    rw [← hP₁ ⟨x ^ N * f, hmemX⟩]
    exact hb
  show f ∈ Submodule.span _ _
  have hfe : f = Ring.inverse x ^ N * (x ^ N * f) := by
    rw [← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hxu, one_pow, one_mul]
  have hsm : Ring.inverse x ^ N * (x ^ N * f) =
      (⟨Ring.inverse x ^ N, Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization _ _) _⟩ :
        _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) • (x ^ N * f) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [hfe, hsm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hJV, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_valuation_localization_overlap (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizes.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizesOnOverlaps.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP
    mc cc hspan hcu mn nnG hN hX i l x hx hxn f hf
  exact hL k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP mc cc hspan hcu
    mn nnG hN hX i l x hx hxn ⟨f.2, hf⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_overlap_of_localization (hO : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartOverlapIsLocalization.{u}) (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizes.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSpansAgreeOnOverlaps.{u} :=
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.bounded_valuation_spans_agree_of_overlap hO (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_valuation_localization_overlap hL)

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_overlap_of_regular_descent (hO : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartOverlapIsLocalization.{u}) (hD : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescendsToLocalizedCharts.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSpansAgreeOnOverlaps.{u} :=
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_overlap_of_localization hO (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_valuation_localization_of_regular_descent hD)

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.JetOverlaps

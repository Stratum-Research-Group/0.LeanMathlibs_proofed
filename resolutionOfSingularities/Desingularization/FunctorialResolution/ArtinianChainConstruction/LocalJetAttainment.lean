import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.ReductionModuloPowers
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalJetAttainment
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.isIntegralOverSubmodule_mul {I : Ideal A} {N : Submodule A K} {a : A} (ha : a ∈ I) {x : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x) :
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

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.norm_lt_one_of_mem_centre {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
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
    have := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.isIntegralOverSubmodule_mul (I := IS) ha h12i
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

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.local_jet_attainment_of_point_localization (hE : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcPointExtendsToLocalization.{u}) (hH : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebraAttainsBound.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBoundLocally.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hD hU1 hU2 hDim hFF hP
    mc cc hspan hcu mn nnG hN hX i l κ _ _ hκ P t P₀ hG hO
  let _ : IsLocalRing (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := _root_.Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.isLocalRing_integers
  set 𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) := Ideal.comap P₀ (IsLocalRing.maximalIdeal (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) with h𝔓
  have hIS : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)) ≤ 𝔓 := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, h𝔓, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one]
    exact (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.norm_lt_one_of_mem_centre hD.2.2.1 hG hO ha).ne
  obtain ⟨c, c', hc, hc', hc𝔈, hc'𝔈, hu, ρ, hXX, g, hg, hgn, x, hx, t', hxP, hxn, ht'n, hrest⟩ :=
    hX i l 𝔓 (Ideal.comap_isPrime _ _) hIS
  obtain ⟨ht'X, hloc⟩ := hrest
  have hxu : IsUnit (P₀ ⟨x, hx⟩) := by
    have : P₀ ⟨x, hx⟩ ∉ IsLocalRing.maximalIdeal (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) := fun h' => hxP (by rw [h𝔓, Ideal.mem_comap]; exact h')
    exact IsLocalRing.notMem_maximalIdeal.1 this
  obtain ⟨P₁, hag, hO₁⟩ := hE k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hD hU1 hU2 hDim hFF hP
    mc cc hspan hcu mn nnG hN hX i l κ hκ P t P₀ hG hO x hx hxn hxu
  have hle : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x := by
    intro z hz
    show z ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x
    rw [hloc]; exact Algebra.subset_adjoin (Set.mem_union_left _ hz)
  set P₂ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := P₁.comp (Subalgebra.inclusion hle).toRingHom with hP₂
  have hO₂ : _root_.Desingularization.FunctorialResolution.PointLiesOver P P₂ :=
    ⟨fun z ν xa xb ha hb hz hPb => hO₁.1 (Subalgebra.inclusion hle z) ν xa xb ha hb hz hPb,
      fun z => hO₁.2 (Subalgebra.inclusion hle z)⟩
  obtain ⟨i₀, y, hy, h, hJ, hval⟩ := hH k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hD hU1 hU2
    hDim hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn κ hκ P t P₂ hG hO₂
  have hxK : IsUnit x := haveI : IsArtinianRing K := hD.1; IsArtinianRing.isUnit_of_mem_nonZeroDivisors hxn
  have hhL : (h : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x := hle h.2
  obtain ⟨b, hb, N, hbN⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.exists_eq_mul_inverse_pow (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) hx hxK hhL
  have hNb : x ^ N * (h : K) = b := by
    rw [hbN, mul_comm b, ← mul_assoc, _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.pow_mul_inverse_pow hxK N, one_mul]
  have hN' : x ^ N * (h : K) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := hNb ▸ hb
  refine ⟨x, hx, hxn, hxu, h, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationSet_mono S Ach J d hle hJ, N, hN', i₀, y, hy, ?_⟩
  have e1 : P₀ ⟨x ^ N * (h : K), hN'⟩ = P₀ ⟨x, hx⟩ ^ N * P₂ h := by
    rw [← hag ⟨x ^ N * (h : K), hN'⟩, ← hag ⟨x, hx⟩, hP₂, RingHom.comp_apply, ← map_pow, ← map_mul]
    congr 1
  rw [e1, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.1 (hxu.pow N), one_mul]
  exact hval

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalJetAttainment

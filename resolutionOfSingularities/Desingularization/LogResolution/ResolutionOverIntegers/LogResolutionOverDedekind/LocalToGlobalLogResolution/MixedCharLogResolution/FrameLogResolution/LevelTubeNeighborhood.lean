import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTail
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereTopology
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormLevelNeighborhood

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction (pullback_apply_subset exists_isNormalAffineChart_mem_spec_subset le_of_mem_spec)

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_nonunit_mul_of_spanIn_ssubset {R : Subalgebra k K} {S : Set K} {g : K} (hsub : spanIn R S ⊆ spanIn R {g})
    (hne : spanIn R S ≠ spanIn R {g}) : ∀ f ∈ spanIn R S, ∃ c ∈ R, ¬ IsUnitIn R c ∧ f = c * g := by
  intro f hf
  have h1 := hsub hf
  unfold spanIn at h1
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, c.2, ?_, by rw [← hc, Subalgebra.smul_def, smul_eq_mul]⟩
  intro hu
  apply hne
  have hg : g ∈ (Submodule.span R S : Submodule R K) := by
    have h2 := Submodule.smul_mem (Submodule.span R S) (⟨(c : K)⁻¹, hu.2.2⟩ : R) hf
    rw [← hc, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ hu.2.1] at h2
    exact h2
  refine Set.Subset.antisymm hsub ?_
  intro x hx
  exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)) hx

theorem pullback_mono {X : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R, I R ⊆ J R) (R : Subalgebra k K) :
    pullback X I R ⊆ pullback X J R := by
  intro x hx
  unfold pullback spanIn at *
  refine Submodule.span_mono ?_ hx
  rintro f ⟨R₀, h₀, hd, hf⟩
  exact ⟨R₀, h₀, hd, h R₀ hf⟩

theorem subset_idealAdd_right (I J : IdealSheaf k K) (R : Subalgebra k K) : J R ⊆ idealAdd I J R :=
  fun _ hf => Submodule.subset_span (Or.inr hf)

variable [FaithfulSMul k K]

theorem idealNorm_isGreatest_on_pullback (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J)
    {W : PointSpace k K} (hW : F.IsBlowupModel W) {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ W) (hc : w.IsCentredAt R) :
    (∃ g ∈ pullback F.X J R, idealNorm F.X J w = w.v g) ∧ ∀ f ∈ pullback F.X J R, w.v f ≤ idealNorm F.X J w := by
  have hWv := (hM.var hW).1
  have hOver : LiesOver W F.X := (hM.var hW).2.2.1.1
  have hQ : F.IsAdmissibleIdeal W (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F W W J hW (NormSphereGermAxioms.isOpenSubspace_self hWv) hJ
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec_subset hWv hR
  obtain ⟨S, hSf, hSA, ⟨f₀, hf₀S, -⟩, hS⟩ := hQ.1 A hA hAW
  have hSR : S ⊆ R := fun x hx => le_of_mem_spec hRA (hSA hx)
  have hnorm := hP.norm (J := pullback F.X J) hWv hR hc hSf ⟨f₀, hf₀S⟩ hSR (hS R hRA)
  rw [hP.norm_pull F.var hWv hOver hJ.1 ⟨R, hR, hc⟩] at hnorm
  obtain ⟨⟨g, hgS, hg⟩, hle⟩ := hnorm
  refine ⟨⟨g, ?_, hg⟩, hle⟩
  rw [hS R hRA]
  exact Submodule.subset_span hgS

theorem idealNorm_idealAdd_idealPow_mul (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {a b : IdealSheaf k K} (ha : F.IsAdmissibleIdeal F.X a)
    (hb : F.IsAdmissibleIdeal F.X b) (r n : ℕ) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) :
    F.IsAdmissibleIdeal F.X (idealMul (idealPow b r) (idealPow F.π n)) ∧
    F.IsAdmissibleIdeal F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) ∧
    idealNorm F.X (idealMul (idealPow b r) (idealPow F.π n)) w = idealNorm F.X b w ^ r * Real.exp (-1) ^ n ∧
    idealNorm F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) w =
      max (idealNorm F.X a w ^ r) (idealNorm F.X b w ^ r * Real.exp (-1) ^ n) ∧
    0 ≤ idealNorm F.X a w := by
  have hw' : w ∈ F.tube F.X ∧ idealNorm F.X F.π w = Real.exp (-1) := hw
  have ht : w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ F.X, w.IsCentredAt R := hw'.1
  have hc : ∃ R ∈ F.X, w.IsCentredAt R := ht.2.2
  have hXm := (hM.self F).1
  have hXo := NormSphereGermAxioms.isOpenSubspace_self F.var
  have hπ := (hM.self F).2
  have har := (hM.qops hXm hXo ha ha).2.2.1 r
  have hbr := (hM.qops hXm hXo hb hb).2.2.1 r
  have hπn := (hM.qops hXm hXo hπ hπ).2.2.1 n
  have hMi := (hM.qops hXm hXo hbr hπn).1
  have hLi := (hM.qops hXm hXo har hMi).2.1
  have nb := hP.norm_ops F.var hbr.1 hπn.1 hc
  have na := hP.norm_ops F.var ha.1 ha.1 hc
  have nb' := hP.norm_ops F.var hb.1 hb.1 hc
  have nπ := hP.norm_ops F.var hπ.1 hπ.1 hc
  have nl := hP.norm_ops F.var har.1 hMi.1 hc
  have hM1 : idealNorm F.X (idealMul (idealPow b r) (idealPow F.π n)) w = idealNorm F.X b w ^ r * Real.exp (-1) ^ n := by
    rw [nb.1, nb'.2.2.1 r, nπ.2.2.1 n, hw'.2]
  refine ⟨hMi, hLi, hM1, ?_, na.2.2.2.2.1⟩
  rw [nl.2.1, na.2.2.1 r, hM1]

theorem exp_neg_div_mul_pow (r n : ℕ) (hr : 0 < r) (y : ℝ) :
    (Real.exp (-((n : ℝ) / r)) * y) ^ r = y ^ r * Real.exp (-1) ^ n := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm]
  congr 2
  field_simp

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormLevelNeighborhood

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormLevelNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction (pullback_apply_subset)

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem level_open_tube_neighborhood : LevelOpenTubeNeighborhood.{u} p := by
  intro K _ _ _ F hF a b ha hb W V hW hV r n n₃ hr hn hprin hnear
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hb0 : ∀ w ∈ F.normSphere, 0 < idealNorm F.X b w := fun w hw => NormSphereGermAxioms.idealNorm_pos hM F hb ⟨w, hw⟩
  have key : ∀ w ∈ F.normSphere, ∀ R ∈ W, w.IsCentredAt R →
      pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R =
        pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R →
      idealNorm F.X a w ≤ Real.exp (-((n : ℝ) / r)) * idealNorm F.X b w := by
    intro w hw R hR hc heq
    obtain ⟨hMi, hLi, hMn, hLn, ha0⟩ := idealNorm_idealAdd_idealPow_mul hP hM F ha hb r n hw
    obtain ⟨⟨g, hg, hgv⟩, -⟩ := idealNorm_isGreatest_on_pullback hP hM F hLi hW hR hc
    obtain ⟨-, hle⟩ := idealNorm_isGreatest_on_pullback hP hM F hMi hW hR hc
    have h1 := hle g (by rw [← heq]; exact hg)
    rw [← hgv, hLn, hMn] at h1
    have h2 : idealNorm F.X a w ^ r ≤ (Real.exp (-((n : ℝ) / r)) * idealNorm F.X b w) ^ r := by
      rw [exp_neg_div_mul_pow r n hr]; exact le_trans (le_max_left _ _) h1
    exact (pow_le_pow_iff_left₀ ha0 (mul_pos (Real.exp_pos _) (hb0 w hw)).le hr.ne').mp h2
  have key2 : ∀ w ∈ F.normSphere, ∀ R ∈ V, w.IsCentredAt R →
      idealNorm F.X a w < Real.exp (-((n : ℝ) / r)) * idealNorm F.X b w →
      pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R =
        pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R := by
    intro w hw R hRV hc hlt
    by_contra hne
    have hR := hV.1 hRV
    obtain ⟨g, hg⟩ := hprin R hRV
    obtain ⟨hMi, hLi, hMn, hLn, ha0⟩ := idealNorm_idealAdd_idealPow_mul hP hM F ha hb r n hw
    have hbw := hb0 w hw
    have hlt' : idealNorm F.X a w ^ r < idealNorm F.X b w ^ r * Real.exp (-1) ^ n := by
      rw [← exp_neg_div_mul_pow r n hr]; exact pow_lt_pow_left₀ hlt ha0 hr.ne'
    have hB : 0 < idealNorm F.X b w ^ r * Real.exp (-1) ^ n := mul_pos (pow_pos hbw r) (pow_pos (Real.exp_pos _) n)
    rw [max_eq_right hlt'.le] at hLn
    obtain ⟨⟨g₁, hg₁, hg₁v⟩, -⟩ := idealNorm_isGreatest_on_pullback hP hM F hMi hW hR hc
    obtain ⟨-, hleL⟩ := idealNorm_isGreatest_on_pullback hP hM F hLi hW hR hc
    have hsub : pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R ⊆ spanIn R {g} := by
      rw [← hg]; exact pullback_mono (subset_idealAdd_right _ _) R
    have hne' : pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R ≠ spanIn R {g} := fun h => hne (hg.trans h.symm)
    obtain ⟨c, hcR, hcu, hfc⟩ := exists_nonunit_mul_of_spanIn_ssubset hsub hne' g₁ hg₁
    have hgmem : g ∈ pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R := by
      rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
    have hgR : g ∈ R := pullback_apply_subset F.var hLi.1 R hgmem
    have hgv := hleL g hgmem
    have hvc : w.v c < 1 := ((hc.2 c hcR).2).2 hcu
    have hmul : w.v g₁ = w.v c * w.v g := by rw [hfc]; exact w.mul c (hc.1 hcR) g (hc.1 hgR)
    rw [hLn] at hgv
    rw [hMn] at hg₁v
    nlinarith [w.nonneg c, w.nonneg g]
  have hx3 : Real.exp (-((n₃ : ℝ) / r)) < Real.exp (-((n : ℝ) / r)) := by
    have h0 : (0 : ℝ) < r := by exact_mod_cast hr
    have h1 : (n : ℝ) < n₃ := by exact_mod_cast hn
    exact Real.exp_lt_exp.mpr (neg_lt_neg ((div_lt_div_iff_of_pos_right h0).mpr h1))
  constructor
  · unfold IsTubeNeighborhood at hnear ⊢
    obtain ⟨-, O₁, hO₁, hCO₁, hO₁L⟩ := hnear
    letI := F.topology
    refine ⟨fun w hw => hw.1, O₁ ∩ {w | idealNorm F.X a w < Real.exp (-((n : ℝ) / r)) * idealNorm F.X b w}, ?_, ?_, ?_⟩
    · exact hO₁.inter (isOpen_lt (NormSphereGermAxioms.continuous_idealNorm F ha.1 (NormSphereGermAxioms.isCosupportedIn_boundaryIdeal_of_pullback F ha.2.2))
        (continuous_const.mul (NormSphereGermAxioms.continuous_idealNorm F hb.1 (NormSphereGermAxioms.isCosupportedIn_boundaryIdeal_of_pullback F hb.2.2))))
    · intro w hw
      have hw' : w ∈ F.normSphere ∧ idealNorm F.X a w ≤ Real.exp (-((n₃ : ℝ) / r)) * idealNorm F.X b w := hw
      have hbw := hb0 w hw'.1
      have hin : w ∈ sublevelSet F a b (Real.exp (-((n : ℝ) / r))) :=
        show w ∈ F.normSphere ∧ _ from ⟨hw'.1, hw'.2.trans (mul_le_mul_of_nonneg_right hx3.le hbw.le)⟩
      exact ⟨hCO₁ hin, show _ < _ from lt_of_le_of_lt hw'.2 (mul_lt_mul_of_pos_right hx3 hbw)⟩
    · rintro w ⟨⟨hwO, hwlt⟩, hwL⟩
      have hwt : w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ V, w.IsCentredAt R := hO₁L ⟨hwO, hwL⟩
      obtain ⟨h1, h2, R, hRV, hc⟩ := hwt
      exact show w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ levelOpen F V a b r n, w.IsCentredAt R from
        ⟨h1, h2, R, show R ∈ V ∧ _ from ⟨hRV, key2 w hwL R hRV hc hwlt⟩, hc⟩
  · rintro w ⟨hwt, hwL⟩
    have hwt' : w.R ∈ F.X ∧ (1 : K) ∈ F.π w.R ∧ ∃ R ∈ levelOpen F V a b r n, w.IsCentredAt R := hwt
    obtain ⟨-, -, R, hR, hc⟩ := hwt'
    have hR' : R ∈ V ∧ pullback F.X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow F.π n))) R =
        pullback F.X (idealMul (idealPow b r) (idealPow F.π n)) R := hR
    exact show w ∈ F.normSphere ∧ _ from ⟨hwL, key w hwL R (hV.1 hR'.1) hc hR'.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

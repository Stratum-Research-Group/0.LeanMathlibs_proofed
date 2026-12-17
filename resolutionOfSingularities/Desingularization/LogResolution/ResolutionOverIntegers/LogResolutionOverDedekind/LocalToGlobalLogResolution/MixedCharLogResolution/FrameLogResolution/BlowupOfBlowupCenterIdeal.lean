import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupCenterIdealConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

theorem div_mem_of_mem_spanIn_singleton {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {x s : K}
    (hx : x ∈ spanIn R {s}) (hs : s ≠ 0) : x / s ∈ R := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
  rw [← hr]; show (r : K) * s / s ∈ R
  rw [mul_div_cancel_right₀ _ hs]; exact r.2

theorem isUnitIn_div_of_div_mem {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K}
    (ha : a / b ∈ R) (hb : b / a ∈ R) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : IsUnitIn R (a / b) :=
  ⟨ha, div_ne_zero ha0 hb0, by rw [inv_div]; exact hb⟩

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem spanIn_conductor_and_generators_principal {S T R'' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.closure) (hT : T ∈ h.FH.X)
    (hTS : Dominates T S) (hR : IsLocalSubalgebra R'') (hDominatesMid : Dominates R'' T)
    (hpr : IsPrincipalAt (pullback h.closure conductor) R'' ∧ IsPrincipalAt (pullback h.FH.X h.FH.π) R'') :
    (∃ c, spanIn R'' (conductor S) = spanIn R'' {c}) ∧ ∃ a, spanIn R'' (pullbackBoundaryGenerators h S) = spanIn R'' {a} := by
  have hRS := NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_trans hTS hDominatesMid
  obtain ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ := hpr
  refine ⟨⟨c, ?_⟩, ⟨a, ?_⟩⟩
  · rw [← hc]
    show spanIn R'' (conductor S) = spanIn R'' {f | ∃ R ∈ h.closure, Dominates R'' R ∧ f ∈ conductor R}
    congr 1; ext f; constructor
    · intro hf; exact ⟨S, hS, hRS, hf⟩
    · rintro ⟨R, hR', hd, hf⟩; rwa [eq_of_mem_closure_of_dominates h hR' hS hR hd hRS] at hf
  · rw [← ha, (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms.{u} p).pull_at h.FH.var hT hR hDominatesMid, boundaryIdeal_componentFrame_eq_spanIn h hT]
    have hG : pullbackBoundaryGenerators h T = pullbackBoundaryGenerators h S :=
      subset_antisymm (pullbackBoundaryGenerators_subset_of_dominates h hS (isLocalSubalgebra_and_isNormal_of_mem_space h hT).1 hTS) (pullbackBoundaryGenerators_mono h hTS.1)
    rw [hG]; apply subset_antisymm
    · exact spanIn_subset_spanIn_of_subset (fun x hx => NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx))
    · exact spanIn_subset_spanIn_of_subset (NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hDominatesMid.1)

end
section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem blowup_blowupCenterIdeal_subset_normalizedBlowup {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hMM : IsCoherentIdeal h.FH.X MM) (hbl : blowup h.FH.X MM = normalizedBlowup h.FH.X j0)
    (hpr : ∀ S ∈ normalizedBlowup h.FH.X j0, IsPrincipalAt (pullback h.closure conductor) S ∧ IsPrincipalAt (pullback h.FH.X h.FH.π) S) :
    blowup h.closure (h.blowupCenterIdeal MM) ⊆ normalizedBlowup h.FH.X j0 := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  rintro R' ⟨S, hS, j, hj, hj0, hR'C, hdS⟩
  obtain ⟨A, hA, hAW, hAO, hSA⟩ := (mem_closure_iff h).1 hS
  obtain ⟨hB0c, -⟩ := isNormalAffineChart_normalization_residueSubalgebra h hA hAW hAO
  obtain ⟨G, -, hGS, -, hMG⟩ := hMM _ hB0c (spec_normalization_residueSubalgebra_subset h hA hAW hAO)
  have hR'loc : IsLocalSubalgebra R' := (hb.spec_iff.1 hR'C).1
  have hCR := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR'C
  have hNC : normalization S ≤ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((S : Set h.KH) ∪ (fun f => f / j) '' h.blowupCenterIdeal MM S) :=
    fun y hy => by
      have : y = (y * j) / j := by field_simp
      rw [this]; exact Algebra.subset_adjoin (Or.inr ⟨y * j, mul_mem_blowupCenterIdeal_of_mem_normalization h hy hj, rfl⟩)
  have hNR := hNC.trans hCR
  have hB0R : normalization (residueSubalgebra h.O h.ρ A) ≤ R' := (NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA)).trans hNR
  obtain ⟨T, ⟨hSubsetResidueSubalgebra, hdT⟩, -⟩ := hb.centre hR'loc hB0R
  have hT : T ∈ h.FH.X := spec_normalization_residueSubalgebra_subset h hA hAW hAO hSubsetResidueSubalgebra
  have hST : S ≤ T := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hSA).2
    ((NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _).trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSubsetResidueSubalgebra)) ((NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _).trans hNR) hdT
  have hTS : Dominates T S := ⟨hST, fun x hx => ⟨hST hx.1, fun hu => (hdS.2 hx).2 (NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hdT.1 hu)⟩⟩
  have hLJ := spanIn_blowupCenterIdeal_eq_spanIn_mul h hA hAW hAO hSA hGS hMG hNR hT hTS hdT.1
  have hJj : spanIn R' (h.blowupCenterIdeal MM S) = spanIn R' {j} := by
    apply subset_antisymm
    · apply spanIn_subset_spanIn_of_subset; intro x hx
      have : x = (x / j) * j := by field_simp
      rw [this]; exact NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span (hCR (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
        (NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (Set.mem_singleton j))
    · apply spanIn_subset_spanIn_of_subset; rintro _ rfl; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hj
  obtain ⟨g0, hg0G, hg0, hGg0⟩ := exists_spanIn_eq_singleton_of_spanIn_mul_mul_eq hb hR'loc hj0 (hLJ.symm.trans hJj)
  have hMT : MM T = spanIn T G := hMG T hSubsetResidueSubalgebra
  have hg0MT : g0 ∈ MM T := by rw [hMT]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg0G
  have hBR : Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((T : Set h.KH) ∪ (fun f => f / g0) '' MM T) ≤ R' :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.adjoin_union_le hdT.1 (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hMT] at hx
      exact div_mem_of_mem_spanIn_singleton (hGg0 ▸ NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hdT.1 hx) hg0)
  obtain ⟨R'', ⟨hR''B, hdR''⟩, -⟩ := hb.centre hR'loc hBR
  have hTB' : T ≤ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((T : Set h.KH) ∪ (fun f => f / g0) '' MM T) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hTR'' : T ≤ R'' := hTB'.trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR''B)
  have hR''T : Dominates R'' T :=
    ⟨hTR'', fun x hx => ⟨hTR'' hx.1, fun hu => (hdT.2 hx).2 (NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hdR''.1 hu)⟩⟩
  have hR''bl : R'' ∈ blowup h.FH.X MM := ⟨T, hT, g0, hg0MT, hg0, hR''B, hR''T⟩
  rw [hbl] at hR''bl
  have hR''loc : IsLocalSubalgebra R'' := (hb.spec_iff.1 hR''B).1
  obtain ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ := spanIn_conductor_and_generators_principal h hS hT hTS hR''loc hR''T (hpr R'' hR''bl)
  have hGR'' : spanIn R'' G = spanIn R'' {g0} := by
    apply subset_antisymm
    · apply spanIn_subset_spanIn_of_subset; intro g hg
      have hgB : g / g0 ∈ R'' := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR''B
        (Algebra.subset_adjoin (Or.inr ⟨g, by rw [hMT]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg, rfl⟩))
      have : g = (g / g0) * g0 := by field_simp
      rw [this]; exact NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span hgB (NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (Set.mem_singleton g0))
    · apply spanIn_subset_spanIn_of_subset; rintro _ rfl; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg0G
  have hP := spanIn_mul_mul_eq_singleton ha hc hGR''
  have hNR'' : normalization S ≤ R'' := (NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_le hb hST (isLocalSubalgebra_and_isNormal_of_mem_space h hT).2).trans hTR''
  have hLJ'' := spanIn_blowupCenterIdeal_eq_spanIn_mul h hA hAW hAO hSA hGS hMG hNR'' hT hTS hTR''
  have hjP : j ∈ spanIn R'' (pullbackBoundaryGenerators h S * conductor S * G) := by rw [← hLJ'']; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hj
  have hgen : a * c * g0 ≠ 0 := by
    intro h0; rw [hP, h0] at hjP
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hjP
    exact hj0 (by rw [← hr, smul_zero])
  obtain ⟨j'', hj''P, hj''0, hj''⟩ := hb.gen_of_princ hR''loc hgen hP
  have hjj'' : j / j'' ∈ R'' := div_mem_of_mem_spanIn_singleton (hj'' ▸ hjP) hj''0
  have hj''R' : j'' ∈ spanIn R' {j} := by rw [← hJj, hLJ]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hj''P
  have hj''j : j'' / j ∈ R' := div_mem_of_mem_spanIn_singleton hj''R' hj0
  have hu'' : IsUnitIn R'' (j / j'') :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.isUnitIn_of_dominates hdR'' hjj'' (isUnitIn_div_of_div_mem (hdR''.1 hjj'') hj''j hj0 hj''0)
  have hCR'' : Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((S : Set h.KH) ∪ (fun f => f / j) '' h.blowupCenterIdeal MM S) ≤ R'' :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.adjoin_union_le (hST.trans hTR'') (by
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : x / j'' ∈ R'' := div_mem_of_mem_spanIn_singleton (by rw [← hj'', ← hLJ'']; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx) hj''0
      have : x / j = x / j'' * (j / j'')⁻¹ := by field_simp
      show x / j ∈ R''
      rw [this]; exact mul_mem hx1 hu''.2.2)
  rw [NormalizedBlowupHypotheses.NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hb hR'C hCR'' hdR'']; exact hR''bl

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem normalizedBlowup_subset_blowup_blowupCenterIdeal {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hMM : IsCoherentIdeal h.FH.X MM) (hbl : blowup h.FH.X MM = normalizedBlowup h.FH.X j0)
    (hpr : ∀ S ∈ normalizedBlowup h.FH.X j0, IsPrincipalAt (pullback h.closure conductor) S ∧ IsPrincipalAt (pullback h.FH.X h.FH.π) S) :
    normalizedBlowup h.FH.X j0 ⊆ blowup h.closure (h.blowupCenterIdeal MM) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  intro R' hR'
  have hpr' := hpr R' hR'
  rw [← hbl] at hR'
  obtain ⟨T, hT, m, hm, hm0, hR'B, hdT⟩ := hR'
  have hTX := hT
  rw [h.hfr.1] at hTX
  obtain ⟨A, hA, hAW, hAO, hTB0⟩ := hTX
  change T ∈ spec (normalization (residueSubalgebra h.O h.ρ A)) at hTB0
  obtain ⟨hB0c, -⟩ := isNormalAffineChart_normalization_residueSubalgebra h hA hAW hAO
  obtain ⟨G, -, hGS, ⟨gn, hgnG, hgn0⟩, hMG⟩ := hMM _ hB0c (spec_normalization_residueSubalgebra_subset h hA hAW hAO)
  have hTloc := (isLocalSubalgebra_and_isNormal_of_mem_space h hT).1
  obtain ⟨S, ⟨hSA, hTS⟩, -⟩ := hb.centre hTloc ((NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _).trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hTB0))
  have hS : S ∈ h.closure := ⟨A, hA, hAW, hAO, hSA⟩
  have hR'loc : IsLocalSubalgebra R' := (hb.spec_iff.1 hR'B).1
  have hTR' : T ≤ R' := hdT.1
  have hMT : MM T = spanIn T G := hMG T hTB0
  have hGR' : spanIn R' G = spanIn R' {m} := by
    apply subset_antisymm
    · apply spanIn_subset_spanIn_of_subset; intro g hg
      have hgB : g / m ∈ R' := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR'B
        (Algebra.subset_adjoin (Or.inr ⟨g, by rw [hMT]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg, rfl⟩))
      have : g = (g / m) * m := by field_simp
      rw [this]; exact NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span hgB (NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (Set.mem_singleton m))
    · apply spanIn_subset_spanIn_of_subset; rintro _ rfl; rw [hMT] at hm; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hTR' hm
  obtain ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ := spanIn_conductor_and_generators_principal h hS hT hTS hR'loc hdT hpr'
  have hP := spanIn_mul_mul_eq_singleton ha hc hGR'
  have hNormLe : normalization S ≤ T := NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_le hb hTS.1 (isLocalSubalgebra_and_isNormal_of_mem_space h hT).2
  have hLJ := spanIn_blowupCenterIdeal_eq_spanIn_mul h hA hAW hAO hSA hGS hMG (hNormLe.trans hTR') hT hTS hTR'
  obtain ⟨d, hd, hd0⟩ := exists_ne_zero_mem_conductor h hA hAW hAO hSA
  obtain ⟨g0, hg0G, hg00⟩ := exists_ne_zero_mem_pullbackBoundaryGenerators h hS
  have hpd : g0 * d * gn ∈ pullbackBoundaryGenerators h S * conductor S * G :=
    ⟨_, ⟨_, hg0G, d, hd, rfl⟩, gn, hgnG, rfl⟩
  have hne : a * c * m ≠ 0 := by
    intro h0
    have h1 := NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn R' _ hpd
    rw [hP, h0] at h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact mul_ne_zero (mul_ne_zero hg00 hd0) hgn0 (by rw [← hr, smul_zero])
  obtain ⟨j, hjP, hj0, hjR'⟩ := hb.gen_of_princ hR'loc hne hP
  have hjJ : j ∈ h.blowupCenterIdeal MM S := mul_conductor_mul_subset_blowupCenterIdeal h hA hAW hAO hSA hGS hMG hjP
  have hJR' : ∀ x ∈ h.blowupCenterIdeal MM S, x / j ∈ R' := fun x hx =>
    div_mem_of_mem_spanIn_singleton (by rw [← hjR', ← hLJ]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx) hj0
  have hCR' : Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((S : Set h.KH) ∪ (fun f => f / j) '' h.blowupCenterIdeal MM S) ≤ R' :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.adjoin_union_le (hTS.1.trans hTR') (by rintro _ ⟨x, hx, rfl⟩; exact hJR' x hx)
  obtain ⟨R'', ⟨hR''C, hdR''⟩, -⟩ := hb.centre hR'loc hCR'
  have hR''loc : IsLocalSubalgebra R'' := (hb.spec_iff.1 hR''C).1
  have hNC : normalization S ≤ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((S : Set h.KH) ∪ (fun f => f / j) '' h.blowupCenterIdeal MM S) :=
    fun y hy => by
      have : y = (y * j) / j := by field_simp
      rw [this]; exact Algebra.subset_adjoin (Or.inr ⟨y * j, mul_mem_blowupCenterIdeal_of_mem_normalization h hy hjJ, rfl⟩)
  have hNR'' := hNC.trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR''C)
  have hTR'' : T ≤ R'' := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hTB0).2
    ((NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA)).trans hNR'') hTR' hdR''
  have hLJ'' := spanIn_blowupCenterIdeal_eq_spanIn_mul h hA hAW hAO hSA hGS hMG hNR'' hT hTS hTR''
  have hJj'' : spanIn R'' (h.blowupCenterIdeal MM S) = spanIn R'' {j} := by
    apply subset_antisymm
    · apply spanIn_subset_spanIn_of_subset; intro x hx
      have hxj : x / j ∈ R'' := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hR''C (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
      have : x = (x / j) * j := by field_simp
      rw [this]; exact NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span hxj (NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (Set.mem_singleton j))
    · apply spanIn_subset_spanIn_of_subset; rintro _ rfl; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hjJ
  obtain ⟨g0, hg0G, hg00, hGg0⟩ := exists_spanIn_eq_singleton_of_spanIn_mul_mul_eq hb hR''loc hj0 (hLJ''.symm.trans hJj'')
  have hmT : m ∈ spanIn T G := by rw [← hMT]; exact hm
  have hmg0 : m / g0 ∈ R'' := div_mem_of_mem_spanIn_singleton (hGg0 ▸ NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hTR'' hmT) hg00
  have hg0m : g0 / m ∈ R' := div_mem_of_mem_spanIn_singleton (hGR' ▸ NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg0G) hm0
  have hu : IsUnitIn R'' (m / g0) := NormalizedBlowupHypotheses.NormalizedBlowupProperties.isUnitIn_of_dominates hdR'' hmg0 (isUnitIn_div_of_div_mem (hdR''.1 hmg0) hg0m hm0 hg00)
  have hBR'' : Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((T : Set h.KH) ∪ (fun f => f / m) '' MM T) ≤ R'' :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.adjoin_union_le hTR'' (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hMT] at hx
      have hx1 : x / g0 ∈ R'' := div_mem_of_mem_spanIn_singleton (hGg0 ▸ NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hTR'' hx) hg00
      show x / m ∈ R''
      have : x / m = x / g0 * (m / g0)⁻¹ := by field_simp
      rw [this]; exact mul_mem hx1 hu.2.2)
  have hRR := NormalizedBlowupHypotheses.NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hb hR'B hBR'' hdR''
  refine ⟨S, hS, j, hjJ, hj0, ?_, NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_trans hTS hdT⟩
  rw [hRR]; exact hR''C

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

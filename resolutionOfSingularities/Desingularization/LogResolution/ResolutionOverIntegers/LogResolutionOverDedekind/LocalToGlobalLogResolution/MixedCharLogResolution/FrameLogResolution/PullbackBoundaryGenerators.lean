import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CompositeValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isUnitIn_mul_isIntegral_of_mem_spec (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {A S : Subalgebra k K} (hS : S ∈ spec A) {x : K} (hx : IsIntegral S x) :
    ∃ s ∈ A, IsUnitIn S s ∧ IsIntegral A (s * x) := by
  have hAS : A ≤ S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hS
  obtain ⟨P, hP, hmem, -, hloc⟩ := hb.atPrime hAS hS
  let _ : Algebra A S := (Subalgebra.inclusion hAS).toRingHom.toAlgebra
  have : IsScalarTower A S K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (R := A) (M := P.primeCompl)
    (Rₘ := S) x hx
  refine ⟨((m : A) : K), (m : A).2, ?_, ?_⟩
  · by_contra hu
    exact m.2 ((hmem m).2 hu)
  · rwa [Submonoid.smul_def, Algebra.smul_def] at hm

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem fg_residueSubalgebra {A : Subalgebra k K} (hA : A.FG) (hAO : A ≤ O) : (residueSubalgebra O ρ A).FG := by
  obtain ⟨s, hs⟩ := hA
  let s' : Set O := O.val ⁻¹' (s : Set K)
  have hfin : s'.Finite := (s.finite_toSet).preimage (Subtype.val_injective.injOn)
  have hcomap : A.comap O.val = Algebra.adjoin k s' := by
    apply Subalgebra.map_injective (f := O.val) Subtype.val_injective
    rw [Subalgebra.map_comap_eq, Subalgebra.range_val, AlgHom.map_adjoin, inf_eq_left.2 hAO]
    have : (O.val : O → K) '' s' = (s : Set K) := by
      rw [Set.image_preimage_eq_iff]
      intro x hx
      exact ⟨⟨x, hAO (hs ▸ Algebra.subset_adjoin hx)⟩, rfl⟩
    rw [← hs]
    congr 1
    exact this.symm
  have hfg : (A.comap O.val).FG := by
    rw [hcomap, Subalgebra.fg_def]
    exact ⟨s', hfin, rfl⟩
  exact hfg.map ρ

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem component_mem_modelSpace : h.O ∈ h.Wa := by
  have hO := (h.dd.1 0).2 h.O h.hO
  have hiff := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).2.2.2.2.2 h.O
  have h1 : (1 : K) ∈ h.F.π h.O := hO.2.2
  exact (hiff.2 ⟨hO.1, h1⟩).1

theorem component_mem_spec {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O) : h.O ∈ spec A := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hlO : IsLocalSubalgebra h.O := (hb.val (mem_component_or_inv_mem h)).1
  obtain ⟨c, ⟨hc, hd⟩, -⟩ := hb.centre hlO hAO
  have := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p).dom_eq (isNormalVariety_modelSpace h) (hAW hc) (component_mem_modelSpace h) hlO hd (NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_refl _)
  rwa [this] at hc

theorem isFractionField_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O) :
    IsFractionField (residueSubalgebra h.O h.ρ A) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hl := isLocalizationOf_residueSubalgebra (ρ := h.ρ) h.res le_rfl (hb.spec_iff.1 (component_mem_spec h hAW hAO)).2
  intro x
  obtain ⟨y, rfl⟩ := h.res.1 x
  obtain ⟨a, ha, b, hb', hu, hab⟩ := hl.2 (h.ρ y) (residueMap_mem_residueSubalgebra y y.2)
  exact ⟨a, ha, b, hb', hu.2.1, hab⟩

theorem isNormalAffineChart_normalization_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (normalization (residueSubalgebra h.O h.ρ A)) ∧ ∃ T : Set h.KH, T.Finite ∧
      (normalization (residueSubalgebra h.O h.ρ A) : Set h.KH) = spanIn (residueSubalgebra h.O h.ρ A) T :=
  (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart.{u} p) (fg_residueSubalgebra hA.1 hAO) (isFractionField_residueSubalgebra h hAW hAO)

theorem spec_normalization_residueSubalgebra_subset {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa)
    (hAO : A ≤ h.O) : spec (normalization (residueSubalgebra h.O h.ρ A)) ⊆ h.FH.X := by
  intro T hT
  rw [h.hfr.1]
  exact ⟨A, hA, hAW, hAO, hT⟩

theorem isLocalSubalgebra_and_isNormal_of_mem_space {T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hT : T ∈ h.FH.X) : IsLocalSubalgebra T ∧ IsNormal T := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨C, hC, hTC, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p).pt h.FH.var hT
  have := hb.pt ⟨C, hC, hTC⟩
  exact ⟨this.1, this.2.1⟩

theorem mem_spec_normalization_residueSubalgebra {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa)
    (hAO : A ≤ h.O) {T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hT : T ∈ h.FH.X) (hle : residueSubalgebra h.O h.ρ A ≤ T) :
    T ∈ spec (normalization (residueSubalgebra h.O h.ρ A)) :=
  (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p).chart_mem h.FH.var (spec_normalization_residueSubalgebra_subset h hA hAW hAO) hT
    (NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_le (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p) hle (isLocalSubalgebra_and_isNormal_of_mem_space h hT).2)

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem exists_common_denominator {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hfr : IsFractionField A) (F : Finset h.KH) :
    ∃ d ∈ A, d ≠ 0 ∧ ∀ t ∈ F, d * t ∈ A := by
  classical
  refine Finset.induction_on F ⟨1, one_mem _, one_ne_zero, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨d, hd, hd0, hds⟩ := ih
  obtain ⟨x, hx, y, hy, hy0, rfl⟩ := hfr a
  refine ⟨d * y, mul_mem hd hy, mul_ne_zero hd0 hy0, ?_⟩
  intro t ht
  rcases Finset.mem_insert.1 ht with rfl | ht
  · have : d * y * (x / y) = d * x := by field_simp
    rw [this]
    exact mul_mem hd hx
  · have : d * y * t = y * (d * t) := by ring
    rw [this]
    exact mul_mem hy (hds t ht)

theorem exists_ne_zero_mem_conductor {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ spec (residueSubalgebra h.O h.ρ A)) : ∃ d ∈ conductor S, d ≠ 0 := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨-, Tf, hTf, hN⟩ := isNormalAffineChart_normalization_residueSubalgebra h hA hAW hAO
  obtain ⟨d, hd, hd0, hds⟩ := exists_common_denominator h (isFractionField_residueSubalgebra h hAW hAO) hTf.toFinset
  have hAS : residueSubalgebra h.O h.ρ A ≤ S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hS
  have hB0 : residueSubalgebra h.O h.ρ A ≤ normalization (residueSubalgebra h.O h.ρ A) := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_normalization _
  have hP : ∀ y ∈ normalization S, ∃ s ∈ residueSubalgebra h.O h.ρ A, IsUnitIn S s ∧ s * y ∈ normalization (residueSubalgebra h.O h.ρ A) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, hu, hi⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hb hS hx
      exact ⟨s, hs, hu, Algebra.subset_adjoin hi⟩
    | algebraMap c =>
      exact ⟨1, one_mem _, ⟨one_mem _, one_ne_zero, by simp⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
    | add x y _ _ hx hy =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hx
      obtain ⟨s2, hs2, hu2, h2⟩ := hy
      refine ⟨s1 * s2, mul_mem hs1 hs2, NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul hu1 hu2, ?_⟩
      have : s1 * s2 * (x + y) = s2 * (s1 * x) + s1 * (s2 * y) := by ring
      rw [this]
      exact add_mem (mul_mem (hB0 hs2) h1) (mul_mem (hB0 hs1) h2)
    | mul x y _ _ hx hy =>
      obtain ⟨s1, hs1, hu1, h1⟩ := hx
      obtain ⟨s2, hs2, hu2, h2⟩ := hy
      refine ⟨s1 * s2, mul_mem hs1 hs2, NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul hu1 hu2, ?_⟩
      have : s1 * s2 * (x * y) = (s1 * x) * (s2 * y) := by ring
      rw [this]
      exact mul_mem h1 h2
  refine ⟨d, ⟨hAS hd, fun y hy => ?_⟩, hd0⟩
  obtain ⟨s, hs, hu, hsy⟩ := hP y hy
  have hsy' : s * y ∈ spanIn (residueSubalgebra h.O h.ρ A) Tf := by
    have : s * y ∈ (normalization (residueSubalgebra h.O h.ρ A) : Set h.KH) := hsy
    rwa [hN] at this
  have h1 : s * y * d ∈ residueSubalgebra h.O h.ρ A :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.mul_mem_of_mem_spanIn le_rfl (fun t ht => by rw [mul_comm]; exact hds t (hTf.mem_toFinset.2 ht)) hsy'
  have : d * y = s * y * d * s⁻¹ := by field_simp [hu.2.1]
  rw [this]
  exact mul_mem (hAS h1) hu.2.2

def pullbackBoundaryGenerators (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : Set h.KH :=
  {z | ∃ x : h.O, ∃ RY ∈ h.Wa, RY ≤ h.O ∧ (x : K) ∈ pullback h.F.X h.F.π RY ∧
    (∀ y : h.O, (y : K) ∈ RY → h.ρ y ∈ S) ∧ z = h.ρ x}

theorem boundaryIdealOnClosure_eq_spanIn (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : h.boundaryIdealOnClosure S = spanIn S (pullbackBoundaryGenerators h S) := rfl

theorem boundaryIdeal_componentFrame_eq_spanIn {T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hT : T ∈ h.FH.X) : h.FH.π T = spanIn T (pullbackBoundaryGenerators h T) :=
  h.hfr.2.1 T hT

theorem pullbackBoundaryGenerators_mono {S T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hST : S ≤ T) : pullbackBoundaryGenerators h S ⊆ pullbackBoundaryGenerators h T := by
  rintro z ⟨x, RY, hRY, hRYO, hx, hρ, rfl⟩
  exact ⟨x, RY, hRY, hRYO, hx, fun y hy => hST (hρ y hy), rfl⟩

theorem pullbackBoundaryGenerators_subset_of_dominates {S T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.closure) (hT : IsLocalSubalgebra T) (hd : Dominates T S) :
    pullbackBoundaryGenerators h T ⊆ pullbackBoundaryGenerators h S := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hvr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p
  rintro z ⟨x, RY, hRY, hRYO, hx, hρ, rfl⟩
  obtain ⟨V, hV, hVT⟩ := hb.val_ex hT
  obtain ⟨c, hcW, hdc, hcO, rfl⟩ := exists_mem_modelSpace_center_of_mem_closure h hS hV (NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_trans hd hVT)
  obtain ⟨C, hC, hRYC, hCW⟩ := hvr.pt (isNormalVariety_modelSpace h) hRY
  have hRYV : RY ≤ compositeValuationRing h.O h.ρ V := le_compositeValuationRing hRYO (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_residueSubalgebra_iff.1 hw
    exact hVT.1 (hρ y hy))
  have hVc := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hV
  obtain ⟨c', ⟨hc', hdc'⟩, -⟩ := hb.centre (hb.val hVc).1 (le_trans (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hRYC) hRYV)
  have hcc : c' = c := hvr.dom_eq (isNormalVariety_modelSpace h) (hCW hc') hcW (hb.val hVc).1 hdc' hdc
  subst hcc
  have hle : RY ≤ c' := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hRYC).2 (NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hc') hRYV hdc'
  have hxc : (x : K) ∈ pullback h.F.X h.F.π c' := by
    rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms.{u} p).gen (isNormalVariety_modelSpace h) (isCoherentIdeal_pullback_modelSpace h) hRY hcW hle]
    exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hx
  exact ⟨x, c', hcW, hcO, hxc, fun y hy => residueMap_mem_residueSubalgebra y hy, rfl⟩

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem exists_ne_zero_mem_pullbackBoundaryGenerators {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hS : S ∈ h.closure) : ∃ g ∈ pullbackBoundaryGenerators h S, g ≠ 0 := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨A, -, -, -, hSA⟩ := (mem_closure_iff h).1 hS
  obtain ⟨V, hV, hVS⟩ := hb.val_ex (hb.spec_iff.1 hSA).1
  obtain ⟨c, hcW, -, hcO, rfl⟩ := exists_mem_modelSpace_center_of_mem_closure h hS hV hVS
  obtain ⟨C, hC, hcC, hCW⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties.{u} p).pt (isNormalVariety_modelSpace h) hcW
  have hCc : C ≤ c := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hcC
  have hCO : C ≤ h.O := le_trans hCc hcO
  obtain ⟨S0, -, hS0C, -, hJ⟩ := isCoherentIdeal_pullback_modelSpace h C hC hCW
  have hO := (h.dd.1 0).2 h.O h.hO
  have h1 : (1 : K) ∈ pullback h.F.X h.F.π h.O :=
    NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨h.O, hO.1, NormalizedBlowupHypotheses.NormalizedBlowupProperties.dominates_refl _, hO.2.2⟩
  rw [hJ _ (component_mem_spec h hCW hCO)] at h1
  by_contra hne
  push Not at hne
  have hz : ∀ s (hs : s ∈ S0), h.ρ ⟨s, hCO (hS0C hs)⟩ = 0 := fun s hs =>
    hne _ ⟨⟨s, hCO (hS0C hs)⟩, c, hcW, hcO, by rw [hJ _ hcC]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hs,
      fun y hy => residueMap_mem_residueSubalgebra y hy, rfl⟩
  have hall : ∀ x ∈ Submodule.span h.O S0, ∃ hx : x ∈ h.O, h.ρ ⟨x, hx⟩ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hCO (hS0C hx), hz x hx⟩
    | zero => exact ⟨h.O.zero_mem, map_zero h.ρ⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨h.O.add_mem hx1 hy1, ?_⟩
      have : (⟨x + y, h.O.add_mem hx1 hy1⟩ : h.O) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
      rw [this, map_add, hx2, hy2, add_zero]
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨h.O.mul_mem a.2 hx1, ?_⟩
      have : (⟨a • x, h.O.mul_mem a.2 hx1⟩ : h.O) = a * ⟨x, hx1⟩ := rfl
      rw [this, map_mul, hx2, mul_zero]
  obtain ⟨h1O, h10⟩ := hall 1 h1
  have : (⟨1, h1O⟩ : h.O) = 1 := rfl
  rw [this, map_one] at h10
  exact one_ne_zero h10

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

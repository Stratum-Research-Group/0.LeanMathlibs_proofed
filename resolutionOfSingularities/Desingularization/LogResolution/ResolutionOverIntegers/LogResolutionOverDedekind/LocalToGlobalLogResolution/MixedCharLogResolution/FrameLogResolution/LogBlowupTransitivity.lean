import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidIdealPower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalCosupportedMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CoherentPullbackOnBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIdealProducts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward Submodule
open scoped Pointwise
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_spanIn {R : Subalgebra k K} {S : Set K} : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem mem_radicalIn_of_mem_radicalIn_spanIn {R : Subalgebra k K} {g x : K} (h : x ∈ radicalIn R (spanIn R {g})) : x ∈ radicalIn R {g} := by
  obtain ⟨hx, n, hn⟩ := h
  exact ⟨hx, n, by rwa [spanIn_spanIn] at hn⟩

theorem mul_mem_spanIn_singleton_mul {R : Subalgebra k K} {N : Set K} (c : K) {x : K} (hx : x ∈ spanIn R N) :
    c * x ∈ spanIn R ({c} * N) := by
  rw [mem_spanIn_iff] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (Set.mem_mul.2 ⟨c, rfl, y, hy, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have e1 : r • a = (r : K) * a := rfl
    have e2 : r • (c * a) = (r : K) * (c * a) := rfl
    rw [e1, mul_left_comm, ← e2]
    exact Submodule.smul_mem _ r ha

theorem idealMul_eq_spanIn_mul_of_eq_spanIn (A B : IdealSheaf k K) (R : Subalgebra k K) (MA MB : Set K) (hA : A R = spanIn R MA)
    (hB : B R = spanIn R MB) : idealMul A B R = spanIn R (MA * MB) := idealMul_eq_spanIn_mul hA hB

theorem exists_monomial_spanIn_idealMul_idealPow_pullback (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    {X V : PointSpace k K} {π J J' β : IdealSheaf k K} (d : ℕ) (hX : IsNormalVariety X) (hV : IsNormalVariety V) (hOv : LiesOver V X)
    (hP : ∀ R ∈ V, IsPrincipalAt (pullback X π) R)
    (hβ : ∀ (R : Subalgebra k K) (g : K), g ∈ R → pullback X π R ⊆ radicalIn R {g} → β R ⊆ radicalIn R {g})
    (hβR : ∀ R' ∈ normalizedBlowup V J, β R' ⊆ R')
    (hJ : IsCoherentIdeal V J) (hJc : IsCosupportedIn V J (pullback X π))
    (hJ'm : ∀ R' ∈ normalizedBlowup V J, IsMonomialIdealAt β J' R') (hJ'c : IsCosupportedIn (normalizedBlowup V J) J' (pullback X π))
    {R' : Subalgebra k K} (hR' : R' ∈ normalizedBlowup V J) :
    ∃ M' ⊆ boundaryMonoid β R', idealMul (idealPow (pullback V J) d) J' R' = spanIn R' M' ∧
      ∃ n : ℕ, ∀ h ∈ pullback X π R', h ^ n ∈ spanIn R' M' := by
  obtain ⟨hloc, R₁, hR₁, hdom⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
  obtain ⟨hV1, -, hPr, -⟩ := hN.var hV hJ
  have hOv1 : LiesOver (normalizedBlowup V J) V := fun S hS => (isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hS).2
  have hop1 : IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup V J) := PullbackIdeal.isOpenSubspace_self hV1
  obtain ⟨-, hpJc, -⟩ := hI.pull_idl hV hop1 hOv1 hJ
  have hpp : pullback V (pullback X π) R' = pullback X π R' := hI.pull_pull hX hV hOv hloc ⟨R₁, hR₁, hdom⟩
  obtain ⟨g, hg⟩ := hPr R' hR'
  have hpJR : pullback V J R' = spanIn R' (J R₁) := hI.pull_at hV hR₁ hloc hdom
  have hJsub : J R₁ ⊆ R₁ := ideal_subset_of_isCoherentIdeal hB hVar hV hJ hR₁
  have hgR : g ∈ R' := by
    have h1 : g ∈ pullback V J R' := by rw [hg]; exact Submodule.subset_span rfl
    rw [hpJR] at h1
    exact spanIn_subset (fun x hx => hdom.1 (hJsub hx)) h1
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (PullbackIdeal.isOpenSubspace_self hV) hJ hR₁
    have hf : f ∈ pullback V J R' := by
      rw [hpJR]; apply Submodule.subset_span; rw [hT]; exact Submodule.subset_span hfT
    rw [hg, mem_spanIn_iff, Submodule.mem_span_singleton] at hf
    obtain ⟨r, hr⟩ := hf
    exact hf0 (by rw [← hr]; simp)
  have hπg : pullback X π R' ⊆ radicalIn R' {g} := by
    intro x hx
    have h1 := hpJc (pullback X π) hJc R' hR' (by rw [hpp]; exact hx)
    rw [hg] at h1
    exact mem_radicalIn_of_mem_radicalIn_spanIn h1
  have hgM : g ∈ boundaryMonoid β R' := ⟨hgR, hg0, hβ R' g hgR hπg⟩
  have e2 : idealPow (pullback V J) d R' = spanIn R' (({g} : Set K) ^ d) := by
    unfold idealPow
    rw [hg]
    simp only [spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self,
      Submodule.span_pow]
  have hsubβ := hβR R' hR'
  have hJ'mR : J' R' = spanIn R' (J' R' ∩ boundaryMonoid β R') := hJ'm R' hR'
  have hIM : idealMul (idealPow (pullback V J) d) J' R' =
      spanIn R' (({g} : Set K) ^ d * (J' R' ∩ boundaryMonoid β R')) :=
    idealMul_eq_spanIn_mul_of_eq_spanIn (idealPow (pullback V J) d) J' R' _ _ e2 hJ'mR
  refine ⟨({g} : Set K) ^ d * (J' R' ∩ boundaryMonoid β R'), ?_, hIM, ?_⟩
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
    exact BoundaryMonoidPushforward.mul_mem_boundaryMonoid
      (BoundaryMonoidPushforward.pow_subset_boundaryMonoid hsubβ (Set.singleton_subset_iff.2 hgM) d ha) hb.2
  · obtain ⟨R₀, hR₀, h0⟩ := hOv R₁ hR₁
    have hl1 := isLocalSubalgebra_of_isNormalVariety hB hVar hV hR₁
    obtain ⟨g₁, hg₁⟩ := hP R₁ hR₁
    have hX' : pullback X π R' = spanIn R' {g₁} := by
      rw [hI.pull_at hX hR₀ hloc (dominates_trans hdom h0), ← spanIn_spanIn_of_le hdom.1,
        ← hI.pull_at hX hR₀ hl1 h0, hg₁, spanIn_spanIn_of_le hdom.1]
    have hg₁X : g₁ ∈ pullback X π R' := by rw [hX']; exact Submodule.subset_span rfl
    obtain ⟨-, a, ha⟩ := hπg hg₁X
    obtain ⟨-, b, hb⟩ := hJ'c R' hR' hg₁X
    rw [mem_spanIn_iff, Submodule.mem_span_singleton] at ha
    obtain ⟨r, hr⟩ := ha
    have hr' : (r : K) * g = g₁ ^ a := hr
    have hb' : g₁ ^ b ∈ spanIn R' (J' R' ∩ boundaryMonoid β R') := by
      have h1 := hb
      rw [hJ'm R' hR', spanIn_spanIn] at h1
      exact h1
    have key : g₁ ^ (a * d + b) ∈ spanIn R' (({g} : Set K) ^ d * (J' R' ∩ boundaryMonoid β R')) := by
      have h1 : g ^ d * g₁ ^ b ∈ spanIn R' (({g} : Set K) ^ d * (J' R' ∩ boundaryMonoid β R')) := by
        rw [Set.singleton_pow]; exact mul_mem_spanIn_singleton_mul _ hb'
      have h2 : g₁ ^ (a * d + b) = ((r ^ d : R') : K) * (g ^ d * g₁ ^ b) := by
        rw [pow_add, pow_mul, ← hr']; push_cast; ring
      rw [h2]
      exact Submodule.smul_mem _ (r ^ d) h1
    refine ⟨a * d + b, fun h hh => ?_⟩
    rw [hX', mem_spanIn_iff, Submodule.mem_span_singleton] at hh
    obtain ⟨s, rfl⟩ := hh
    have e3 : (s • g₁) ^ (a * d + b) = ((s ^ (a * d + b) : R') : K) * g₁ ^ (a * d + b) := by
      change ((s : K) * g₁) ^ _ = _
      push_cast; ring
    rw [e3]
    exact Submodule.smul_mem _ (s ^ (a * d + b)) key

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIdealProducts

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIdealProducts
universe u

theorem monomialDirectImagePowMul_of_monomialExpansionPersists (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hE : MonomialExpansionPersists.{u} p) : MonomialDirectImagePowMul.{u} p := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVar := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  intro K _ _ _ F nD D V J J' d hGS hJ hJm hJc _ hJ'm hJ'c R hR
  have hVv : IsNormalVariety V := hGS.2.2.1
  have hOv : LiesOver V F.X := hGS.2.2.2.1
  have hP : ∀ R ∈ V, IsPrincipalAt (pullback F.X F.π) R := fun R hR => (hGS.2.2.2.2 R hR).2.2
  have hβ : ∀ (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (g : K), g ∈ R →
      pullback F.X F.π R ⊆ radicalIn R {g} → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ radicalIn R {g} :=
    fun R g hg h => PrincipalCosupportMonomial.boundaryIdealWithDivisors_subset_radicalIn hg h
  have hβR : ∀ R' ∈ normalizedBlowup V J, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R' ⊆ R' := by
    intro R' hR'
    obtain ⟨hloc, R₁, hR₁, hdom⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
    obtain ⟨R₀, hR₀, h0⟩ := hOv R₁ hR₁
    have hd0 : Dominates R' R₀ := BoundaryMonoidPushforward.dominates_trans hdom h0
    have hpX : pullback F.X F.π R' ⊆ R' := by
      rw [hI.pull_at F.var hR₀ hloc hd0]
      exact spanIn_subset (fun x hx => hd0.1 (ideal_subset_of_isCoherentIdeal hB hVar F.var F.idl hR₀ hx))
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    exact spanIn_subset (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact R'.mul_mem (hpX ha) hb.1)
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt
  apply le_antisymm (α := Set K)
  · intro f hf
    obtain ⟨hfR, hfI⟩ := hf
    obtain ⟨T, -, hTM, hfT, hTc⟩ := hE K F D V J hGS hJ hJm hJc R hR f hfR
    refine Submodule.span_mono ?_ hfT
    intro t ht
    refine ⟨⟨(hTM ht).1, fun R' hR' hRR' => ?_⟩, hTM ht⟩
    obtain ⟨M', hM', hIM, n, hn⟩ :=
      exists_monomial_spanIn_idealMul_idealPow_pullback hB hVar hI hN d F.var hVv hOv hP hβ hβR hJ hJc hJ'm hJ'c hR'
    have hf' : f ∈ spanIn R' M' := by rw [← hIM]; exact hfI R' hR' hRR'
    rw [hIM]
    exact hTc R' hR' hRR' M' hM' ⟨n, hn⟩ hf' ht
  · intro f hf
    rw [mem_spanIn_iff] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx.1
    | zero => exact ⟨R.zero_mem, fun R' _ _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      exact ⟨R.add_mem hx.1 hy.1, fun R' h1 h2 => Submodule.add_mem _ (hx.2 R' h1 h2) (hy.2 R' h1 h2)⟩
    | smul r x _ hx =>
      refine ⟨R.mul_mem r.2 hx.1, fun R' h1 h2 => ?_⟩
      have : r • x = (⟨(r : K), h2 r.2⟩ : R') • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (hx.2 R' h1 h2)

theorem logBlowupTrans_of_monomialDirectImagePowMul (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hPM : MonomialDirectImagePowMul.{u} p) : LogBlowupTrans.{u} p := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hCG : ExtensionByClosure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.extensionByClosure.{u} p
  have hBC : BlowupBlowupEqBlowupMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.blowupBlowupEqBlowupMul.{u} p
  intro K _ _ _ F nD D V V₁ V₂ hGS h1 h2
  obtain ⟨J, hJ, hJm, hJc, rfl⟩ := h1
  obtain ⟨J', hJ', hJ'm, hJ'c, rfl⟩ := h2
  have hVv : IsNormalVariety V := hGS.2.2.1
  have hOv : LiesOver V F.X := hGS.2.2.2.1
  obtain ⟨hV1, -, -, -⟩ := hN.var hVv hJ
  obtain ⟨d₀, hd⟩ := hBC hVv hJ hJ'
  have hnbl := (hd d₀ le_rfl).2
  have hOv1 : LiesOver (normalizedBlowup V J) V := fun S hS => (isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hS).2
  have hop1 : IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup V J) := PullbackIdeal.isOpenSubspace_self hV1
  obtain ⟨hpJ, hpJc, -⟩ := hI.pull_idl hVv hop1 hOv1 hJ
  have hpow : IsCoherentIdeal (normalizedBlowup V J) (idealPow (pullback V J) d₀) := (hI.ops hpJ hpJ).2.2.1 d₀
  have hI₁ : IsCoherentIdeal (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d₀) J') := (hI.ops hpow hJ').1
  have hπV : IsCoherentIdeal V (pullback F.X F.π) :=
    (hI.pull_idl F.var (PullbackIdeal.isOpenSubspace_self hVv) hOv F.idl).1
  have hc1 : IsCosupportedIn (normalizedBlowup V J) (pullback V J) (pullback V (pullback F.X F.π)) := hpJc _ hJc
  have hc2 : IsCosupportedIn (normalizedBlowup V J) J' (pullback V (pullback F.X F.π)) := by
    intro R' hR' x hx
    obtain ⟨hloc, hex⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
    rw [hI.pull_pull F.var hVv hOv hloc hex] at hx
    exact hJ'c R' hR' hx
  have hc3 : IsCosupportedIn (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d₀) J') (pullback V (pullback F.X F.π)) :=
    (hI.ops_cos hop1 hpow hJ' ((hI.ops_cos hop1 hpJ hpJ hc1).2.2.2.1 d₀)).1 hc2
  obtain ⟨hIdl, -, hcos, -⟩ := hCG hVv hV1 hI₁
  exact ⟨extendByClosure (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d₀) J'), hIdl,
    hPM K F D V J J' d₀ hGS hJ hJm hJc hJ' hJ'm hJ'c, hcos _ hπV hc3, hnbl.symm⟩

theorem logBlowupTrans_of_monomialExpansionPersists (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hE : MonomialExpansionPersists.{u} p) : LogBlowupTrans.{u} p :=
  logBlowupTrans_of_monomialDirectImagePowMul p (monomialDirectImagePowMul_of_monomialExpansionPersists p hE)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

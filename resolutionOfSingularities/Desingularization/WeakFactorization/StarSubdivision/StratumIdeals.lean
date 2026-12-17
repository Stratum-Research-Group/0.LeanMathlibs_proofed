import Desingularization.WeakFactorization.StarSubdivision.ConeStratumUniqueness
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ}

def stratumIdeal (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (V : _root_.Desingularization.LogRegularModels.Model k K) (τ : Finset (Fin m → ℤ)) :
    _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ η, IsConeStratum X D ξ V τ η → R ≤ η → f ∈ _root_.Desingularization.LogRegularModels.nonUnits η}

theorem span_one (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [Subalgebra.smul_def]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem coneStratum_ne_top {V : _root_.Desingularization.LogRegularModels.Model k K} {τ : Finset (Fin m → ℤ)} (hτ : τ.Nonempty) {η : Subalgebra k K}
    (hη : IsConeStratum X D ξ V τ η) : η ≠ ⊤ := by
  intro htop
  obtain ⟨ρ, hρ⟩ := hτ
  obtain ⟨ζ, hζ, -⟩ := hη.2.2.2 ρ hρ
  obtain ⟨-, hle, -, g, hg, hnu, -⟩ := hζ
  subst htop
  obtain rfl : ζ = ⊤ := top_le_iff.mp hle
  exact hnu ⟨Algebra.mem_top, hg.2.1, Algebra.mem_top⟩

theorem coneStratum_finite {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : AdmissibleModel X D V) (τ : Finset (Fin m → ℤ)) : {η | IsConeStratum X D ξ V τ η}.Finite := by
  exact ((local_toric_charts k).strata K X D V hV.goodSet).subset (fun η hη => ⟨hη.1, hη.2.1⟩)

private theorem nonUnits_mul_mem_of_mem {η : Subalgebra k K} {x y : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits η) (hy : y ∈ η) :
    x * y ∈ _root_.Desingularization.LogRegularModels.nonUnits η := by
  refine ⟨η.mul_mem hx.1 hy, fun hu => hx.2 ⟨hx.1, fun h0 => hu.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have hy0 : y ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
  have hxinv : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  rw [hxinv]
  exact η.mul_mem hy hu.2.2

private theorem isUnitIn_mul_of_isUnitIn {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

private theorem exists_isUnitIn_mem_nonUnits {A R η : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (hAη : A ≤ η)
    (hRη : ¬ R ≤ η) : ∃ d ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R d ∧ d ∈ _root_.Desingularization.LogRegularModels.nonUnits η := by
  by_contra hcon
  apply hRη
  obtain ⟨p, _, hpiff, hReq, -⟩ := (subalgebraSpectrumProperties k).atPrime (le_of_mem_spec hR) hR
  rw [hReq]
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAη hx
  · have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn R b := by
      by_contra h
      exact hb ((hpiff b).mpr h)
    have hbη : (b : K) ∈ η := hAη b.2
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn η b := by
      by_contra h
      exact hcon ⟨b, b.2, hbu, hbη, h⟩
    exact hu.2.2

private theorem spanIn_subset_spanIn_of_le {R η : Subalgebra k K} (h : R ≤ η) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn η S := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    have hr : r • y = (⟨r, h r.2⟩ : η) • y := rfl
    rw [hr]
    exact Submodule.smul_mem _ _ hy

theorem isOpen_avoiding {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) (F : Finset (Subalgebra k K))
    (hF : ∀ η ∈ F, η ∈ V ∧ η ≠ ⊤) : _root_.Desingularization.LogRegularModels.IsOpenSubspace {R ∈ V | ∀ η ∈ F, ¬ R ≤ η} V := by
  classical
  refine ⟨fun R hR => hR.1, ?_⟩
  rintro R ⟨hRV, hRF⟩
  obtain ⟨⟨s, -, -, hs, hVeq⟩, -⟩ := hV
  have hRV' := hRV
  rw [hVeq] at hRV'
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hRV'
  have hA := hs A hAs
  have hAV : _root_.Desingularization.LogRegularModels.spec A ⊆ V := by
    rw [hVeq]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  have hchoose : ∀ η ∈ F, ∃ d ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R d ∧ (A ≤ η → d ∈ _root_.Desingularization.LogRegularModels.nonUnits η) := by
    intro η hη
    by_cases hAη : A ≤ η
    · obtain ⟨d, hdA, hdR, hdη⟩ := exists_isUnitIn_mem_nonUnits hRA hAη (hRF η hη)
      exact ⟨d, hdA, hdR, fun _ => hdη⟩
    · exact ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩, fun h => absurd h hAη⟩
  choose! d hdA hdR hdη using hchoose
  have hfA : (∏ η ∈ F, d η) ∈ A := Subalgebra.prod_mem A (fun η hη => hdA η hη)
  have hfR : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ η ∈ F, d η) := prod_isUnit F d (fun η hη => hdR η hη)
  obtain ⟨hchart, hspec⟩ := (subalgebraSpectrumProperties k).away_chart hA hfA hfR.2.1
  refine ⟨away A (∏ η ∈ F, d η), hchart, ?_, ?_⟩
  · rw [hspec]
    exact ⟨hRA, hfR⟩
  · rw [hspec]
    rintro R' ⟨hR'A, hR'f⟩
    refine ⟨hAV hR'A, fun η hη hle => ?_⟩
    have hAη : A ≤ η := (le_of_mem_spec hR'A).trans hle
    have hfη : (∏ η ∈ F, d η) ∈ _root_.Desingularization.LogRegularModels.nonUnits η := by
      rw [← Finset.mul_prod_erase F d hη]
      exact nonUnits_mul_mem_of_mem (hdη η hη hAη)
        (Subalgebra.prod_mem η (fun η' hη' => hAη (hdA η' (Finset.mem_of_mem_erase hη'))))
    exact hfη.2 ⟨hfη.1, hfR.2.1, hle hR'f.2.2⟩

variable (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
  (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ))
  {τ : Finset (Fin m → ℤ)}
include hX hD hS hF hr hp hV

theorem stratumIdeal_eq_closure {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) {η : Subalgebra k K}
    (hη : IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η) (hle : R ≤ η) :
    stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ R = Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R := by
  obtain ⟨R₀, σ, w⟩ := mem_toricModel_iff.mp hR
  obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hS w.mem
  ext f
  simp only [stratumIdeal, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun _ => h η hη hle⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun η' hη' hle' => ?_⟩
    obtain rfl := coneStratum_unique hX hD hS hF hr hp hV w hx hη hη' hle hle'
    exact h hle

theorem isIdeal_stratumIdeal (hτ : τ.Nonempty) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ) := by
  classical
  have hloc : ∀ η, IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η → IsLocalSubalgebra η := by
    intro η hη
    obtain ⟨R₀, σ, w⟩ := mem_toricModel_iff.mp hη.1
    exact w.isLocal
  intro A hA hAV
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Finset (Subalgebra k K), ∀ η, η ∈ Γ ↔ IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η ∧ A ≤ η :=
    ⟨(coneStratum_finite (ξ := ξ) hV τ).toFinset.filter (fun η => A ≤ η), fun η => by simp⟩
  have hne : ∀ η ∈ Γ, ∃ a ∈ A, a ≠ 0 ∧ a ∈ _root_.Desingularization.LogRegularModels.nonUnits η := by
    intro η hη
    obtain ⟨hηc, hAη⟩ := (hΓ η).mp hη
    by_contra hcon
    apply coneStratum_ne_top hτ hηc
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn η b := by
      by_contra h
      exact hcon ⟨b, hb, hb0, hAη hb, h⟩
    rw [div_eq_mul_inv]
    exact η.mul_mem (hAη ha) hbu.2.2
  choose! a₀ ha₀A ha₀0 ha₀η using hne
  set I : Set K := {f | f ∈ A ∧ ∀ η ∈ Γ, f ∈ _root_.Desingularization.LogRegularModels.nonUnits η} with hI
  have hIA : I ⊆ A := fun f hf => hf.1
  obtain ⟨T, hTI, hTfin, hTspan⟩ :=
    (subalgebraSpectrumProperties k).fin_span ((subalgebraSpectrumProperties k).chart hA).1 hIA
  have hpA : (∏ η ∈ Γ, a₀ η) ∈ A := Subalgebra.prod_mem A (fun η hη => ha₀A η hη)
  have hpI : (∏ η ∈ Γ, a₀ η) ∈ I := by
    refine ⟨hpA, fun η hη => ?_⟩
    rw [← Finset.mul_prod_erase Γ a₀ hη]
    exact nonUnits_mul_mem_of_mem (ha₀η η hη)
      (Subalgebra.prod_mem η (fun η' hη' => ((hΓ η).mp hη).2 (ha₀A η' (Finset.mem_of_mem_erase hη'))))
  have hp0 : (∏ η ∈ Γ, a₀ η) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun η hη => ha₀0 η hη)
  have hSI : insert (∏ η ∈ Γ, a₀ η) T ⊆ I := Set.insert_subset hpI hTI
  refine ⟨insert (∏ η ∈ Γ, a₀ η) T, hTfin.insert _, fun f hf => (hSI hf).1, ⟨_, Set.mem_insert _ _, hp0⟩, ?_⟩
  intro R hR
  have hAR : A ≤ R := le_of_mem_spec hR
  ext x
  constructor
  · rintro ⟨hxR, hx⟩
    obtain ⟨-, hAloc⟩ := (subalgebraSpectrumProperties k).spec_iff.mp hR
    obtain ⟨a, ha, c, hc, hcR, rfl⟩ := hAloc.2 x hxR
    have hchoose : ∀ η ∈ Γ, ∃ e ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R e ∧ (¬ R ≤ η → e ∈ _root_.Desingularization.LogRegularModels.nonUnits η) := by
      intro η hη
      by_cases hRη : R ≤ η
      · exact ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩, fun h => absurd hRη h⟩
      · obtain ⟨e, heA, heR, heη⟩ := exists_isUnitIn_mem_nonUnits hR ((hΓ η).mp hη).2 hRη
        exact ⟨e, heA, heR, fun _ => heη⟩
    choose! e heA heR heη using hchoose
    have hdA : (∏ η ∈ Γ, e η) ∈ A := Subalgebra.prod_mem A (fun η hη => heA η hη)
    have hdR : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ η ∈ Γ, e η) := prod_isUnit Γ e (fun η hη => heR η hη)
    have hc0 : c ≠ 0 := hcR.2.1
    rw [(subalgebraSpectrumProperties k).span_loc hAloc]
    refine ⟨c * ∏ η ∈ Γ, e η, A.mul_mem hc hdA, isUnitIn_mul_of_isUnitIn hcR hdR, ?_⟩
    have hbx : c * (∏ η ∈ Γ, e η) * (a / c) = (∏ η ∈ Γ, e η) * a := by
      field_simp
    rw [hbx]
    have hmemI : (∏ η ∈ Γ, e η) * a ∈ I := by
      refine ⟨A.mul_mem hdA ha, fun η hη => ?_⟩
      have hAη := ((hΓ η).mp hη).2
      by_cases hRη : R ≤ η
      · have hxη := hx η ((hΓ η).mp hη).1 hRη
        have haη : a ∈ _root_.Desingularization.LogRegularModels.nonUnits η := by
          rw [← div_mul_cancel₀ a hc0]
          exact nonUnits_mul_mem_of_mem hxη (hAη hc)
        rw [mul_comm]
        exact nonUnits_mul_mem_of_mem haη (hAη hdA)
      · rw [← Finset.mul_prod_erase Γ e hη, mul_assoc]
        exact nonUnits_mul_mem_of_mem (heη η hη hRη)
          (η.mul_mem (Subalgebra.prod_mem η (fun η' hη' => hAη (heA η' (Finset.mem_of_mem_erase hη')))) (hAη ha))
    have h1 : (∏ η ∈ Γ, e η) * a ∈ _root_.Desingularization.LogRegularModels.spanIn A I := Submodule.subset_span hmemI
    rw [← hTspan] at h1
    exact Submodule.span_mono (Set.subset_insert _ _) h1
  · intro hx
    refine ⟨span_subset (fun y hy => hAR (hSI hy).1) hx, fun η hη hRη => ?_⟩
    have hηΓ : η ∈ Γ := (hΓ η).mpr ⟨hη, hAR.trans hRη⟩
    have hsub : insert (∏ η ∈ Γ, a₀ η) T ⊆ _root_.Desingularization.LogRegularModels.nonUnits η := fun y hy => (hSI hy).2 η hηΓ
    have h1 := spanIn_subset_spanIn_of_le hRη _ hx
    rw [← (subalgebraSpectrumProperties k).nonU_add (hloc η hη)]
    exact Submodule.span_mono hsub h1

theorem stratumIdeal_regularCentre (hτ : τ.Nonempty) : IsRegularCenter (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ) := by
  refine ⟨isIdeal_stratumIdeal hX hD hS hF hr hp hV hτ, fun R hR => ⟨fun f hf => hf.1, ?_⟩⟩
  by_cases h : ∃ η, IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η ∧ R ≤ η
  · obtain ⟨η, hη, hle⟩ := h
    right
    obtain ⟨R₀, σ, w⟩ := mem_toricModel_iff.mp hR
    obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hS w.mem
    obtain ⟨b, hb⟩ := Δ.3 σ w.cone_mem
    have hcl := coneStratum_closure hX hD hS hF hr hp hV w hx hb hη hle
    have heq := stratumIdeal_eq_closure hX hD hS hF hr hp hV hR hη hle
    have hI : idealAt R (stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ) =
        idealAt R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) := by
      unfold idealAt
      rw [heq]
    rw [hI]
    exact ⟨hcl.2.1, hcl.2.2⟩
  · left
    push Not at h
    exact ⟨R.one_mem, fun η hη hle => absurd hle (h η hη)⟩

theorem one_mem_stratumIdeal_of_one_mem (hτ : τ.Nonempty) :
    ∀ R ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X D R → (1 : K) ∈ stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ R := by
  intro R hR h1
  refine ⟨R.one_mem, fun η hη hle => ?_⟩
  exfalso
  obtain ⟨ρ, hρ⟩ := hτ
  obtain ⟨ζ, hζ, -⟩ := hη.2.2.2 ρ hρ
  have hRζ : R ≤ ζ := hle.trans hζ.2.1
  obtain ⟨g, hg, hnu, -⟩ := hζ.2.2.2
  obtain ⟨m, hm, hu⟩ := ((local_toric_charts k).gen K X D _ hV.goodSet R hR ζ hζ.1 hRζ).2 g hg
  obtain ⟨-, n, hn⟩ := hm.2.2 h1
  rw [one_pow] at hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have hrm : (r : K) * m = 1 := by simpa [Subalgebra.smul_def] using hr
  have hrζ : (r : K) ∈ ζ := hRζ r.2
  apply hnu
  refine ⟨hg.1, hg.2.1, ?_⟩
  have hinv : g⁻¹ = (g / m)⁻¹ * r := by
    calc g⁻¹ = ((r : K) * m) * g⁻¹ := by rw [hrm, one_mul]
      _ = (g / m)⁻¹ * r := by rw [inv_div]; ring
  rw [hinv]
  exact ζ.mul_mem hu.2.2 hrζ

end
end Desingularization.WeakFactorization.StarSubdivision

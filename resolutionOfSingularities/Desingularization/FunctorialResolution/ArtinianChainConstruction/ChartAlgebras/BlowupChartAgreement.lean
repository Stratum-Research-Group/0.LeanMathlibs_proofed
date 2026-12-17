import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalCovering
import Desingularization.FunctorialResolution.ChainConstruction.AdjoiningInverses
import Desingularization.FunctorialResolution.ChainConstruction.CenterCharts
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.DoubleChartLocalization
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.BlowupChartAgreement
set_option maxHeartbeats 800000

universe u

section

open scoped Pointwise

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart {mc : ℕ} (cc : Fin mc → K) (g : K) {b : K} (hb : b ∈ Submodule.span A (Set.range cc)) :
    b * Ring.inverse g ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc g := by
  show _ ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Set.range (algebraMap A K)) (Set.range cc) g
  refine _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoin_le_normalizedBlowupSubalgebra (A := A) _ _ g ?_
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hx

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.adjoinInverse_integralClosureChart_le {mc : ℕ} (cc : Fin mc → K) {b₁ b₂ : K} (h₁ : b₁ ∈ Submodule.span A (Set.range cc))
    (h₂ : b₂ ∈ Submodule.span A (Set.range cc)) (u₁ : IsUnit b₁) (u₂ : IsUnit b₂) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₁) (b₂ * Ring.inverse b₁) ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₂) (b₁ * Ring.inverse b₂) := by
  obtain ⟨U₁, rfl⟩ := u₁
  obtain ⟨U₂, rfl⟩ := u₂
  set RHS := _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (U₂ : K)) ((U₁ : K) * Ring.inverse (U₂ : K)) with hRHS
  have hu' : (U₁ : K) * Ring.inverse (U₂ : K) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (U₂ : K) := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart cc _ h₁
  have hunit' : IsUnit ((U₁ : K) * Ring.inverse (U₂ : K)) := by
    rw [Ring.inverse_unit, ← Units.val_mul]; exact Units.isUnit _
  have key : ∀ U V : Kˣ, Ring.inverse ((U : K) * Ring.inverse (V : K)) = (V : K) * Ring.inverse (U : K) := by
    intro U V
    rw [Ring.inverse_unit V, Ring.inverse_unit U, ← Units.val_mul, Ring.inverse_unit, ← Units.val_mul, mul_inv_rev,
      inv_inv]
  have huR : (U₂ : K) * Ring.inverse (U₁ : K) ∈ RHS := by
    rw [← key U₁ U₂]; exact _root_.Desingularization.FunctorialResolution.ChainConstruction.inverse_mem_adjoinInverse _ _
  have hXR : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (U₂ : K) ≤ RHS := _root_.Desingularization.FunctorialResolution.ChainConstruction.le_adjoinInverse _ _
  have hS : Algebra.adjoin A (Set.range (algebraMap A K) ∪
      (fun n => n * Ring.inverse (U₁ : K)) '' Set.range cc) ≤ RHS := by
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact RHS.algebraMap_mem a
    · have e : cc j * Ring.inverse (U₁ : K) =
          (cc j * Ring.inverse (U₂ : K)) * ((U₂ : K) * Ring.inverse (U₁ : K)) := by
        rw [Ring.inverse_unit, Ring.inverse_unit, mul_assoc, ← mul_assoc (↑U₂⁻¹ : K), Units.inv_mul, one_mul]
      show cc j * Ring.inverse (U₁ : K) ∈ RHS
      rw [e]
      exact mul_mem (hXR (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart cc _ (Submodule.subset_span ⟨j, rfl⟩))) huR
  have hic : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (U₂ : K)) := _root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegrallyClosedSubalgebra_normalizedBlowupSubalgebra (A := A) (Set.range (algebraMap A K)) (Set.range cc) _
  have hXK1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (U₁ : K) ≤ RHS := by
    intro x hx
    have hx' : x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (Set.range (algebraMap A K)) (Set.range cc) (U₁ : K) := hx
    have hint : IsIntegral _ x := (Subalgebra.mem_restrictScalars _).1 hx'
    exact _root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegrallyClosedSubalgebra_adjoinInverse hic hu' hunit' x (_root_.Desingularization.FunctorialResolution.ChainConstruction.isIntegral_of_le hS hint)
  show Algebra.adjoin A _ ≤ RHS
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hXK1 hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, key U₂ U₁]
    exact hXR hu'

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.adjoinInverse_integralClosureChart_swap {mc : ℕ} (cc : Fin mc → K) {b₁ b₂ : K} (h₁ : b₁ ∈ Submodule.span A (Set.range cc))
    (h₂ : b₂ ∈ Submodule.span A (Set.range cc)) (u₁ : IsUnit b₁) (u₂ : IsUnit b₂) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₁) (b₂ * Ring.inverse b₁) = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b₂) (b₁ * Ring.inverse b₂) :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.adjoinInverse_integralClosureChart_le cc h₁ h₂ u₁ u₂) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.adjoinInverse_integralClosureChart_le cc h₂ h₁ u₂ u₁)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra (R : Subalgebra A K) (c : K) : R →ₗ[A] K := (LinearMap.mulRight A c) ∘ₗ R.val.toLinearMap

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra_apply (R : Subalgebra A K) (c : K) (z : R) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra R c z = (z : K) * c := rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.one_mem_of_unit_mem_map_mulRightOfSubalgebra {R : Subalgebra A K} {c : K} (hc : IsUnit c) (I : Ideal R)
    (h : c ∈ Submodule.map (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra R c) (I.restrictScalars A)) : (1 : R) ∈ I := by
  obtain ⟨z, hz, hzc⟩ := h
  have h1 : z = 1 := by
    apply Subtype.ext
    have e : (z : K) * c = 1 * c := by rw [one_mul]; exact hzc
    exact hc.mul_right_cancel e
  rw [← h1]; exact hz

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.blowupCharts_locally_agree : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BlowupChartsLocallyCoveredOfGenerators.{u} := by
  intro A K _ _ _ 𝔈 IS mc cc hspan hu a b cg cg' hg hg' hgg i 𝔮 h𝔮
  have hB : Submodule.span A (Set.range cg * Set.range cg') = Submodule.span A (Set.range cc) := by
    rw [← Submodule.span_mul_span, hg, hg', hspan]
  have hci : cc i ∈ Submodule.span A (Set.range cc) := Submodule.subset_span ⟨i, rfl⟩
  have hprod : ∀ j j', cg j * cg' j' ∈ Submodule.span A (Set.range cc) := fun j j' =>
    hB ▸ Submodule.subset_span ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
  have hex : ∃ j j', (⟨cg j * cg' j' * Ring.inverse (cc i), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart cc (cc i) (hprod j j')⟩ :
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ∉ 𝔮 := by
    by_contra hcon
    push Not at hcon
    have hle : Submodule.span A (Set.range cg * Set.range cg') ≤
        Submodule.map (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (cc i)) (𝔮.restrictScalars A) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
      refine ⟨_, hcon j j', ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra_apply]
      show cg j * cg' j' * Ring.inverse (cc i) * cc i = cg j * cg' j'
      rw [mul_assoc, Ring.inverse_mul_cancel _ (hu i), mul_one]
    exact h𝔮.ne_top ((Ideal.eq_top_iff_one _).2 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.one_mem_of_unit_mem_map_mulRightOfSubalgebra (hu i) 𝔮 (hle (hB ▸ hci))))
  obtain ⟨j, j', hj⟩ := hex
  refine ⟨j, j', _, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart cc (cc i) (hprod j j'), cc i * Ring.inverse (cg j * cg' j'), hj, ?_, ?_,
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart cc _ hci, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.adjoinInverse_integralClosureChart_swap cc hci (hprod j j') (hu i) (hgg j j')⟩
  · exact (_root_.Desingularization.FunctorialResolution.ChainConstruction.isUnit_mul_inverse (hgg j j') (hu i)).mem_nonZeroDivisors
  · exact (_root_.Desingularization.FunctorialResolution.ChainConstruction.isUnit_mul_inverse (hu i) (hgg j j')).mem_nonZeroDivisors

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.algebraMap_mem_coeIdeal {IS : Ideal A} {s : A} (hs : s ∈ IS) : algebraMap A K s ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) IS :=
  Submodule.mem_map_of_mem hs

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.ideal_principal_at_primes_over_chart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterLocallyPrincipalOverBlowupCharts.{u} := by
  intro A K _ _ _ 𝔈 IS mc cc hspan hu i R hR P _
  set L := Localization.AtPrime P
  have htow : ∀ x : A, algebraMap A L x = algebraMap R L (algebraMap A R x) := fun x =>
    IsScalarTower.algebraMap_apply A R L x
  have hmem : ∀ x ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS), x * Ring.inverse (cc i) ∈ R := fun x hx =>
    hR (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mul_inverse_mem_integralClosureChart cc (cc i) (hspan ▸ hx))
  have hV : ∀ {e e' : K} (s : A), e ∈ 𝔈 → e' ∈ 𝔈 → s ∈ IS →
      e * (e' * algebraMap A K s) * Ring.inverse (cc i) ∈ R := fun s he he' hs =>
    hmem _ (Submodule.mul_mem_mul he (Submodule.mul_mem_mul he' (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.algebraMap_mem_coeIdeal hs)))
  have hex : ∃ e ∈ 𝔈, ∃ e' ∈ 𝔈, ∃ s ∈ IS,
      ∀ h : e * (e' * algebraMap A K s) * Ring.inverse (cc i) ∈ R, (⟨_, h⟩ : R) ∉ P := by
    by_contra hcon
    push Not at hcon
    have hle : 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ≤ Submodule.map (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra R (cc i)) (P.restrictScalars A) := by
      refine Submodule.mul_le.2 fun e he y hy => ?_
      have hin : 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤
          (Submodule.map (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra R (cc i)) (P.restrictScalars A)).comap (LinearMap.mulLeft A e) := by
        refine Submodule.mul_le.2 fun e' he' m hm => ?_
        obtain ⟨s, hs, rfl⟩ := hm
        have hh := hcon e he e' he' s hs
        refine ⟨_, hh.snd, ?_⟩
        rw [_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.mulRightOfSubalgebra_apply]
        show e * (e' * algebraMap A K s) * Ring.inverse (cc i) * cc i = e * (e' * algebraMap A K s)
        rw [mul_assoc _ (Ring.inverse (cc i)), Ring.inverse_mul_cancel _ (hu i), mul_one]
      exact hin hy
    have hc : cc i ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    exact Ideal.IsPrime.ne_top ‹P.IsPrime› ((Ideal.eq_top_iff_one _).2 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.one_mem_of_unit_mem_map_mulRightOfSubalgebra (hu i) P (hle hc)))
  obtain ⟨e, he, e', he', s, hs, hw⟩ := hex
  set W : R := ⟨_, hV s he he' hs⟩ with hW
  have hWP : W ∉ P := hw _
  have hWu : IsUnit (algebraMap R L W) := IsLocalization.map_units L (⟨W, hWP⟩ : P.primeCompl)
  have hcs : ∀ x : A, ((algebraMap A R x : R) : K) = algebraMap A K x := fun _ => rfl
  refine ⟨algebraMap A L s, mem_nonZeroDivisors_iff_right.2 fun x hx => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨⟨r, p⟩, hrp⟩ := IsLocalization.surj P.primeCompl x
    have h1 : algebraMap R L (r * algebraMap A R s) = 0 := by
      rw [map_mul, ← hrp, ← htow, mul_right_comm, hx, zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L _).1 h1
    have hmK : ((m : R) : K) * ((r : K) * algebraMap A K s) = 0 := congrArg Subtype.val hm
    have h2 : ((m : R) * W) * r = 0 := by
      apply Subtype.ext
      show ((m : R) : K) * (e * (e' * algebraMap A K s) * Ring.inverse (cc i)) * (r : K) = 0
      calc ((m : R) : K) * (e * (e' * algebraMap A K s) * Ring.inverse (cc i)) * (r : K)
          = (((m : R) : K) * ((r : K) * algebraMap A K s)) * (e * e' * Ring.inverse (cc i)) := by ring
        _ = 0 := by rw [hmK, zero_mul]
    have hmW : (m : R) * W ∈ P.primeCompl := P.primeCompl.mul_mem m.2 hWP
    have h4 : algebraMap R L r = 0 := (IsLocalization.map_eq_zero_iff P.primeCompl L _).2 ⟨⟨_, hmW⟩, h2⟩
    have h5 : x * algebraMap R L p = 0 := by rw [hrp, h4]
    exact (IsLocalization.map_units L p).mul_left_eq_zero.1 h5
  · refine Ideal.map_le_iff_le_comap.2 fun s' hs' => ?_
    obtain ⟨U, hU⟩ := hWu
    set V : R := ⟨_, hV s' he he' hs'⟩ with hVd
    have key : algebraMap A R s' * W = V * algebraMap A R s := by
      apply Subtype.ext
      show algebraMap A K s' * (e * (e' * algebraMap A K s) * Ring.inverse (cc i)) =
        e * (e' * algebraMap A K s') * Ring.inverse (cc i) * algebraMap A K s
      ring
    have e1 : algebraMap A L s' * algebraMap R L W = algebraMap R L V * algebraMap A L s := by
      rw [htow, htow, ← map_mul, ← map_mul, key]
    show algebraMap A L s' ∈ Ideal.span {algebraMap A L s}
    refine Ideal.mem_span_singleton'.2 ⟨algebraMap R L V * ↑U⁻¹, ?_⟩
    calc algebraMap R L V * ↑U⁻¹ * algebraMap A L s = (algebraMap R L V * algebraMap A L s) * ↑U⁻¹ := by ring
      _ = (algebraMap A L s' * ↑U) * ↑U⁻¹ := by rw [← e1, ← hU]
      _ = algebraMap A L s' := by rw [mul_assoc, Units.mul_inv, mul_one]
  · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hs)

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupCharts_locally_agree_and_ideal_principal : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BlowupChartsLocallyCoveredByProductCharts.{u} := by
  intro A K _ _ _ 𝔈 IS mc cc hspan hu
  exact ⟨fun a b cg cg' hg hg' hgg i 𝔮 h𝔮 => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.blowupCharts_locally_agree A K 𝔈 IS mc cc hspan hu a b cg cg' hg hg' hgg i 𝔮 h𝔮,
    fun i R hR P _ => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.ideal_principal_at_primes_over_chart A K 𝔈 IS mc cc hspan hu i R hR P⟩

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.BlowupChartAgreement

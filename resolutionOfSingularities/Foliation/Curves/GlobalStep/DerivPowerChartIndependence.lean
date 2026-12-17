import Foliation.Curves.GlobalStep.PowersOfIteratedDerivatives
import Foliation.Curves.GlobalStep.LocalEquationUnits
import Foliation.Curves.GlobalStep.KummerChartStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem kummerChart_derivativePowSet_eq_iteratePowerSet (ch : KummerChart D X W V L) {r : ℕ} (f : Fin r → K) (n : ℕ) :
    ch.derivativePowSet f n = iteratePowerSet D ch.l ch.G ch.m n f := by
  have hG := kummerChart_localEquation_ne_zero ch
  ext x
  constructor
  · rintro ⟨j, hj, i, hx⟩
    refine ⟨j, hj, i, (algebraMap K L).injective ?_⟩
    rw [hx, algebraMap_scaledIterate_pow D ch.l ch.G ch.m ch.m_pos ch.g ch.g_pow hG ch.δ ch.δ_eq (f i) j]
  · rintro ⟨j, hj, i, rfl⟩
    exact ⟨j, hj, i, algebraMap_scaledIterate_pow D ch.l ch.G ch.m ch.m_pos ch.g ch.g_pow hG ch.δ ch.δ_eq (f i) j⟩

theorem kummerChart_twistedDerivativePowSet_eq_scaledIteratePowerSet (ch : KummerChart D X W V L) {r : ℕ} (f : Fin r → K) (i₀ : Fin ch.r) :
    ch.twistedDerivativePowSet f i₀ = scaledIteratePowerSet D ch.l ch.G (ch.T i₀) ch.m f := by
  have hG := kummerChart_localEquation_ne_zero ch
  have key : ∀ (j : ℕ) (i : Fin r), algebraMap K L (ch.T i₀ ^ j * (scaledIterate D ch.l ch.G ch.m (f i) j ^ ch.m / ch.G ^ j)) =
      (ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m := by
    intro j i
    rw [map_mul, algebraMap_scaledIterate_pow D ch.l ch.G ch.m ch.m_pos ch.g ch.g_pow hG ch.δ ch.δ_eq (f i) j, map_pow,
      ← ch.t_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j ch.m]
  ext x
  constructor
  · rintro ⟨j, i, hx⟩
    exact ⟨j, i, (algebraMap K L).injective (by rw [hx, key])⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨j, i, key j i⟩

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem chart_le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  have := perfectBaseField_of_charZero' k
  exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 h).2.1

theorem isLocalGeneratorAt_ratio_mem (hW : IsPrincipalizingBlowupModel D X W) {R : Subalgebra k K} (hRW : R ∈ W) {lX lY : K}
    (hX : ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ lX)
    (hY : ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ lY) : ∃ c ∈ R, lX = c * lY := by
  obtain ⟨R₀, hR₀, hd⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
  obtain ⟨c, hc, he⟩ := (hY R₀ hR₀ hd).2 lX (hX R₀ hR₀ hd).1
  exact ⟨c, hd.1 hc, he⟩

theorem derivativePowSet_mem_icl_of_two_l1Charts (hEx : KummerChartExists.{u}) (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W)
    (hV : IsPreGood D X W V) {LY : Type u} [Field LY] [Algebra K LY] [Algebra k LY] [IsScalarTower k K LY]
    (chY : KummerChart D X W V LY) {LX : Type u} [Field LX] [Algebra K LX] [Algebra k LX] [IsScalarTower k K LX]
    (chX : KummerChart D X W V LX) (hm : chX.m = chY.m) {R : Subalgebra k K} (hRY : R ∈ spec chY.A)
    (hRX : R ∈ spec chX.A) {a : IdealSheaf k K} {rY rX : ℕ} (fY : Fin rY → K) (fX : Fin rX → K)
    (hfY : IsGeneratedOn chY.A a (Set.range fY)) (hfX : IsGeneratedOn chX.A a (Set.range fX)) (i0 : Fin rY) (n : ℕ) :
    iteratePowerSet D chX.l chX.G chX.m n fX ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (iteratePowerSet D chY.l chY.G chY.m n fY) := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hRW : R ∈ W := hV.1.1 (chY.spec_subset hRY)
  have hGY := kummerChart_localEquation_ne_zero chY
  have hGX := kummerChart_localEquation_ne_zero chX

  have hXR : IsDeltaLocalEquation D X W chY.m R chX.G := hm ▸ chX.isDeltaLocalEquation R hRX
  obtain ⟨hu1, hu2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW chY.m_pos hRW hXR (chY.isDeltaLocalEquation R hRY)
  set u := chX.G / chY.G with hu
  have hu0 : u ≠ 0 := div_ne_zero hGX hGY
  have huinv : u⁻¹ = chY.G / chX.G := by rw [hu, inv_div]

  obtain ⟨c, hc, hcl⟩ := isLocalGeneratorAt_ratio_mem hW hRW (fun R₀ h1 h2 => chX.isGeneratorAt R hRX R₀ h1 h2)
    (fun R₀ h1 h2 => chY.isGeneratorAt R hRY R₀ h1 h2)

  have hcoef : ∀ i, ∃ cf : Fin rY → R, ∑ i', cf i' • fY i' = fX i := by
    intro i
    have h1 : fX i ∈ a R := by
      rw [hfX.2 R hRX]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [hfY.2 R hRY] at h1
    exact (Submodule.mem_span_range_iff_exists_fun R).1 h1
  choose cf hcf using hcoef

  let T0 : Set K := {u, u⁻¹, c} ∪ Set.range (fun p : Fin rX × Fin rY => (cf p.1 p.2 : K))
  have hT0 : T0.Finite := (Set.toFinite _).union (Set.finite_range _)
  have hT0R : T0 ⊆ R := by
    rintro y (hy | ⟨p, rfl⟩)
    · rcases hy with rfl | rfl | rfl
      · exact hu1
      · rw [huinv]; exact hu2
      · exact hc
    · exact (cf p.1 p.2).2
  obtain ⟨s, hs, hsU, hsT⟩ := hb.spread hRY hT0 hT0R
  obtain ⟨hAch, hAspec⟩ := hb.away_chart chY.isChart hs hsU.2.1
  set A := away chY.A s with hA
  have hRA : R ∈ spec A := by rw [hAspec]; exact ⟨hRY, hsU⟩
  have hAsub : spec A ⊆ spec chY.A := by rw [hAspec]; exact fun R' h => h.1
  have hAR : A ≤ R := chart_le_of_mem_spec hRA
  have huA : u ∈ A := hsT (Or.inl (Or.inl rfl))
  have huA' : u⁻¹ ∈ A := hsT (Or.inl (Or.inr (Or.inl rfl)))
  have hcA : c ∈ A := hsT (Or.inl (Or.inr (Or.inr rfl)))
  have hcfA : ∀ i i', (cf i i' : K) ∈ A := fun i i' => hsT (Or.inr ⟨(i, i'), rfl⟩)

  obtain ⟨L3, _, _, _, _, ch3, hA3, hl3, hm3, hG3, e, he⟩ := hEx k K D X W V A hAch
    (fun R' h => chY.spec_subset (hAsub h)) chY.l (fun R' h => chY.isGeneratorAt R' (hAsub h)) chY.m chY.m_pos chY.G
    (fun R' h => chY.isDeltaLocalEquation R' (hAsub h)) 1 ![u] (fun i => by fin_cases i; exact hu0)
    (fun E _ hE _ i => by
      fin_cases i
      have hAE := chart_le_of_mem_spec hE
      exact ⟨hAE huA, hAE huA'⟩)
  set t := ch3.t (e 0) with ht
  have htm : t ^ ch3.m = algebraMap K L3 u := by rw [ht, ch3.t_pow, he]; rfl
  have hA'3 : ∀ x, x ∈ ch3.A' ↔ IsIntegral A x := by
    intro x; rw [kummerChart_mem_integralClosure_iff, hA3]
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, zero_pow ch3.m_pos.ne'] at htm
    exact hu0 ((map_eq_zero_iff _ (algebraMap K L3).injective).1 htm.symm)
  have htinv : t⁻¹ ∈ ch3.A' := by
    rw [hA'3]
    refine IsIntegral.of_pow ch3.m_pos ?_
    rw [inv_pow, htm, ← map_inv₀]
    have : algebraMap K L3 u⁻¹ = algebraMap A L3 ⟨u⁻¹, huA'⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  have hcA3 : algebraMap K L3 c ∈ ch3.A' := by
    rw [hA'3]
    have : algebraMap K L3 c = algebraMap A L3 ⟨c, hcA⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  have hη : algebraMap K L3 c * t⁻¹ ∈ ch3.A' := ch3.A'.mul_mem hcA3 htinv
  have hg3 : ch3.g ≠ 0 := kummerChart_equationRoot_ne_zero ch3
  have hgX : (t * ch3.g) ^ chY.m = algebraMap K L3 chX.G := by
    rw [mul_pow, ← hm3, htm, ch3.g_pow, hG3, ← map_mul, hu, div_mul_cancel₀ _ hGY]
  have hθXe : ∀ a : K, ((algebraMap K L3 c * t⁻¹) • ch3.δ) (algebraMap K L3 a) =
      (t * ch3.g)⁻¹ * algebraMap K L3 (chX.l * D a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, ch3.δ_eq, hl3, hcl, mul_inv]
    simp only [map_mul]; ring
  have hfX' : ∀ i, fX i ∈ spanIn A (Set.range fY) := by
    intro i
    rw [← hcf i]
    refine Submodule.sum_mem _ (fun i' _ => ?_)
    have : (cf i i') • fY i' = (⟨_, hcfA i i'⟩ : A) • fY i' := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
  have hθ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation h1 hX hW hV ch3
  have hgY : ch3.g ^ chY.m = algebraMap K L3 chY.G := by rw [← hm3, ch3.g_pow, hG3]
  have hθe : ∀ a : K, ch3.δ (algebraMap K L3 a) = ch3.g⁻¹ * algebraMap K L3 (chY.l * D a) := by
    intro a; rw [ch3.δ_eq, hl3]
  rw [hm]
  exact derivPowers_integral_of_sameField D hAR hA'3 hθ chY.m_pos hGY hgY hθe hGX hgX hη hθXe fY fX hfX' i0 n

end
end Foliation.Curves.GlobalStep

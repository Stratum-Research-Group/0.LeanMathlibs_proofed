import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.CharacterUnits
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a / b) := by
  rw [div_eq_mul_inv]; exact InvariantChartLocalization.isUnitIn_mul ha (isUnitIn_inv hb)

theorem inv_mem_of_dominates {R S : Subalgebra k K} (hd : Dominates S R) {x : K} (hx : x ∈ R) (hxS : x⁻¹ ∈ S) : x⁻¹ ∈ R := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact R.zero_mem
  · exact (WeightIdealProduct.isUnitIn_of_dominates hd hx ⟨hd.1 hx, h0, hxS⟩).2.2
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {c f : K'} (H : HomogeneousChartData (K' := K') p T E r f)

theorem nsmul_radiusExponent_mem_extendedMonoid (n : ℕ) : n • H.m₁ ∈ extendedMonoid (positiveOrthant H.s) H.cc := by
  refine ⟨AddSubmonoid.nsmul_mem _ H.m₁_mem.1.1 n, fun j => ?_⟩
  have := H.m₁_mem.1.2 j
  have e : (n • H.m₁).2.1 j = (n : ℤ) * H.m₁.2.1 j := by simp
  rw [e]; exact mul_nonneg (Nat.cast_nonneg _) this

theorem isNormal_away_away_monomialChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hT : InvariantChartSetting p T E r c f) (g : Fin r → ExponentLattice H.s H.cc) (hg : IsMonomialGeneratorFamily H g)
    (s₁ x₀ : K'') (hs₁ : s₁ ∈ monomialChart H g) (hx₀ : x₀ ∈ E) (hfx : IsUnitIn E (algebraMap K' K'' f / x₀)) :
    IsNormal (away (away (monomialChart H g) s₁) x₀) := by
  set A' := monomialChart H g with hA'
  intro z hz
  rw [hB.mem_local]
  intro R hR
  obtain ⟨hL, hLoc⟩ := hB.spec_iff.1 hR
  have hB₁ : away A' s₁ ≤ away (away A' s₁) x₀ := InvariantChartLocalization.le_away _ _
  have hEA : E ≤ A' := WeightIdeal.le_monomialChart H hT.inv g
  have hAR : A' ≤ R := (InvariantChartLocalization.le_away A' s₁).trans (hB₁.trans hLoc.1)
  have hER : E ≤ R := hEA.trans hAR
  obtain ⟨R₁, ⟨hR₁, hdom⟩, -⟩ := hB.centre hL hER
  have hN₁ : ∀ x, IsIntegral R₁ x → x ∈ R₁ := (hB.pt ⟨E, hT.chart, hR₁⟩).2.1
  have hE₁ : E ≤ R₁ := (hB.spec_iff.1 hR₁).2.1
  have hR₁R : R₁ ≤ R := hdom.1
  have hfne : algebraMap K' K'' f ≠ 0 := (map_ne_zero _).2 hT.f_ne
  have hx₀ne : x₀ ≠ 0 := by
    intro h; apply hfx.2.1; rw [h, div_zero]
  have hx₀R : IsUnitIn R x₀ := ⟨hER hx₀, hx₀ne, hLoc.1 (InvariantChartLocalization.inv_mem_away _ _)⟩
  have hfR : IsUnitIn R (algebraMap K' K'' f) := by
    have e : algebraMap K' K'' f = algebraMap K' K'' f / x₀ * x₀ := by field_simp
    rw [e]; exact InvariantChartLocalization.isUnitIn_mul (InvariantChartLocalization.isUnitIn_of_le hER hfx) hx₀R
  have hf₁ : IsUnitIn R₁ (algebraMap K' K'' f) := WeightIdealProduct.isUnitIn_of_dominates hdom (hE₁ hT.f_mem) hfR
  have hT₁ : IsUnitIn R₁ T := by
    obtain ⟨N, hN⟩ := hT.T_div R₁ hR₁
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hN
    rw [Subalgebra.smul_def, smul_eq_mul] at ha
    have hTne : T ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha; exact pow_ne_zero N hfne ha.symm
    refine ⟨hE₁ hT.T_mem, hTne, ?_⟩
    have ha0 : (a : K'') ≠ 0 := by
      intro h0; rw [h0, zero_mul] at ha; exact pow_ne_zero N hfne ha.symm
    have e : T⁻¹ = (a : K'') * ((algebraMap K' K'' f) ^ N)⁻¹ := by
      rw [← ha]; field_simp
    rw [e]; exact R₁.mul_mem a.2 (InvariantChartLocalization.isUnitIn_pow hf₁ N).2.2
  have hm₁ : IsUnitIn R₁ (H.χ H.m₁) := by
    have e : H.χ H.m₁ = T / (T / H.χ H.m₁) := by
      rw [div_div_cancel₀ hT₁.2.1]
    rw [e]; exact isUnitIn_div hT₁ (InvariantChartLocalization.isUnitIn_of_le hE₁ H.T_eq)
  have hgl : ∀ l : Fin r, IsUnitIn R₁ (H.χ (g l)) := by
    intro l
    set m := (l : ℕ) • H.m₁ with hm
    have hmQ : m ∈ extendedMonoid (positiveOrthant H.s) H.cc := nsmul_radiusExponent_mem_extendedMonoid H _
    have hmw : H.wt m = ((l : ℕ) : ℤ) := by rw [hm, map_nsmul, H.m₁_mem.2.2, nsmul_eq_mul, mul_one]
    have hsubA : H.χ (m - g l) ∈ A' :=
      Algebra.subset_adjoin (Or.inr ⟨_, WeightIdeal.sub_mem_torificChartMonoid H g l hmQ hmw, rfl⟩)
    have hmU : IsUnitIn R (H.χ m) := by
      rw [hm, WeightIdeal.character_nsmul]; exact InvariantChartLocalization.isUnitIn_of_le hR₁R (InvariantChartLocalization.isUnitIn_pow hm₁ _)
    have hgE : H.χ (g l) ∈ E := H.χ_mem _ (hg l).1
    have hgR : IsUnitIn R (H.χ (g l)) := by
      refine ⟨hER hgE, H.χ_ne _, ?_⟩
      have e : (H.χ (g l))⁻¹ = H.χ (m - g l) * (H.χ m)⁻¹ := by
        rw [WeightIdeal.character_sub]; field_simp [H.χ_ne m]
      rw [e]; exact R.mul_mem (hAR hsubA) hmU.2.2
    exact WeightIdealProduct.isUnitIn_of_dominates hdom (hE₁ hgE) hgR
  have hcl : ∀ y ∈ AddSubmonoid.closure (extendedMonoid (positiveOrthant H.s) H.cc ∪ {z | ∃ l : Fin r, ∃ m ∈ extendedMonoid (positiveOrthant H.s) H.cc,
      H.wt m = (l : ℕ) ∧ z = m - g l}), H.χ y ∈ R₁ := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨l, m, hm, -, rfl⟩
      · exact hE₁ (H.χ_mem y hy)
      · rw [WeightIdeal.character_sub, div_eq_mul_inv]
        exact R₁.mul_mem (hE₁ (H.χ_mem m hm)) (hgl l).2.2
    | zero => rw [H.χ_zero]; exact R₁.one_mem
    | add y y' _ _ hy hy' => rw [H.χ_add]; exact R₁.mul_mem hy hy'
  have hQ : ∀ x ∈ torificChartMonoid (positiveOrthant H.s) H.wt g, H.χ x ∈ R₁ := by
    rintro x ⟨n, hn, hx⟩
    apply WeightIdealProduct.mem_of_pow_mem_of_integrallyClosed hN₁ hn
    rw [← WeightIdeal.character_nsmul]
    exact hcl _ hx
  have hA₁ : A' ≤ R₁ := by
    apply Algebra.adjoin_le
    rintro _ (hy | ⟨x, hx, rfl⟩)
    · exact hE₁ (WeightIdeal.weightZeroPart_le E hy)
    · exact hQ x hx
  have hB₁R₁ : away A' s₁ ≤ R₁ := by
    apply Algebra.adjoin_le
    rintro _ (hy | hy)
    · exact hA₁ hy
    · rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact inv_mem_of_dominates hdom (hA₁ hs₁) (hLoc.1 (hB₁ (InvariantChartLocalization.inv_mem_away _ _)))
  have hB₂R₁ : away (away A' s₁) x₀ ≤ R₁ := by
    apply Algebra.adjoin_le
    rintro _ (hy | hy)
    · exact hB₁R₁ hy
    · rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact inv_mem_of_dominates hdom (hE₁ hx₀) (hLoc.1 (InvariantChartLocalization.inv_mem_away _ _))
  exact hR₁R (hN₁ z (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.isIntegral_of_le hB₂R₁ hz))

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid

import Foliation.AllRanks.Global.Stages.ChartIdealDivisibility
import Foliation.AllRanks.Global.Stages.ZigzagStepStatements
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution AnyUniverse Stages

universe u

private theorem spow_neg_mul_pow {M : Type*} [CommRing M] {r : ℕ} (c : BlowupChartData M r) (n : ℕ) :
    c.radicalZpow (-(n : ℤ)) * c.radical ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [BlowupChartData.radicalZpow]
  · have hneg : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
    have hsi : c.radicalInv * c.radical = 1 := by
      unfold BlowupChartData.radicalInv BlowupChartData.radical
      rw [mul_comm]
      exact IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _ |>.trans (by simp [IsLocalization.mk'_self])
    simp only [BlowupChartData.radicalZpow, hneg, if_false, neg_neg, Int.toNat_natCast]
    rw [← mul_pow, hsi, one_pow]

private theorem chartRelations_le_ker {M : Type*} [CommRing M] {r : ℕ} (c : BlowupChartData M r) (Δ : DerivationDatum M)
    {T1 : Type*} [CommRing T1] [IsDomain T1] (φ : M →+* T1) (π1 : c.chartRing →+* T1) (y0 : T1) (hy0 : y0 ≠ 0)
    (h1 : ∀ f, π1 (algebraMap M c.chartRing f) = φ f) (h2 : π1 c.radicalInChart = y0) (hR : Δ.ideal ≤ RingHom.ker φ) :
    c.chartIdeal Δ ≤ RingHom.ker π1 := by
  refine Ideal.span_le.mpr ?_
  rintro m ⟨f, hf, hm⟩
  have hfm : m * c.radicalInChart ^ c.denominator = algebraMap M c.chartRing f := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hm, Subalgebra.coe_algebraMap]
    show c.toAdjoinRadicalAway f * c.radicalZpow (-(c.denominator : ℤ)) * c.radical ^ c.denominator = c.toAdjoinRadicalAway f
    rw [mul_assoc, spow_neg_mul_pow, mul_one]
  have hz : π1 m * y0 ^ c.denominator = 0 := by
    rw [← h2, ← map_pow, ← map_mul, hfm, h1]
    exact RingHom.mem_ker.mp (hR hf)
  show π1 m = 0
  rcases mul_eq_zero.mp hz with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff'.mp h).1 hy0

theorem isChartTransform_of_blowupChartData {T T1 : Type u} [CommRing T] [CommRing T1] [IsDomain T1] (io : T →+* T1)
    (n0 : ℕ) (v : List ℚ) (w N : ℕ) (D : PointedDatum.{u, u} T) (hD : D.IsDatumWithIdealInKer) (g : D.M)
    (hg : IsUnit ((io.comp D.π) g))
    (Dg : Fin D.Δ.rank → IntDerivation (Localization.Away g))
    (hcg : D.Δ.CompatibleDerivations (algebraMap D.M (Localization.Away g)) Dg) (vc : List ℚ)
    (hE : EquivInvariantPair (D.n, vc) (n0, v)) (c : BlowupChartData (Localization.Away g) D.Δ.rank)
    (hc : c.ChartHypotheses (D.Δ.baseChange (algebraMap D.M (Localization.Away g)) Dg) rfl vc)
    (hw : c.denominator = w) (hN : c.exponent = N) (y0 : T1) (hy0 : y0 ≠ 0)
    (hF : y0 ^ (w * N) = IsLocalization.Away.lift (S := Localization.Away g) g hg c.radicand)
    (hdiv : GradedIdealsMapIntoPowers c (IsLocalization.Away.lift (S := Localization.Away g) g hg) y0) :
    ∃ (Dt : Fin D.Δ.rank → IntDerivation c.AdjoinRadicalAway) (D1c : DerivationDatum c.chartRing) (π1 : c.chartRing →+* T1),
      c.IsActionExtension (D.Δ.baseChange (algebraMap D.M (Localization.Away g)) Dg) rfl Dt ∧
      c.IsChartDatum (D.Δ.baseChange (algebraMap D.M (Localization.Away g)) Dg) rfl Dt D1c ∧
      D1c.IsLieDatum ∧
      (∀ f, π1 (algebraMap (Localization.Away g) c.chartRing f) =
        IsLocalization.Away.lift (S := Localization.Away g) g hg f) ∧
      π1 c.radicalInChart = y0 ∧ (⟨c.chartRing, D1c, D.n, π1⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer ∧
      IsChartTransform io n0 v w N D y0 ⟨c.chartRing, D1c, D.n, π1⟩ := by
  classical
  set φ : Localization.Away g →+* T1 := IsLocalization.Away.lift (S := Localization.Away g) g hg
  obtain ⟨⟨Dt, hDt⟩, -, -⟩ := AnyUniverse.fieldsExtendUniquelyToChart (D.Δ.baseChange (algebraMap D.M (Localization.Away g)) Dg) rfl c vc hc
  obtain ⟨⟨D1c, hC, hD1⟩, -⟩ := AnyUniverse.blowupChartIsDatum (D.Δ.baseChange (algebraMap D.M (Localization.Away g)) Dg) rfl c vc hc Dt hDt
  have hF' : y0 ^ (c.denominator * c.exponent) = φ c.radicand := by rw [hw, hN]; exact hF
  obtain ⟨π1, h1, h2⟩ := exists_chartMap_of_gradedIdealsMapIntoPowers c φ y0 hy0 hF' (map_mem_span_pow_of_gradedIdealsMapIntoPowers c φ y0 hdiv)
  have hφ : ∀ f : D.M, φ (algebraMap D.M (Localization.Away g) f) = io (D.π f) := fun f => by
    simp [φ, IsLocalization.Away.lift, IsLocalization.lift_eq]
  have hR : (D.Δ.baseChange (algebraMap D.M (Localization.Away g)) Dg).ideal ≤ RingHom.ker φ := by
    show D.Δ.ideal.map (algebraMap D.M (Localization.Away g)) ≤ RingHom.ker φ
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have h0 : D.π f = 0 := RingHom.mem_ker.mp (hD.2 hf)
    show φ (algebraMap D.M (Localization.Away g) f) = 0
    rw [hφ, h0, map_zero]
  have hok : D1c.ideal ≤ RingHom.ker π1 := by
    obtain ⟨-, -, -, hRR⟩ := hC
    rw [hRR]
    exact chartRelations_le_ker c _ φ π1 y0 hy0 h1 h2 hR
  refine ⟨Dt, D1c, π1, hDt, hC, hD1, h1, h2, ⟨hD1, hok⟩, rfl, g, Dg, hg, hcg, vc, c, hE, hc, hw, hN,
    Dt, D1c, RingEquiv.refl _, rfl, hDt, hC, ?_, ?_, ?_, ?_⟩
  · intro i f
    rfl
  · simp
  · intro f
    simp only [RingEquiv.refl_apply]
    rw [h1, hφ]
  · simpa using h2

end Foliation.AllRanks.Global.Stages

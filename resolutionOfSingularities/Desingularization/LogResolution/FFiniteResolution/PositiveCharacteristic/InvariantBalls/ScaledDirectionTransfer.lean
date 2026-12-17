import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PureTranscendentalConstantCoeff
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k : Type u} [Field k]

theorem scaledDirectionTransfers_of_powerSeriesMapProperties (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : ScaledDirectionTransfers k := by
  intro K _ _ Kc KU KB _ _ _ _ _ _ ι υ _ _ ic μ κ w jc jU αc αU αB θ e z M u hVc hVU hj hαc hhom hU hBx hθ
    hz hu hMμ hM0 hak has
  intro v
  have hμ0 : ∀ b, μ b ≠ 0 := hVc.1.ne_zero
  have hαU : IsConstantCoeffSection αU := isConstantCoeffSection_of_isPureTranscendentalBy hB ic μ κ w hVc hVU αU
    (fun f => by rw [← coeff_zero_eq_constantCoeff_apply, hU.1, coeff_zero_eq_constantCoeff_apply, hαc])
    (fun b => by rw [← coeff_zero_eq_constantCoeff_apply, hU.1, coeff_zero_eq_constantCoeff_apply, hαc])
    (fun a => by rw [hU.2 a, constantCoeff_C])
  have hθM : ∀ b, IsConstantCoeffSection (θ b) := fun b => isConstantCoeffSection_of_isPureTranscendentalBy hB ic μ κ w hVc hVU (θ b)
    (fun f => by rw [(hθ b).1 f, constantCoeff_C])
    (fun b' => by rw [(hθ b).2.2.1 b']; split_ifs <;> simp)
    (fun a => by rw [(hθ b).2.1 a, constantCoeff_C])
  let a : PowerSeriesHom k KU Unit := ((rescaleAlgHom fun _ : Unit => u).restrictScalars (⊥ : Subfield k)).comp αU
  have haf : (⇑a) = rescaleFamily (fun _ => u) αU := funext fun f => by
    simp [a, rescaleFamily, rescaleAlgHom_apply]
  have haM : IsConstantCoeffSection a := fun f => by
    rw [haf, rescaleFamily, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply, hαU]
  have hak' : Preserves a z := by rw [haf]; exact hak
  choose U hUz hU1 hUe using fun b => has _ (hMμ b)
  have hone : IsUnitIn z 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hinv : ∀ b, HasCoeffsIn (z : Set KU) (U b)⁻¹ ∧ U b * (U b)⁻¹ = 1 := fun b =>
    hA.coefIn_inv (R := z) (hUz b) (by rw [hU1]; exact hone)
  let c : ι → MvPowerSeries Unit KU := fun b => (U b)⁻¹ - 1
  have hc0 : ∀ b, constantCoeff (c b) = 0 := fun b => by
    simp only [c, map_sub, MvPowerSeries.constantCoeff_inv, hU1, inv_one, map_one, sub_self]
  have hcz : ∀ b, HasCoeffsIn (z : Set KU) (c b) := fun b d => by
    simp only [c, map_sub, coeff_one]
    refine sub_mem ((hinv b).1 d) ?_
    split_ifs
    · exact one_mem z
    · exact zero_mem z
  obtain ⟨Φ, hΦ, hΦx, hΦy, hΦz⟩ := exists_isConstantCoeffSection_scaled_on_list hA hB a haM θ hθM c hc0 (fun b => κ (μ b))
    (fun b b' => (hθ b).2.2.1 b') Finset.univ.toList (Finset.nodup_toList _)
  have hΦy' : ∀ b, Φ (κ (μ b)) = C (κ (μ b)) := fun b => by
    rw [hΦy, if_pos (Finset.mem_toList.mpr (Finset.mem_univ b))]
    change a (κ (μ b)) * (1 + ((U b)⁻¹ - 1)) = _
    rw [haf, hUe, add_sub_cancel, mul_assoc, (hinv b).2, mul_one]
  have hΦic : ∀ f, Φ (κ (ic f)) = a (κ (ic f)) := fun f => hΦx _ fun b => (hθ b).1 f
  have hΦw : ∀ a', Φ (w a') = C (w a') := fun a' => by
    rw [hΦx _ fun b => (hθ b).2.1 a', haf, rescaleFamily, hU.2 a', rescale_C]
  let Ψ : KU →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit KB :=
    ((rescaleAlgHom fun _ : Unit => v).restrictScalars (⊥ : Subfield k)).comp (αB.comp (jU.restrictScalars (⊥ : Subfield k)))
  have hΨ : ∀ f, Ψ f = rescaleFamily (fun _ => v) αB (jU f) := fun f => by
    simp [Ψ, rescaleFamily, rescaleAlgHom_apply]
  let Mp : MvPowerSeries Unit KU →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit KB :=
    Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (MvPowerSeries.map (jU : KU →+* KB))
  have hPsiEqComp : Ψ = Mp.comp Φ := by
    refine algHom_ext_of_isPureTranscendentalBy hB ic μ κ w hVc hVU Ψ (Mp.comp Φ) (fun f => ?_) (fun b => ?_) (fun a' => ?_)
    · rw [hΨ, AlgHom.comp_apply, hΦic, hj, haf]
      refine MvPowerSeries.ext fun d => ?_
      have := coeff_rescaleFamily_map_mul_eq ic μ κ jc jU hj αc αU αB e u hμ0 hhom hU.1 hBx.1 f 0 d
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, map_one] at this
      rw [this]
      rfl
    · have h1 := hBx.2 (Sum.inl b)
      simp only [Sum.elim_inl] at h1
      rw [hΨ, AlgHom.comp_apply, hΦy', rescaleFamily, h1, rescale_C]
      simp [Mp]
    · have h1 := hBx.2 (Sum.inr a')
      simp only [Sum.elim_inr] at h1
      rw [hΨ, AlgHom.comp_apply, hΦw, rescaleFamily, h1, rescale_C]
      simp [Mp]
  have hΨM : ∀ f, rescaleFamily (fun _ => v) αB (jU f) = MvPowerSeries.map (jU : KU →+* KB) (Φ f) := fun f => by
    rw [← hΨ, hPsiEqComp]; rfl
  obtain ⟨hΦk, hΦm, hΦn⟩ := hΦz z hak' hcz (fun b => (hθ b).2.2.2.1)
  have hmapz : ∀ F : MvPowerSeries Unit KU, HasCoeffsIn (z : Set KU) F →
      HasCoeffsIn ((z.map jU : Subalgebra k KB) : Set KB) (MvPowerSeries.map (jU : KU →+* KB) F) := fun F hF d => by
    rw [MvPowerSeries.coeff_map]; exact ⟨_, hF d, rfl⟩
  have hone' : HasCoeffsIn (z : Set KU) (1 : MvPowerSeries Unit KU) := by
    have := hasCoeffsIn_C (σ := Unit) z (one_mem z); rwa [map_one] at this
  have hps : ∀ b, (∏ b', μ b' ^ (Pi.single b (1:ℤ) : ι → ℤ) b') = μ b := fun b => by
    rw [Finset.prod_eq_single b (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb', zpow_zero])
      (fun h => absurd (Finset.mem_univ b) h), Pi.single_eq_same, zpow_one]
  have h3eq : ∀ b, rescaleFamily (fun _ => v) αB (jc (μ b)) =
      C (jc (μ b)) * MvPowerSeries.map (jU : KU →+* KB) (U b) := fun b => by
    refine MvPowerSeries.ext fun d => ?_
    have h0 := coeff_rescaleFamily_map_mul_eq ic μ κ jc jU hj αc αU αB e u hμ0 hhom hU.1 hBx.1 1 (Pi.single b 1) d
    simp only [hps, map_one, one_mul] at h0
    have h1 : coeff d (rescaleFamily (fun _ => v) αB (jc (μ b))) * jU (κ (μ b)) =
        jU (coeff d (rescaleFamily (fun _ => u) αU (κ (μ b)))) * jc (μ b) := h0
    have hκμ : jU (κ (μ b)) ≠ 0 := by rw [map_ne_zero, map_ne_zero]; exact hμ0 b
    apply mul_right_cancel₀ hκμ
    rw [h1, hUe, coeff_C_mul, map_mul, coeff_C_mul, MvPowerSeries.coeff_map]
    simp only [RingHom.coe_coe]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    show HasCoeffsIn _ (rescaleFamily (fun _ => v) αB (jU f))
    rw [hΨM]; exact hmapz _ (hΦk f hf)
  · intro m hm
    obtain ⟨N, hNz, hN0, hNe, -⟩ := hΦm m (fun b => (hθ b).2.2.2.2 m hm)
    obtain ⟨Um, hUmz, hUm1, hUme⟩ := has m hm
    refine ⟨MvPowerSeries.map (jU : KU →+* KB) (Um * (1 + N)),
      hmapz _ (hasCoeffsIn_mul hA z hUmz (fun d => by rw [map_add]; exact add_mem (hone' d) (hNz d))), ?_, ?_⟩
    · rw [MvPowerSeries.constantCoeff_map, map_mul, map_add, map_one, hUm1, hN0]; simp
    · rw [hΨM, hNe, haf, hUme]; simp only [map_mul, MvPowerSeries.map_C, RingHom.coe_coe]; ring
  · intro b
    exact ⟨MvPowerSeries.map (jU : KU →+* KB) (U b), hmapz _ (hUz b),
      by rw [MvPowerSeries.constantCoeff_map, hU1, map_one], h3eq b⟩
  · intro hvis
    by_cases hcase : ∃ b, ∃ d : Unit →₀ ℕ, d ≠ 0 ∧ IsUnitIn z (coeff d (U b))
    · obtain ⟨b, d, hd, hub⟩ := hcase
      refine ⟨d, hd, Or.inr ⟨jc (μ b), Or.inr ⟨b, rfl⟩, ?_⟩⟩
      rw [h3eq b, coeff_C_mul, MvPowerSeries.coeff_map,
        mul_div_cancel_left₀ _ ((map_ne_zero jc).mpr (hμ0 b))]
      exact isUnitIn_map jU hub
    · push Not at hcase
      have hcn : ∀ b, HasCoeffsIn (nonUnitsIn z) (c b) := fun b => by
        have h1 : HasCoeffsIn (nonUnitsIn z) (1 - U b) := fun d => by
          by_cases hd : d = 0
          · subst hd
            rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_one, hU1,
              sub_self]
            exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
          · rw [map_sub, coeff_one, if_neg hd, zero_sub]
            exact neg_mem_nonUnitsIn hz ⟨hUz b d, hcase b d hd⟩
        have : c b = (U b)⁻¹ * (1 - U b) := by
          simp only [c]; rw [mul_sub, mul_one, mul_comm _ (U b), (hinv b).2]
        rw [this]; exact hasCoeffsIn_nonUnitsIn_mul hA z hz (hinv b).1 h1
      obtain ⟨d, hd, h | h⟩ := hvis
      · obtain ⟨f, hf, hfu⟩ := h
        refine ⟨d, hd, Or.inl ⟨jU f, ⟨f, hf, rfl⟩, ?_⟩⟩
        rw [hΨM, MvPowerSeries.coeff_map]
        have := isUnitIn_add_of_mem_nonUnitsIn hz hfu (hΦn hz hcn f hf d)
        rw [map_sub, haf, add_sub_cancel] at this
        exact isUnitIn_map jU this
      · obtain ⟨m, hm, hmu⟩ := h
        obtain ⟨N, hNz, hN0, hNe, hNn⟩ := hΦm m (fun b => (hθ b).2.2.2.2 m hm)
        obtain ⟨Um, hUmz, hUm1, hUme⟩ := has m hm
        have hm0 := hM0 m hm
        refine ⟨d, hd, Or.inr ⟨jU m, Or.inl ⟨m, hm, rfl⟩, ?_⟩⟩
        rw [hΨM, MvPowerSeries.coeff_map, RingHom.coe_coe, ← map_div₀]
        apply isUnitIn_map jU
        rw [hUme, coeff_C_mul, mul_div_cancel_left₀ _ hm0] at hmu
        have e1 : coeff d (Φ m) / m = coeff d Um + coeff d (Um * N) := by
          rw [hNe, haf, hUme, mul_assoc, coeff_C_mul, mul_div_cancel_left₀ _ hm0, mul_add, mul_one, map_add]
        rw [e1]; exact isUnitIn_add_of_mem_nonUnitsIn hz hmu (hasCoeffsIn_nonUnitsIn_mul hA z hz hUmz (hNn hz hcn) d)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers

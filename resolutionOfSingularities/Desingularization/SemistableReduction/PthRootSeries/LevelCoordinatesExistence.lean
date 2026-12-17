import Desingularization.SemistableReduction.PthRootSeries.TaylorMapHypotheses
import Desingularization.SemistableReduction.PthRootSeries.FrobeniusSubst
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

theorem nonempty_levelCoordinates_of_isIntegralCoordinateSystem (H : TaylorMapHypotheses β T p) (i : Fin j) (N : ℕ) (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : IsIntegralCoordinateSystem T i p N c) : Nonempty (LevelCoordinates T i p N) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  obtain ⟨m₀, hκ0, hbd⟩ := exists_coord_bounding_hasseDerivAlong H i N c hc
  set κ := constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀)) with hκ
  have hc' : HasSubst c := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero c hc.1.1
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1.1 m).2
  let Φ := substIntegralAlgHom c hc'
  have hΦ : ∀ G, Φ G = subst c (integralSeriesInclusion G) := substIntegralAlgHom_apply c hc'
  have hΦOI : ∀ G, IsIntegralInLevel T i p N (Φ G) := fun G => by rw [hΦ]; exact hc.2.1 _ (coeffsNormLeOne_integralSeriesInclusion G)
  have hΦinj : Function.Injective Φ := by
    intro G G' h
    rw [hΦ, hΦ] at h
    apply integralSeriesInclusion_injective
    have h2 : subst c (integralSeriesInclusion G - integralSeriesInclusion G') = 0 := by rw [subst_sub hc', h, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_subst_eq_zero_of_isCoeffwiseInjectiveSubst hc.1
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBdd_of_coeffsNormLeOne (coeffsNormLeOne_integralSeriesInclusion G)) (isBdd_of_coeffsNormLeOne (coeffsNormLeOne_integralSeriesInclusion G'))) h2)
  have hvOI : ∀ f, IsIntegralInLevel T i p N f → IsIntegralInLevel T i p N (κ⁻¹ • hasseDerivAlong T i (p ^ N) f) := by
    intro f hf
    refine ⟨fun I => ?_, isKilledByHasseDerivs_smul i _ _ (isKilledByHasseDerivs_hasseDerivAlong H.isTaylor H.uniq i N f hf.2)⟩
    rw [coeff_smul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hbd f hf I) (norm_nonneg _)
  let v : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₗ[integers P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
    { toFun := fun x => κ⁻¹ • hasseDerivAlong T i (p ^ N) x
      map_add' := fun x y => by simp only [hasseDerivAlong_add, smul_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [smul_integers_eq_coe_smul, hasseDerivAlong_smul, smul_integers_eq_coe_smul, smul_comm] }
  have hv : ∀ a, v (Φ a) ∈ Set.range Φ := by
    intro a
    obtain ⟨g, hg, hge⟩ := hc.2.2 _ (hvOI _ (hΦOI a))
    obtain ⟨G, rfl⟩ := exists_integralSeriesInclusion_eq_of_coeffsNormLeOne hg
    exact ⟨G, by rw [hΦ]; exact hge.symm⟩
  have hleib : ∀ a b, v (Φ a * Φ b) = Φ a * v (Φ b) + Φ b * v (Φ a) := by
    intro a b
    show κ⁻¹ • hasseDerivAlong T i (p ^ N) (Φ a * Φ b) =
      Φ a * (κ⁻¹ • hasseDerivAlong T i (p ^ N) (Φ b)) + Φ b * (κ⁻¹ • hasseDerivAlong T i (p ^ N) (Φ a))
    rw [hasseDerivAlong_mul_of_isKilledByHasseDerivs H.isTaylor.1 i _ hq (hΦOI a).2 (hΦOI b).2, smul_add, mul_smul_comm, mul_smul_comm,
      mul_comm (hasseDerivAlong T i (p ^ N) (Φ a)) (Φ b), add_comm]
  obtain ⟨d, hd⟩ := exists_derivation_of_injective_of_leibniz Φ hΦinj v hv hleib
  have hdit : ∀ k a, Φ (d^[k] a) = (κ⁻¹ ^ k) • (hasseDerivAlong T i (p ^ N))^[k] (Φ a) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', hd, ih, Function.iterate_succ_apply']
      show κ⁻¹ • hasseDerivAlong T i (p ^ N) _ = _
      rw [hasseDerivAlong_smul, smul_smul, pow_succ, mul_comm]
  have hdp : ∀ a, d^[p] a = 0 := fun a => hΦinj (by
    rw [hdit, iterate_char_hasseDerivAlong_char_pow_eq_zero H.isTaylor H.uniq, smul_zero, map_zero])
  have hΦX : ∀ m, Φ (X m) = c m := fun m => by rw [hΦ, integralSeriesInclusion_X, subst_X hc']
  have hΦc : ∀ G, constantCoeff (integralSeriesInclusion G) = constantCoeff (Φ G) := fun G => by
    rw [hΦ, constantCoeff_subst_of_constantCoeff_eq_zero hc0]
  have hunit : IsUnit (d (X m₀)) := by
    rw [isUnit_iff_norm_constantCoeff_eq_one, hΦc, hd]
    show ‖constantCoeff (κ⁻¹ • hasseDerivAlong T i (p ^ N) (Φ (X m₀)))‖ = 1
    rw [hΦX, ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply, ← hκ,
      inv_mul_cancel₀ hκ0, norm_one]
  obtain ⟨h, w, hvh, hh0, hw0, hwm, hker, hinj, hdec⟩ := H.nil (integers P) (Fin j) d m₀ hdp hunit
  obtain ⟨hsurj, -, -, Λ, hΛ0, hΛ⟩ := subst_update_bijective_of_derivation_eq_one d m₀ h w hvh hh0 hw0 hwm hker hinj hdec
  set e' := Function.update w m₀ h with he'
  have he'0 : ∀ m, constantCoeff (e' m) = 0 := by
    intro m
    by_cases hm : m = m₀
    · rw [hm, he', Function.update_self, hh0]
    · rw [he', Function.update_of_ne hm, hw0]
  let ce : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => integralSeriesInclusion (e' m)
  have hce : IsCoeffwiseInjectiveSubst ce := by
    refine isCoeffwiseInjectiveSubst_of_leftInverse ce (fun m => integralSeriesInclusion (Λ m)) (fun m => ⟨coeffsNormLeOne_integralSeriesInclusion _, ?_⟩)
      (fun m => ⟨coeffsNormLeOne_integralSeriesInclusion _, ?_⟩) (fun m => ?_)
    · rw [constantCoeff_integralSeriesInclusion, he'0]; rfl
    · rw [constantCoeff_integralSeriesInclusion, hΛ0]; rfl
    · show subst (fun m => integralSeriesInclusion (Λ m)) (integralSeriesInclusion (e' m)) = X m
      rw [← integralSeriesInclusion_subst Λ hΛ0, hΛ, integralSeriesInclusion_X]
  have hce' : HasSubst ce := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero ce hce.1
  let e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => subst c (ce m)
  have heΦ : ∀ m, e m = Φ (e' m) := fun m => (hΦ _).symm
  have hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, subst e g = subst c (subst ce g) := fun g => by
    rw [subst_comp_subst_apply hce' hc']
  have hDΦ : ∀ G, hasseDerivAlong T i (p ^ N) (Φ G) = (κ : P) • (Φ (d G) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro G
    rw [hd]
    show _ = (κ : P) • ((κ⁻¹ : P) • hasseDerivAlong T i (p ^ N) (Φ G))
    rw [smul_smul, mul_inv_cancel₀ hκ0, one_smul]
  refine ⟨⟨e, m₀, κ, ⟨isCoeffwiseInjectiveSubst_subst hc.1 hce, fun g hg => ?_, fun f hf => ?_⟩, ?_, fun m hm => ?_,
    hκ0, hbd⟩⟩
  · rw [hsub]; exact hc.2.1 _ (coeffsNormLeOne_subst ce hce.1 g hg)
  · obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
    obtain ⟨G₁, rfl⟩ := exists_integralSeriesInclusion_eq_of_coeffsNormLeOne hG
    obtain ⟨F, rfl⟩ := hsurj G₁
    refine ⟨integralSeriesInclusion F, coeffsNormLeOne_integralSeriesInclusion F, ?_⟩
    rw [hsub, integralSeriesInclusion_subst e' he'0]
  · show hasseDerivAlong T i (p ^ N) (e m₀) = C κ
    rw [heΦ, hDΦ, he', Function.update_self, hvh, map_one, smul_eq_C_mul, mul_one]
  · have hwm' : e m = Φ (w m) := by rw [heΦ, he', Function.update_of_ne hm]
    have hdw : d (w m) = 0 := (hker (w m)).2 ⟨X m, by
      rw [subst_X (hasSubst_of_constantCoeff_zero hw0)]⟩
    rw [hwm']
    exact isKilledByHasseDerivs_succ_of_hasseDerivAlong_eq_zero H.isTaylor H.uniq i N _ (hΦOI _).2 (by rw [hDΦ, hdw, map_zero, smul_zero])

theorem isIntegralCoordinateSystem_succ_frobeniusSubst (H : TaylorMapHypotheses β T p) (i : Fin j) (N : ℕ) (L : LevelCoordinates T i p N) :
    IsIntegralCoordinateSystem T i p (N + 1) (fun m => subst L.e (frobeniusSubst (R := P) p L.m₀ m)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  have hF : HasSubst (frobeniusSubst (R := P) p L.m₀) := hasSubst_frobeniusSubst p hp.pos L.m₀
  have he : HasSubst L.e := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero L.e L.crd.1.1
  have he0 : ∀ m, constantCoeff (L.e m) = 0 := fun m => (L.crd.1.1 m).2
  have hcw : IsCoeffwiseInjectiveSubst (fun m => subst L.e (frobeniusSubst (R := P) p L.m₀ m)) :=
    isCoeffwiseInjectiveSubst_subst L.crd.1 (isCoeffwiseInjectiveSubst_frobeniusSubst p hp.pos L.m₀)
  have hcomp : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, subst (fun m => subst L.e (frobeniusSubst (R := P) p L.m₀ m)) g =
      subst L.e (subst (frobeniusSubst (R := P) p L.m₀) g) := fun g => by
    rw [subst_comp_subst_apply hF he]
  have hcomp_m : ∀ m, subst L.e (frobeniusSubst (R := P) p L.m₀ m) =
      if m = L.m₀ then L.e m ^ p else L.e m := by
    intro m
    unfold frobeniusSubst
    split_ifs with hm
    · rw [subst_pow he, subst_X he]
    · rw [subst_X he]
  refine ⟨hcw, fun g hg => ⟨coeffsNormLeOne_subst _ hcw.1 g hg, ?_⟩, fun f hf => ?_⟩
  · apply isKilledByHasseDerivs_subst T H.isTaylor.1 i _ _ (fun m => (hcw.1 m).2)
    intro m
    rw [hcomp_m]
    split_ifs with hm
    · exact isKilledByHasseDerivs_pow_char i N _ (isIntegralInLevel_of_isIntegralCoordinateSystem L.crd m).2
    · exact L.hW m hm
  · obtain ⟨hfN, hf0⟩ := isKilledByHasseDerivs_of_char_pow_succ H.isTaylor H.uniq i N f hf.2
    obtain ⟨G, hG, rfl⟩ := L.crd.2.2 f ⟨hf.1, hfN⟩
    have hDe : ∀ m, m ≠ L.m₀ → hasseDerivAlong T i (p ^ N) (L.e m) = 0 := fun m hm =>
      (isKilledByHasseDerivs_of_char_pow_succ H.isTaylor H.uniq i N _ (L.hW m hm)).2
    have hchain := hasseDerivAlong_subst T H.isTaylor.1 i (p ^ N) hq L.e he0 (fun m => (isIntegralInLevel_of_isIntegralCoordinateSystem L.crd m).2) G
    rw [Finset.sum_eq_single L.m₀ (fun m _ hm => by rw [hDe m hm, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), L.hH, hf0] at hchain
    have hpd : subst L.e (MvPowerSeries.pderiv (R := P) L.m₀ G) = 0 := by
      have hC : (C L.κ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≠ 0 := by simpa using L.hκ
      exact (mul_eq_zero.1 hchain.symm).resolve_right hC
    have hpdi : CoeffsNormLeOne (MvPowerSeries.pderiv (R := P) L.m₀ G) := fun I => by
      rw [coeff_pderiv, norm_mul]
      have h1 := IsUltrametricDist.norm_natCast_le_one P (I L.m₀ + 1)
      push_cast at h1
      exact mul_le_one₀ (hG _) (norm_nonneg _) h1
    have hpd0 := eq_zero_of_subst_eq_zero_of_isCoeffwiseInjectiveSubst L.crd.1 (isBdd_of_coeffsNormLeOne hpdi) hpd
    let g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun K => coeff (Finsupp.update K L.m₀ (p * K L.m₀)) G
    have hgc : ∀ K, coeff K g = coeff (Finsupp.update K L.m₀ (p * K L.m₀)) G := fun K => rfl
    have hGg : G = subst (frobeniusSubst (R := P) p L.m₀) g := by
      ext K
      rw [coeff_subst_frobeniusSubst p hp.pos]
      split_ifs with hdvd
      · rw [hgc]
        have hidx : Finsupp.update (Finsupp.update K L.m₀ (K L.m₀ / p)) L.m₀
            (p * (Finsupp.update K L.m₀ (K L.m₀ / p)) L.m₀) = K := by
          ext m
          by_cases hm : m = L.m₀
          · subst hm; simp [Nat.mul_div_cancel' hdvd]
          · rw [Finsupp.update_apply, if_neg hm, Finsupp.update_apply, if_neg hm]
        rw [hidx]
      · have hK0 : K L.m₀ ≠ 0 := fun h0 => hdvd (by rw [h0]; exact dvd_zero p)
        set K' := K - Finsupp.single L.m₀ 1 with hK'
        have hKK : K = K' + Finsupp.single L.m₀ 1 := by
          ext m; by_cases hm : m = L.m₀
          · subst hm; simp [hK']; omega
          · simp [hK', Finsupp.single_apply, Ne.symm hm]
        have := congrArg (coeff K') hpd0
        rw [coeff_pderiv, map_zero, ← hKK] at this
        have hne : ((K' L.m₀ + 1 : ℕ) : P) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff P p]
          intro hd; apply hdvd
          have : K L.m₀ = K' L.m₀ + 1 := by rw [hKK]; simp
          rw [this]; exact hd
        push_cast at hne
        exact (mul_eq_zero.1 this).resolve_right hne
    refine ⟨g, fun K => by rw [hgc]; exact hG _, ?_⟩
    rw [hcomp, ← hGg]

theorem nonempty_levelCoordinates (H : TaylorMapHypotheses β T p) (i : Fin j) : ∀ N, Nonempty (LevelCoordinates T i p N) := by
  have hc : ∀ N, ∃ c, IsIntegralCoordinateSystem T i p N c := by
    intro N
    induction N with
    | zero => exact ⟨_, isIntegralCoordinateSystem_zero_X T i p⟩
    | succ N ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨_, isIntegralCoordinateSystem_succ_frobeniusSubst H i N (nonempty_levelCoordinates_of_isIntegralCoordinateSystem H i N c hc).some⟩
  intro N
  obtain ⟨c, hc⟩ := hc N
  exact nonempty_levelCoordinates_of_isIntegralCoordinateSystem H i N c hc
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

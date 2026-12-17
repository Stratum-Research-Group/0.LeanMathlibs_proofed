import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ExtensionHypotheses
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FrobeniusDecomposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}

theorem level_of_coordinate (H : ExtensionHypotheses β T p) (i : Fin j) (N : ℕ) (c : Fin j → series j P)
    (hc : coordinateFunction T i p N c) : Nonempty (LevelData T i p N) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  obtain ⟨m₀, hκ0, hbd⟩ := residue_of_coordinate H i N c hc
  set κ := constantCoeff (divisor T i (p ^ N) (c m₀)) with hκ
  have hc' : HasSubst c := hasSubst_of_constantCoeff c hc.1.1
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1.1 m).2
  let Φ := comparisonHom c hc'
  have hΦ : ∀ G, Φ G = subst c (inclusionMap G) := substAlgHom_apply c hc'
  have hΦOI : ∀ G, orderIdeal T i p N (Φ G) := fun G => by rw [hΦ]; exact hc.2.1 _ (isIntegral_embedding G)
  have hΦinj : Function.Injective Φ := by
    intro G G' h
    rw [hΦ, hΦ] at h
    apply embedding_injective
    have h2 : subst c (inclusionMap G - inclusionMap G') = 0 := by rw [subst_sub hc', h, sub_self]
    exact sub_eq_zero.1 (subst_injective_of_isInjectiveSubst hc.1
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_sub (isIntegral_of_hasBoundedCoeffs (isIntegral_embedding G)) (isIntegral_of_hasBoundedCoeffs (isIntegral_embedding G'))) h2)
  have hvOI : ∀ f, orderIdeal T i p N f → orderIdeal T i p N (κ⁻¹ • divisor T i (p ^ N) f) := by
    intro f hf
    refine ⟨fun I => ?_, mem_ker_smul i _ _ (mem_ker_partialDeriv H.taylor_expansion H.uniq i N f hf.2)⟩
    rw [coeff_smul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hbd f hf I) (norm_nonneg _)
  let v : series j P →ₗ[baseRing P] series j P :=
    { toFun := fun x => κ⁻¹ • divisor T i (p ^ N) x
      map_add' := fun x y => by simp only [partialDeriv_add, smul_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [smul_mem_valuationRing, partialDeriv_smul, smul_mem_valuationRing, smul_comm] }
  have hv : ∀ a, v (Φ a) ∈ Set.range Φ := by
    intro a
    obtain ⟨g, hg, hge⟩ := hc.2.2 _ (hvOI _ (hΦOI a))
    obtain ⟨G, rfl⟩ := exists_embedding hg
    exact ⟨G, by rw [hΦ]; exact hge.symm⟩
  have hleib : ∀ a b, v (Φ a * Φ b) = Φ a * v (Φ b) + Φ b * v (Φ a) := by
    intro a b
    show κ⁻¹ • divisor T i (p ^ N) (Φ a * Φ b) =
      Φ a * (κ⁻¹ • divisor T i (p ^ N) (Φ b)) + Φ b * (κ⁻¹ • divisor T i (p ^ N) (Φ a))
    rw [partialDeriv_leibniz H.taylor_expansion.1 i _ hq (hΦOI a).2 (hΦOI b).2, smul_add, mul_smul_comm, mul_smul_comm,
      mul_comm (divisor T i (p ^ N) (Φ a)) (Φ b), add_comm]
  obtain ⟨d, hd⟩ := exists_pullback_derivation Φ hΦinj v hv hleib
  have hdit : ∀ k a, Φ (d^[k] a) = (κ⁻¹ ^ k) • (divisor T i (p ^ N))^[k] (Φ a) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', hd, ih, Function.iterate_succ_apply']
      show κ⁻¹ • divisor T i (p ^ N) _ = _
      rw [partialDeriv_smul, smul_smul, pow_succ, mul_comm]
  have hdp : ∀ a, d^[p] a = 0 := fun a => hΦinj (by
    rw [hdit, partialDeriv_iterate_char H.taylor_expansion H.uniq, smul_zero, map_zero])
  have hΦX : ∀ m, Φ (X m) = c m := fun m => by rw [hΦ, embedding_X, subst_X hc']
  have hΦc : ∀ G, constantCoeff (inclusionMap G) = constantCoeff (Φ G) := fun G => by
    rw [hΦ, constantCoeff_subst hc0]
  have hunit : IsUnit (d (X m₀)) := by
    rw [isUnit_iff_norm_eq_one, hΦc, hd]
    show ‖constantCoeff (κ⁻¹ • divisor T i (p ^ N) (Φ (X m₀)))‖ = 1
    rw [hΦX, ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply, ← hκ,
      inv_mul_cancel₀ hκ0, norm_one]
  obtain ⟨h, w, hvh, hh0, hw0, hwm, hker, hinj, hdec⟩ := H.nil (baseRing P) (Fin j) d m₀ hdp hunit
  obtain ⟨hsurj, -, -, Λ, hΛ0, hΛ⟩ := coordinate_nil d m₀ h w hvh hh0 hw0 hwm hker hinj hdec
  set e' := Function.update w m₀ h with he'
  have he'0 : ∀ m, constantCoeff (e' m) = 0 := by
    intro m
    by_cases hm : m = m₀
    · rw [hm, he', Function.update_self, hh0]
    · rw [he', Function.update_of_ne hm, hw0]
  let ce : Fin j → series j P := fun m => inclusionMap (e' m)
  have hce : ComparisonInjective ce := by
    refine isInjectiveSubst_of_leftInverse ce (fun m => inclusionMap (Λ m)) (fun m => ⟨isIntegral_embedding _, ?_⟩)
      (fun m => ⟨isIntegral_embedding _, ?_⟩) (fun m => ?_)
    · rw [constantCoeff_inclusion, he'0]; rfl
    · rw [constantCoeff_inclusion, hΛ0]; rfl
    · show subst (fun m => inclusionMap (Λ m)) (inclusionMap (e' m)) = X m
      rw [← embedding_subst Λ hΛ0, hΛ, embedding_X]
  have hce' : HasSubst ce := hasSubst_of_constantCoeff ce hce.1
  let e : Fin j → series j P := fun m => subst c (ce m)
  have heΦ : ∀ m, e m = Φ (e' m) := fun m => (hΦ _).symm
  have hsub : ∀ g : series j P, subst e g = subst c (subst ce g) := fun g => by
    rw [subst_comp_subst_apply hce' hc']
  have hDΦ : ∀ G, divisor T i (p ^ N) (Φ G) = (κ : P) • (Φ (d G) : series j P) := by
    intro G
    rw [hd]
    show _ = (κ : P) • ((κ⁻¹ : P) • divisor T i (p ^ N) (Φ G))
    rw [smul_smul, mul_inv_cancel₀ hκ0, one_smul]
  refine ⟨⟨e, m₀, κ, ⟨isInjectiveSubst_comp hc.1 hce, fun g hg => ?_, fun f hf => ?_⟩, ?_, fun m hm => ?_,
    hκ0, hbd⟩⟩
  · rw [hsub]; exact hc.2.1 _ (isIntegral_subst ce hce.1 g hg)
  · obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
    obtain ⟨G₁, rfl⟩ := exists_embedding hG
    obtain ⟨F, rfl⟩ := hsurj G₁
    refine ⟨inclusionMap F, isIntegral_embedding F, ?_⟩
    rw [hsub, embedding_subst e' he'0]
  · show divisor T i (p ^ N) (e m₀) = C κ
    rw [heΦ, hDΦ, he', Function.update_self, hvh, map_one, smul_eq_C_mul, mul_one]
  · have hwm' : e m = Φ (w m) := by rw [heΦ, he', Function.update_of_ne hm]
    have hdw : d (w m) = 0 := (hker (w m)).2 ⟨X m, by
      rw [subst_X (hasSubst_of_constantCoeff_zero hw0)]⟩
    rw [hwm']
    exact mem_ker_succ H.taylor_expansion H.uniq i N _ (hΦOI _).2 (by rw [hDΦ, hdw, map_zero, smul_zero])

theorem coordinate_succ (H : ExtensionHypotheses β T p) (i : Fin j) (N : ℕ) (L : LevelData T i p N) :
    coordinateFunction T i p (N + 1) (fun m => subst L.e (frobeniusEndomorphism (R := P) p L.m₀ m)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  have hF : HasSubst (frobeniusEndomorphism (R := P) p L.m₀) := hasSubst_frobeniusSubst p hp.pos L.m₀
  have he : HasSubst L.e := hasSubst_of_constantCoeff L.e L.crd.1.1
  have he0 : ∀ m, constantCoeff (L.e m) = 0 := fun m => (L.crd.1.1 m).2
  have hcw : ComparisonInjective (fun m => subst L.e (frobeniusEndomorphism (R := P) p L.m₀ m)) :=
    isInjectiveSubst_comp L.crd.1 (isInjectiveSubst_frobeniusSubst p hp.pos L.m₀)
  have hcomp : ∀ g : series j P, subst (fun m => subst L.e (frobeniusEndomorphism (R := P) p L.m₀ m)) g =
      subst L.e (subst (frobeniusEndomorphism (R := P) p L.m₀) g) := fun g => by
    rw [subst_comp_subst_apply hF he]
  have hcomp_m : ∀ m, subst L.e (frobeniusEndomorphism (R := P) p L.m₀ m) =
      if m = L.m₀ then L.e m ^ p else L.e m := by
    intro m
    unfold frobeniusEndomorphism
    split_ifs with hm
    · rw [subst_pow he, subst_X he]
    · rw [subst_X he]
  refine ⟨hcw, fun g hg => ⟨isIntegral_subst _ hcw.1 g hg, ?_⟩, fun f hf => ?_⟩
  · apply subst_eq_zero T H.taylor_expansion.1 i _ _ (fun m => (hcw.1 m).2)
    intro m
    rw [hcomp_m]
    split_ifs with hm
    · exact mem_ker_pow_char i N _ (coordinate_eq_zero_of_vanishing L.crd m).2
    · exact L.hW m hm
  · obtain ⟨hfN, hf0⟩ := mem_ker_of_succ H.taylor_expansion H.uniq i N f hf.2
    obtain ⟨G, hG, rfl⟩ := L.crd.2.2 f ⟨hf.1, hfN⟩
    have hDe : ∀ m, m ≠ L.m₀ → divisor T i (p ^ N) (L.e m) = 0 := fun m hm =>
      (mem_ker_of_succ H.taylor_expansion H.uniq i N _ (L.hW m hm)).2
    have hchain := derivative_subst T H.taylor_expansion.1 i (p ^ N) hq L.e he0 (fun m => (coordinate_eq_zero_of_vanishing L.crd m).2) G
    rw [Finset.sum_eq_single L.m₀ (fun m _ hm => by rw [hDe m hm, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), L.hH, hf0] at hchain
    have hpd : subst L.e (MvPowerSeries.pderiv (R := P) L.m₀ G) = 0 := by
      have hC : (C L.κ : series j P) ≠ 0 := by simpa using L.hκ
      exact (mul_eq_zero.1 hchain.symm).resolve_right hC
    have hpdi : IntegralityCondition (MvPowerSeries.pderiv (R := P) L.m₀ G) := fun I => by
      rw [coeff_pderiv, norm_mul]
      have h1 := IsUltrametricDist.norm_natCast_le_one P (I L.m₀ + 1)
      push_cast at h1
      exact mul_le_one₀ (hG _) (norm_nonneg _) h1
    have hpd0 := subst_injective_of_isInjectiveSubst L.crd.1 (isIntegral_of_hasBoundedCoeffs hpdi) hpd
    let g : series j P := fun K => coeff (Finsupp.update K L.m₀ (p * K L.m₀)) G
    have hgc : ∀ K, coeff K g = coeff (Finsupp.update K L.m₀ (p * K L.m₀)) G := fun K => rfl
    have hGg : G = subst (frobeniusEndomorphism (R := P) p L.m₀) g := by
      ext K
      rw [coeff_frobeniusSubst p hp.pos]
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

theorem isScalarTower (H : ExtensionHypotheses β T p) (i : Fin j) : ∀ N, Nonempty (LevelData T i p N) := by
  have hc : ∀ N, ∃ c, coordinateFunction T i p N c := by
    intro N
    induction N with
    | zero => exact ⟨_, coordinate_zero T i p⟩
    | succ N ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨_, coordinate_succ H i N (level_of_coordinate H i N c hc).some⟩
  intro N
  obtain ⟨c, hc⟩ := hc N
  exact level_of_coordinate H i N c hc
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

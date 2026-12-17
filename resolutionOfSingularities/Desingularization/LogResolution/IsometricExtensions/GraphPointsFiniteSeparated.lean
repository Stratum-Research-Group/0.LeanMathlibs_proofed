import Desingularization.LogResolution.IsometricExtensions.SubstitutionInjective
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem graphPointsFiniteSeparated {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : GraphPointsFiniteSeparated k p := by
  intro j P _ _ _ G β hHomogeneousPolydisc Kh γ l L _ _ hβK hl0 hl hγ0 hγ1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hPbig := hHomogeneousPolydisc.big
  have : IsAlgClosed P := hPbig.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)) with hW
  have hWA : IsIntegralNoConstant W := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) L.towT
  have hlg : l / γ < γ := by
    rw [div_lt_iff₀ hγ0]; nlinarith
  have hc0 : 0 ≤ l / γ := div_nonneg hl0.le hγ0.le
  have hc1 : l / γ < 1 := hlg.trans hγ1
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_norm_le_of_isArtinSchreierTower hp2 L.towT (l / γ) hc0 hc1
  obtain ⟨s₀, hs₀, hsep⟩ := exists_pos_le_norm_sub_of_isArtinSchreierTower L.towT
  refine ⟨ρ, s₀, hρ1, hs₀, fun H _ _ _ ι x hι hx => ?_⟩
  have : CharP H p := charP_of_injective_ringHom ι.injective p
  have hxm : ∀ m, ‖x m‖ ≤ l := fun m => (norm_le_pi_norm x m).trans hx
  obtain ⟨c0, hc0n⟩ := hPbig.onto (γ ^ 2) (by positivity)
  have hcn : ‖ι (G.ψ (algebraMap P G.O c0))‖ = γ ^ 2 := by
    rw [hι, G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (MvPowerSeries (Fin j) P) c0) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, hc0n]
  have hσ : IsIsometric L.σ := L.sig.1
  have hισ : IsIsometric (ι.comp L.σ) := fun a => by rw [RingHom.comp_apply, hι, hσ]
  have hs0 : ∀ m, constantCoeff (L.s m) = 0 := fun m => (L.s_inv m).1
  have hsH0 : ∀ m, constantCoeff (map (ι.comp L.σ) (L.s m)) = 0 := fun m => by
    rw [constantCoeff_map, hs0, map_zero]
  have hsHb : ∀ m I, ‖coeff I (map (ι.comp L.σ) (L.s m))‖ * γ ^ (2 * I.degree) ≤ γ :=
    fun m I => by rw [coeff_map, hισ]; exact L.s_le m I
  obtain ⟨hzb, hzs⟩ := evalTsum_subst_of_weighted_coeff_le hsH0 hγ0 hγ1.le hsHb hl0.le hl hcn hxm
  set z : Fin j → H := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (map (ι.comp L.σ) (L.s m)) with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun m => (hzb m).trans_lt hc1
  have hbd : ∀ (f : G.E →+* H), IsIsometric f → ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map f (G.taylor a)) := fun f hf a =>
    hasBoundedCoeffs_map f hf ⟨‖a‖, G.norm_coeff_taylor_le a⟩
  have hTσ : ∀ e, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → evalMapped ι W e = z → ∀ a,
      Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (G.taylor (L.σ a))) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (ι.comp L.σ) (G.taylor a)) := by
    intro e he hez a
    rw [L.sig.2.2 a, evalTsum_map_subst ι hι hWA (hasBoundedCoeffs_map L.σ hσ ⟨‖a‖, G.norm_coeff_taylor_le a⟩) he]
    change Desingularization.NonarchimedeanAnalysis.evalTsum (evalMapped ι W e) _ = _
    rw [hez, map_map]
  have hset : {e | ∃ T, L.IsGraphPoint ι x e T} = fiberInOpenPolydisc ι W z := by
    ext e
    constructor
    · rintro ⟨T, he, hez', -⟩; exact ⟨he, funext hez'⟩
    · rintro ⟨he, hez⟩
      exact ⟨evalTaylorRingHom ι hι G.taylor G.norm_coeff_taylor_le e he, he, fun m => congrFun hez m, fun a => rfl⟩
  refine ⟨fun e T hPt => ?_, ?_, fun hAC => ?_⟩
  rotate_left
  · rw [hset]; exact encard_fiberInOpenPolydisc_le_of_isArtinSchreierTower hp2 hι L.towT z
  · rw [hset]; exact encard_fiberInOpenPolydisc_eq_of_isArtinSchreierTower hι L.towT z hzD
  obtain ⟨he, hez', hT⟩ := hPt
  have hez : evalMapped ι W e = z := funext hez'
  have heρ : ∀ m, ‖e m‖ ≤ ρ := hρ H ι hι e he (fun m => by rw [hez]; exact hzb m)
  have hTι : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖ := fun a => by
    rw [hT a]
    have := norm_evalTsum_sub_constantCoeff_le (F := map ι (G.taylor a)) (norm_nonneg a)
      (fun I => by rw [coeff_map, hι]; exact G.norm_coeff_taylor_le a I) hρ0 hρ1 heρ
    rwa [constantCoeff_map, G.constantCoeff_taylor, mul_comm] at this
  have hTσ' : ∀ a, T (L.σ a) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (ι.comp L.σ) (G.taylor a)) := fun a => by
    rw [hT, hTσ e he hez a]
  refine ⟨(pi_norm_le_iff_of_nonneg hρ0).2 heρ, isIsometric_of_norm_sub_le T ι hι hρ1 hTι, hTι, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    apply apply_eq_of_norm_sub_le_of_forall_exists_pow_eq T ι hρ0 hρ1 hTι
    intro N
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos N)
    exact ⟨G.ψ (algebraMap P G.O d), by rw [← map_pow, ← map_pow, hd]⟩
  · intro m
    obtain ⟨b', hb'⟩ := RingHom.mem_fieldRange.1 (L.Kh_le (hβK m))
    have hsig : ∀ a, G.taylor (L.σ a) = subst W (map L.σ (G.taylor a)) := L.sig.2.2
    have hh0 : ∀ a, constantCoeff (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) = 0 := fun a => by
      rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]
    have hhs : ∀ a, subst (fun a => G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) (L.s a) = X a :=
      fun a => (L.s_inv a).2.2
    have hsh : ∀ a, subst L.s (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) = X a :=
      fun a => (L.s_inv a).2.1
    have hg : (fun a => G.taylor (L.σ (G.ψ (L.U a))) - C (L.σ (G.ψ (L.U a)))) =
        fun a => subst W (map L.σ (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a)))) := by
      funext a
      rw [map_sub, map_C, subst_sub hWA.hasSubst, subst_C, ← hsig]
    have heq : subst (fun a => subst W (map L.σ (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a)))))
        (L.tn m) = subst W (map L.σ (G.taylor b')) := by
      rw [← hg, ← L.tn_eq m, ← hb', hsig]
    have htn := eq_map_subst_of_subst_isArtinSchreierTower_eq hp2 L.towT L.σ hh0 hs0 hhs hsh heq
    rw [hT, ← hb', hTσ e he hez b', htn, map_map, map_subst (hasSubst_of_constantCoeff_zero hs0),
      hzs _ (hbd _ hισ b')]
  · intro m
    rw [hTσ' (G.ψ (L.U m))]
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, G.norm_coeff_taylor_le _⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
    have e1 : G.taylor (G.ψ (L.U m)) = C (G.ψ (L.U m)) + (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) := by
      ring
    rw [e1, map_add, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hzD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_map _ hισ hb), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      RingHom.comp_apply]
    congr 1
    rw [← hzs _ (hasBoundedCoeffs_map _ hισ hb), ← map_subst (hasSubst_of_constantCoeff_zero hs0),
      (L.s_inv m).2.1, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · intro a
    rw [hTσ' a]
    have := norm_evalTsum_sub_constantCoeff_le (F := map (ι.comp L.σ) (G.taylor a)) (norm_nonneg a)
      (fun I => by rw [coeff_map, hισ]; exact G.norm_coeff_taylor_le a I) hc0 hc1 hzb
    rwa [constantCoeff_map, G.constantCoeff_taylor, mul_comm, RingHom.comp_apply] at this
  · intro e' T' hPt' hne
    obtain ⟨he', hez'', -⟩ := hPt'
    exact hsep H ι hι e e' he he' (by rw [hez]; exact (funext hez'').symm) hne

end Desingularization.LogResolution.FiberSystems

import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberBijection
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem points_of_fiber {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : PointProperties k p := by
  intro j P _ _ _ G β hPropertyDatum Kh γ l L _ _ hβK hl0 hl hγ0 hγ1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hPbig := hPropertyDatum.big
  have : IsAlgClosed P := hPbig.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  set W : Fin j → series j G.E := fun m => G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)) with hW
  have hWA : baseRing W := baseRing_of_isTower (by omega : 1 ≤ p) L.towT
  have hlg : l / γ < γ := by
    rw [div_lt_iff₀ hγ0]; nlinarith
  have hc0 : 0 ≤ l / γ := div_nonneg hl0.le hγ0.le
  have hc1 : l / γ < 1 := hlg.trans hγ1
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := twist_radius hp2 L.towT (l / γ) hc0 hc1
  obtain ⟨s₀, hs₀, hsep⟩ := twist_separable L.towT
  refine ⟨ρ, s₀, hρ1, hs₀, fun H _ _ _ ι x hι hx => ?_⟩
  have : CharP H p := charP_of_injective_ringHom ι.injective p
  have hxm : ∀ m, ‖x m‖ ≤ l := fun m => (norm_le_pi_norm x m).trans hx
  obtain ⟨c0, hc0n⟩ := hPbig.onto (γ ^ 2) (by positivity)
  have hcn : ‖ι (G.ψ (algebraMap P G.O c0))‖ = γ ^ 2 := by
    rw [hι, G.iso]
    show supNorm (algebraMap P (MvPowerSeries (Fin j) P) c0) = _
    rw [algebraMap_powerSeries, supNorm_C, hc0n]
  have hσ : iso L.σ := L.sig.1
  have hισ : iso (ι.comp L.σ) := fun a => by rw [RingHom.comp_apply, hι, hσ]
  have hs0 : ∀ m, constantCoeff (L.s m) = 0 := fun m => (L.s_inv m).1
  have hsH0 : ∀ m, constantCoeff (map (ι.comp L.σ) (L.s m)) = 0 := fun m => by
    rw [constantCoeff_map, hs0, map_zero]
  have hsHb : ∀ m I, ‖coeff I (map (ι.comp L.σ) (L.s m))‖ * γ ^ (2 * I.degree) ≤ γ :=
    fun m I => by rw [coeff_map, hισ]; exact L.s_le m I
  obtain ⟨hzb, hzs⟩ := eval_subst_weighted hsH0 hγ0 hγ1.le hsHb hl0.le hl hcn hxm
  set z : Fin j → H := fun m => evalAt x (map (ι.comp L.σ) (L.s m)) with hz
  have hzD : IsInDomain z := fun m => (hzb m).trans_lt hc1
  have hbd : ∀ (f : G.E →+* H), iso f → ∀ a, IsBounded (map f (G.taylor a)) := fun f hf a =>
    isBounded_map f hf ⟨‖a‖, G.taylor_le a⟩
  have hTσ : ∀ e, IsInDomain e → eval ι W e = z → ∀ a,
      evalAt e (map ι (G.taylor (L.σ a))) = evalAt z (map (ι.comp L.σ) (G.taylor a)) := by
    intro e he hez a
    rw [L.sig.2.2 a, eval_subst ι hι hWA (isBounded_map L.σ hσ ⟨‖a‖, G.taylor_le a⟩) he]
    change evalAt (eval ι W e) _ = _
    rw [hez, map_map]
  have hset : {e | ∃ T, L.point ι x e T} = Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial.fiber ι W z := by
    ext e
    constructor
    · rintro ⟨T, he, hez', -⟩; exact ⟨he, funext hez'⟩
    · rintro ⟨he, hez⟩
      exact ⟨evalTaylor ι hι G.taylor G.taylor_le e he, he, fun m => congrFun hez m, fun a => rfl⟩
  refine ⟨fun e T hPt => ?_, ?_, fun hAC => ?_⟩
  rotate_left
  · rw [hset]; exact twist_card hp2 hι L.towT z
  · rw [hset]; exact twist_card_eq hι L.towT z hzD
  obtain ⟨he, hez', hT⟩ := hPt
  have hez : eval ι W e = z := funext hez'
  have heρ : ∀ m, ‖e m‖ ≤ ρ := hρ H ι hι e he (fun m => by rw [hez]; exact hzb m)
  have hTι : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖ := fun a => by
    rw [hT a]
    have := norm_eval_sub_const (F := map ι (G.taylor a)) (norm_nonneg a)
      (fun I => by rw [coeff_map, hι]; exact G.taylor_le a I) hρ0 hρ1 heρ
    rwa [constantCoeff_map, G.taylor_coeff, mul_comm] at this
  have hTσ' : ∀ a, T (L.σ a) = evalAt z (map (ι.comp L.σ) (G.taylor a)) := fun a => by
    rw [hT, hTσ e he hez a]
  refine ⟨(pi_norm_le_iff_of_nonneg hρ0).2 heρ, bijective_of_close T ι hι hρ1 hTι, hTι, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    apply eq_of_roots T ι hρ0 hρ1 hTι
    intro N
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos N)
    exact ⟨G.ψ (algebraMap P G.O d), by rw [← map_pow, ← map_pow, hd]⟩
  · intro m
    obtain ⟨b', hb'⟩ := RingHom.mem_fieldRange.1 (L.Kh_le (hβK m))
    have hsig : ∀ a, G.taylor (L.σ a) = subst W (map L.σ (G.taylor a)) := L.sig.2.2
    have hh0 : ∀ a, constantCoeff (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) = 0 := fun a => by
      rw [map_sub, G.taylor_coeff, constantCoeff_C, sub_self]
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
    have htn := subst_formal hp2 L.towT L.σ hh0 hs0 hhs hsh heq
    rw [hT, ← hb', hTσ e he hez b', htn, map_map, map_subst (hasSubst_of_constantCoeff_zero hs0),
      hzs _ (hbd _ hισ b')]
  · intro m
    rw [hTσ' (G.ψ (L.U m))]
    have hb : IsBounded (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) :=
      hasBoundedCoeffs_sub ⟨_, G.taylor_le _⟩ (hasBoundedCoeffs_C _)
    have e1 : G.taylor (G.ψ (L.U m)) = C (G.ψ (L.U m)) + (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) := by
      ring
    rw [e1, map_add, map_C, eval_add hzD (hasBoundedCoeffs_C _) (isBounded_map _ hισ hb), eval_C,
      RingHom.comp_apply]
    congr 1
    rw [← hzs _ (isBounded_map _ hισ hb), ← map_subst (hasSubst_of_constantCoeff_zero hs0),
      (L.s_inv m).2.1, map_X, eval_X]
  · intro a
    rw [hTσ' a]
    have := norm_eval_sub_const (F := map (ι.comp L.σ) (G.taylor a)) (norm_nonneg a)
      (fun I => by rw [coeff_map, hισ]; exact G.taylor_le a I) hc0 hc1 hzb
    rwa [constantCoeff_map, G.taylor_coeff, mul_comm, RingHom.comp_apply] at this
  · intro e' T' hPt' hne
    obtain ⟨he', hez'', -⟩ := hPt'
    exact hsep H ι hι e e' he he' (by rw [hez]; exact (funext hez'').symm) hne

end Desingularization.SemistableReduction.RegularModels.HullDynamics

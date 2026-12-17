import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerLevelConstruction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem tower_spec {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : GlobalFrames.BreaksDeckGroup k p) (hQuotientTower : quotientTower k p) (hQuotientPropertyDatum : quotientPropertyDatum k p) (hFE : fiberExtension k p)
    (hTL : towerOfExtensions.{u} p) (hSigmaExtension : sigmaExtension k p) (hLI : LatticeInfimum.{u}) (hLC : GlobalFrames.IsLinearlyCompact.{u})
    (hN : NewtonPolygon.{u}) : TowerOutput k p := by
  intro j P _ _ _ G β hβ
  classical
  right
  have hbig := hβ.big
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hbig.sph
  haveI : CharP P p := charP_polynomial k
  haveI : IsAlgClosed P := hbig.ac
  have hmaxi : IsMaximallyComplete P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  choose nxt wn rn htw hwn hlin using fun S : TowerLevel k p G β => level_succ_spec G hBD hQuotientTower hQuotientPropertyDatum hFE hTL S
  let sq : ℕ → TowerLevel k p G β := fun n => nxt^[n] (initialTowerLevel G β hβ)
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have hw : ∀ n m, ((sq (n + 1)).w m : series j P) =
      subst (fun a => ((sq n).w a : series j P)) (wn (sq n) m : series j P) := fun n m => by
    rw [hsq]; exact hwn _ m
  have hTs : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : series j P) = 0 := fun n m => ((hTs n).1.1 m).2
  obtain ⟨⟨c, hc0, hc⟩, hd⟩ := seq_spec G hTL hβ sq (fun n => wn (sq n)) hw
    (fun n => hlin (sq n)) (linearPart_level_zero G β hβ)
  choose σ hσ hdeg using fun n => (hSigmaExtension j P G hbig (sq n).r (sq n).w (sq n).tower).2
  have htowT : ∀ n, IsTower p (sq n).r fun m => G.taylor (G.ψ ((sq n).w m)) - C (G.ψ ((sq n).w m)) :=
    fun n => (hSigmaExtension j P G hbig (sq n).r (sq n).w (sq n).tower).1
  obtain ⟨hKcl, hKP, hKβ, hKpart⟩ := norm_bounds_spec G hFE sq hw0 σ hσ hd
  obtain ⟨Uinf, Un, hUinf, hUn, hUn0, hUnb⟩ := exists_limit hLI hLC hN hmaxi
    (fun n m => ((sq n).w m : series j P)) (fun n m => (hTs n).1.1 m)
    (fun n => ⟨fun m => (wn (sq n) m : series j P), fun m => (hTL j P hmaxi _ _ (htw (sq n))).1.1 m,
      fun m => hw n m⟩) hc0 hc
  let UO : ℕ → Fin j → G.O := fun n i => ⟨Un n i, (G.O_eq _).2 ⟨1, (hUn n i).1⟩⟩
  let UiO : Fin j → G.O := fun i => ⟨Uinf i, (G.O_eq _).2 ⟨1, hUinf i⟩⟩
  have hσU : ∀ n i, σ n (G.ψ (UO n i)) = G.ψ (UiO i) := fun n i => (hσ n).2.1 _ _ (hUn n i).2.2
  set Kh : Subfield G.E := ⨅ n, (σ n).fieldRange with hKh
  have hUmem : ∀ i, G.ψ (UiO i) ∈ Kh := fun i => Subfield.mem_iInf.2 fun n => ⟨_, hσU n i⟩
  set V : Fin j → series j G.E := fun a => G.taylor (G.ψ (UiO a)) - C (G.ψ (UiO a)) with hV
  have hVint : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (V a) ∧ constantCoeff (V a) = 0 := fun a =>
    ⟨isIntegral_taylorRemainder G _ (norm_correction_le G _ (hUinf a)), taylorRemainder_constantCoeff G _⟩
  have hlV : linearPart V ≠ 0 := by
    rw [hV, linearPart_taylorRemainder]
    intro h
    have h1 := norm_linearPart_le_linearPart_taylor G UiO
    rw [h, norm_zero] at h1
    have e : (fun a => (UiO a : series j P)) =
        fun a => subst (fun m => ((sq 0).w m : series j P)) (Un 0 a) := funext fun a => (hUn 0 a).2.2
    rw [e, linearPart_subst_comp (hw0 0)] at h1
    rcases mul_eq_zero.1 (norm_le_zero_iff.1 h1) with h2 | h2
    · exact hUn0 0 h2
    · have := hc 0; rw [h2, norm_zero] at this; linarith
  have hVeq : ∀ n, (fun a => G.taylor (σ n (G.ψ (UO n a))) - C (σ n (G.ψ (UO n a)))) = V := fun n =>
    funext fun a => by rw [hσU]
  have hsol : ∀ N, ∃ t : Fin j → series j G.E, (∀ m I, coeff I (t m) ∈ (σ N).fieldRange) ∧
      ∀ m, G.taylor (G.ψ (β m)) = subst V (t m) := by
    intro N
    set F : Fin j → series j G.E := fun c => G.taylor (G.ψ (UO N c)) - C (G.ψ (UO N c)) with hF
    have hFint : ∀ c, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (F c) ∧ constantCoeff (F c) = 0 := fun c =>
      ⟨isIntegral_taylorRemainder G _ (norm_correction_le G _ (hUn N c).1), taylorRemainder_constantCoeff G _⟩
    have hl0 : linearPart F ≠ 0 := by
      rw [hF, linearPart_taylorRemainder]
      intro h
      have h1 := norm_linearPart_le_linearPart_taylor G (UO N)
      rw [h, norm_zero] at h1
      exact hUn0 N (norm_le_zero_iff.1 h1)
    obtain ⟨⟨s, hs, -⟩, -⟩ := hN j G.E F hFint hl0
    refine ⟨fun m => map (σ N) (subst s (G.taylor (G.ψ ((sq N).b m)))),
      fun m I => RingHom.mem_fieldRange.2 ⟨_, rfl⟩, fun m => ?_⟩
    rw [taylorCoeff_eq G (hσ N) (UO N) s (fun a => (hs a).1) (fun a => (hs a).2.2) ((sq N).b m) (β m)
      ((hσ N).2.1 _ _ ((sq N).eq m)), hVeq N]
  have hKmem : ∀ t : Fin j → series j G.E, (∀ m, G.taylor (G.ψ (β m)) = subst V (t m)) →
      ∀ m I, coeff I (t m) ∈ Kh := by
    intro t ht m I
    refine Subfield.mem_iInf.2 fun N => ?_
    obtain ⟨t', ht'm, ht'⟩ := hsol N
    have : t m = t' m := subst_unique G hN V hVint hlV ((ht m).symm.trans (ht' m))
    rw [this]; exact ht'm m I
  refine ⟨Kh, hKcl, hKP, hKβ, hKpart, fun γ hγ0 hγ1 => ?_⟩
  obtain ⟨n, hn⟩ := hUnb γ hγ1
  exact mk_level G hN β Kh γ hγ0 (sq n).r (sq n).w (sq n).tower (σ n) (hσ n) (hdeg n) (htowT n)
    (iInf_le _ n) (UO n) (fun m => (hUn n m).1) (fun m => by rw [hσU]; exact hUmem m)
    (hn.trans (norm_linearPart_le_linearPart_taylor G (UO n))) (sq n).b (fun m => (hσ n).2.1 _ _ ((sq n).eq m))
    (fun tn htn => hKmem tn fun m => by rw [htn m, hVeq n])

end Desingularization.SemistableReduction.RegularModels.HullDynamics

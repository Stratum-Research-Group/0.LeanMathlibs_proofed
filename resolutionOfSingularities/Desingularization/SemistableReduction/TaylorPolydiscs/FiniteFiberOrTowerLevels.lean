import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerLevelExistence
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem finiteFiberOrTowerLevels_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hExistsTowerQuotient : ExistsTowerQuotient k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FiberThroughOriginOverExtensions k p)
    (hTL : TowerProperties.{u} p) (hExistsTowerFieldMap : ExistsTowerFieldMap k p) (hLI : ExistsIntersectionLattice.{u}) (hLC : Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u})
    (hN : IntegralInverseFunction.{u}) : FiniteFiberOrClosedSubfieldTower k p := by
  intro j P _ _ _ G β hβ
  classical
  right
  have hbig := hβ.big
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  haveI : CharP P p := charP_of_algebra k
  haveI : IsAlgClosed P := hbig.ac
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  choose nxt wn rn htw hwn hlin using fun S : TowerSubstDecomposition k p G β => exists_subst_towerMap_norm_jacobianAtOrigin_le G hBD hExistsTowerQuotient hQuotientHomogeneous hFE hTL S
  let sq : ℕ → TowerSubstDecomposition k p G β := fun n => nxt^[n] (trivialDecomposition G β hβ)
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have hw : ∀ n m, ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (wn (sq n) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun n m => by
    rw [hsq]; exact hwn _ m
  have hTs : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun n m => ((hTs n).1.1 m).2
  obtain ⟨⟨c, hc0, hc⟩, hd⟩ := exists_jacobianAtOrigin_lower_bound_and_fiber_norm_gt G hTL hβ sq (fun n => wn (sq n)) hw
    (fun n => hlin (sq n)) (jacobianAtOrigin_trivialDecomposition_towerMap G β hβ)
  choose σ hσ hdeg using fun n => (hExistsTowerFieldMap j P G hbig (sq n).r (sq n).w (sq n).tower).2
  have htowT : ∀ n, IsArtinSchreierTower p (sq n).r fun m => G.taylor (G.ψ ((sq n).w m)) - C (G.ψ ((sq n).w m)) :=
    fun n => (hExistsTowerFieldMap j P G hbig (sq n).r (sq n).w (sq n).tower).1
  obtain ⟨hKcl, hKP, hKβ, hKpart⟩ := isClosed_iInf_fieldRange_and_invariants G hFE sq hw0 σ hσ hd
  obtain ⟨Uinf, Un, hUinf, hUn, hUn0, hUnb⟩ := exists_integral_limit_of_subst_sequence hLI hLC hN hmaxi
    (fun n m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun n m => (hTs n).1.1 m)
    (fun n => ⟨fun m => (wn (sq n) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), fun m => (hTL j P hmaxi _ _ (htw (sq n))).1.1 m,
      fun m => hw n m⟩) hc0 hc
  let UO : ℕ → Fin j → G.O := fun n i => ⟨Un n i, (G.O_eq _).2 ⟨1, (hUn n i).1⟩⟩
  let UiO : Fin j → G.O := fun i => ⟨Uinf i, (G.O_eq _).2 ⟨1, hUinf i⟩⟩
  have hσU : ∀ n i, σ n (G.ψ (UO n i)) = G.ψ (UiO i) := fun n i => (hσ n).2.1 _ _ (hUn n i).2.2
  set Kh : Subfield G.E := ⨅ n, (σ n).fieldRange with hKh
  have hUmem : ∀ i, G.ψ (UiO i) ∈ Kh := fun i => Subfield.mem_iInf.2 fun n => ⟨_, hσU n i⟩
  set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun a => G.taylor (G.ψ (UiO a)) - C (G.ψ (UiO a)) with hV
  have hVint : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V a) ∧ constantCoeff (V a) = 0 := fun a =>
    ⟨isInt_taylor_sub_C G _ (norm_psi_le_one_of_isInt G _ (hUinf a)), constantCoeff_taylor_sub_C G _⟩
  have hlV : jacobianAtOrigin V ≠ 0 := by
    rw [hV, jacobianAtOrigin_taylor_sub_C]
    intro h
    have h1 := norm_jacobianAtOrigin_le_taylorExpansion_psi G UiO
    rw [h, norm_zero] at h1
    have e : (fun a => (UiO a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        fun a => subst (fun m => ((sq 0).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (Un 0 a) := funext fun a => (hUn 0 a).2.2
    rw [e, jacobianAtOrigin_subst (hw0 0)] at h1
    rcases mul_eq_zero.1 (norm_le_zero_iff.1 h1) with h2 | h2
    · exact hUn0 0 h2
    · have := hc 0; rw [h2, norm_zero] at this; linarith
  have hVeq : ∀ n, (fun a => G.taylor (σ n (G.ψ (UO n a))) - C (σ n (G.ψ (UO n a)))) = V := fun n =>
    funext fun a => by rw [hσU]
  have hsol : ∀ N, ∃ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m I, coeff I (t m) ∈ (σ N).fieldRange) ∧
      ∀ m, G.taylor (G.ψ (β m)) = subst V (t m) := by
    intro N
    set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (UO N c)) - C (G.ψ (UO N c)) with hF
    have hFint : ∀ c, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F c) ∧ constantCoeff (F c) = 0 := fun c =>
      ⟨isInt_taylor_sub_C G _ (norm_psi_le_one_of_isInt G _ (hUn N c).1), constantCoeff_taylor_sub_C G _⟩
    have hl0 : jacobianAtOrigin F ≠ 0 := by
      rw [hF, jacobianAtOrigin_taylor_sub_C]
      intro h
      have h1 := norm_jacobianAtOrigin_le_taylorExpansion_psi G (UO N)
      rw [h, norm_zero] at h1
      exact hUn0 N (norm_le_zero_iff.1 h1)
    obtain ⟨⟨s, hs, -⟩, -⟩ := hN j G.E F hFint hl0
    refine ⟨fun m => map (σ N) (subst s (G.taylor (G.ψ ((sq N).b m)))),
      fun m I => RingHom.mem_fieldRange.2 ⟨_, rfl⟩, fun m => ?_⟩
    rw [taylor_eq_subst_map_subst_of_isTowerFieldMap G (hσ N) (UO N) s (fun a => (hs a).1) (fun a => (hs a).2.2) ((sq N).b m) (β m)
      ((hσ N).2.1 _ _ ((sq N).eq m)), hVeq N]
  have hKmem : ∀ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m, G.taylor (G.ψ (β m)) = subst V (t m)) →
      ∀ m I, coeff I (t m) ∈ Kh := by
    intro t ht m I
    refine Subfield.mem_iInf.2 fun N => ?_
    obtain ⟨t', ht'm, ht'⟩ := hsol N
    have : t m = t' m := subst_injective_of_jacobianAtOrigin_ne_zero G hN V hVint hlV ((ht m).symm.trans (ht' m))
    rw [this]; exact ht'm m I
  refine ⟨Kh, hKcl, hKP, hKβ, hKpart, fun γ hγ0 hγ1 => ?_⟩
  obtain ⟨n, hn⟩ := hUnb γ hγ1
  exact nonempty_towerLevel G hN β Kh γ hγ0 (sq n).r (sq n).w (sq n).tower (σ n) (hσ n) (hdeg n) (htowT n)
    (iInf_le _ n) (UO n) (fun m => (hUn n m).1) (fun m => by rw [hσU]; exact hUmem m)
    (hn.trans (norm_jacobianAtOrigin_le_taylorExpansion_psi G (UO n))) (sq n).b (fun m => (hσ n).2.1 _ _ ((sq n).eq m))
    (fun tn htn => hKmem tn fun m => by rw [htn m, hVeq n])

end Desingularization.SemistableReduction.UniversalPolydiscs

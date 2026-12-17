import Desingularization.LogResolution.PolydiscSubstitutions.PullbackImage
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ}

lemma levelCoords_congr (T T' : ArtinSchreierTower j P) (n : ℕ) (hv : ∀ i ≤ n, T.v i = T'.v i) (ha : ∀ i < n, T.a i = T'.a i)
    (hπ : ∀ i < n, T.π i = T'.π i) : ∀ l ≤ n, T.levelCoords p l = T'.levelCoords p l := by
  intro l
  induction l with
  | zero => intro _; simp only [ArtinSchreierTower.levelCoords]; exact hv 0 (Nat.zero_le _)
  | succ l ih =>
    intro hl
    simp only [ArtinSchreierTower.levelCoords]
    rw [ih (by omega), hv (l + 1) hl, ha l (by omega), hπ l (by omega)]

theorem exists_artinSchreierTower_levelCoords_eq (hj : 0 < j) (π₀ : P) (hπ₀ : π₀ ≠ 0 ∧ ‖π₀‖ < 1) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) :
    ∃ T : ArtinSchreierTower j P, T.r = r ∧ T.levelCoords p r = w ∧ ∀ l ≤ r, IsArtinSchreierTower p l (T.levelCoords p l) := by
  induction hw with
  | base v hv =>
    refine ⟨⟨0, fun _ => v, fun _ => ⟨0, hj⟩, fun _ => π₀, fun _ => hv, fun _ => hπ₀⟩, rfl, rfl, ?_⟩
    intro l hl
    have : l = 0 := by omega
    subst this
    exact IsArtinSchreierTower.base _ hv
  | step r w a π v hw hπ hπ1 hv ih =>
    obtain ⟨T, -, hW, hlev⟩ := ih
    let T' : ArtinSchreierTower j P := ⟨r + 1, fun i => if i = r + 1 then v else T.v i,
      fun i => if i = r then a else T.a i, fun i => if i = r then π else T.π i,
      fun i => by split_ifs; exacts [hv, T.aut i],
      fun i => by split_ifs; exacts [⟨hπ, hπ1⟩, T.π_lt i]⟩
    have hag : ∀ l ≤ r, T'.levelCoords p l = T.levelCoords p l := levelCoords_congr T' T r
      (fun i hi => by simp only [T', if_neg (show i ≠ r + 1 by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
    have htop : T'.levelCoords p (r + 1) =
        fun m => (subst w (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m
      simp only [ArtinSchreierTower.levelCoords]
      rw [hag r le_rfl, hW]
      simp [T']
    refine ⟨T', rfl, htop, fun l hl => ?_⟩
    rcases eq_or_lt_of_le hl with h | h
    · subst h; rw [htop]; exact IsArtinSchreierTower.step r w a π v hw hπ hπ1 hv
    · rw [hag l (by omega)]; exact hlev l (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

variable {W W' v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}

lemma subst_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    W' = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  rw [hW']; funext m
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => constantCoeff_eq_zero_of_isAdmissibleSubst hA l), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => constantCoeff_eq_zero_of_isAdmissibleSubst hW l)]

lemma exists_comp_subst_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) : ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h' := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv)
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAv le_rfl zero_le_one hh, ?_⟩
  rw [subst_artinSchreierSubst_eq_comp hW hπ hv hW', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hW hAv hh]

lemma exists_comp_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    ∃ u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u ∧ ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h →
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) h) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u h) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv)
  obtain ⟨u, hu, h1, -⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine ⟨u, hu, fun h hh => ?_⟩
  have hub : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u h) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hh
  rw [subst_artinSchreierSubst_eq_comp hW hπ hv hW', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hW hAv hub, Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv) hub,
    ← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu hh, show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (u m)) = fun m => X m from funext h1,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

variable {W W' v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}

lemma exists_comp_eq_sum_mul_pow (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ e, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G e)) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f = ∑ e : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' (G e) * W a ^ (e : ℕ) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_comp_artinSchreierSubst_eq_comp hW hπ hv hW'
  obtain ⟨G0, hG0, hT⟩ := exists_sumCompMulXPow_eq (p := p) (a := a) hπ hf
  refine ⟨fun e => Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (G0 e), fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hG0 e), ?_⟩
  have hb1 : ∀ e, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G0 e)) := fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hG0 e)
  rw [← hT, sumCompMulXPow, comp_sum hW _ _ (fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb1 e) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hW le_rfl zero_lt_one (hb1 e) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _), comp_pow hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, hup _ (hG0 e)]

lemma exists_pow_sub_mul_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    ∃ b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b ∧ W a ^ p - C (π ^ (p - 1)) * W a = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' b := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_comp_artinSchreierSubst_eq_comp hW hπ hv hW'
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), ?_⟩
  rw [← hup _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, artinSchreierSubst_self, comp_sub hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a)), comp_pow hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralSubstitutionLimit
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

structure TowerSubstDecomposition (k : Type u) [Field k] (p : ℕ) {j : ℕ} {P : Type u} [NormedField P] [Algebra k P]
    (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) : Type u where
  r : ℕ
  w : Fin j → G.O
  b : Fin j → G.O
  tower : IsArtinSchreierTower p r fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  hpd : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G b
  eq : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

def trivialDecomposition (β : Fin j → G.O) (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) : TowerSubstDecomposition k p G β where
  r := 0
  w := G.u
  b := β
  tower := by rw [coe_coordinate_eq_X]; exact IsArtinSchreierTower.base _ ⟨isAut_X, fun m => by simp⟩
  hpd := hβ
  eq := fun m => by rw [coe_coordinate_eq_X, subst_X]

lemma jacobianAtOrigin_trivialDecomposition_towerMap (β : Fin j → G.O) (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) :
    jacobianAtOrigin (fun m => ((trivialDecomposition G β hβ).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
  show jacobianAtOrigin (fun m => (G.u m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1
  rw [coe_coordinate_eq_X, jacobianAtOrigin_eq_det]
  have hM : linearPartMatrix (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
    ext a b
    simp only [linearPartMatrix, Matrix.of_apply, coeff_X, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  rw [hM, Matrix.det_one]

theorem exists_subst_towerMap_norm_jacobianAtOrigin_le (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : ExistsTowerQuotient k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FiberThroughOriginOverExtensions k p)
    (hTL : TowerProperties.{u} p) {β : Fin j → G.O} (S : TowerSubstDecomposition k p G β) :
    ∃ (S' : TowerSubstDecomposition k p G β) (w' : Fin j → G.O) (r' : ℕ), IsArtinSchreierTower p r' (fun m => (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      (∀ m, (S'.w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (S.w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (S.b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 →
        ‖jacobianAtOrigin fun m => (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖a‖ ^ (p - 1) := by
  have hbig := S.hpd.big
  haveI : CharP P p := charP_of_algebra k
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  obtain ⟨r', w', b', htw, hhpd, heq, hlin⟩ := exists_tower_factor_norm_jacobianAtOrigin_le G hBD hQuotientIsTower hQuotientHomogeneous hFE hTL S.b S.hpd
  have hT := hTL j P hmaxi S.r _ S.tower
  have hw0 : ∀ m, constantCoeff (S.w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun m => (hT.1.1 m).2
  have hw'0 : ∀ m, constantCoeff (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun m => ((hTL j P hmaxi r' _ htw).1.1 m).2
  let wN : Fin j → G.O := fun m => ⟨subst (fun a => (S.w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    (G.O_eq _).2 (hT.2.1 _ ((G.O_eq _).1 (w' m).2)).1⟩
  have heqN : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (wN a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro m; rw [S.eq m, heq m, subst_subst hw'0 hw0]
  let S' : TowerSubstDecomposition k p G β :=
    { r := S.r + r'
      w := wN
      b := b'
      tower := hT.2.2.1 r' _ htw
      hpd := hhpd
      eq := heqN }
  exact ⟨S', w', r', htw, fun m => rfl, hlin⟩

theorem exists_jacobianAtOrigin_lower_bound_and_fiber_norm_gt (hTL : TowerProperties.{u} p) {β : Fin j → G.O} (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    (sq : ℕ → TowerSubstDecomposition k p G β) (w' : ℕ → Fin j → G.O)
    (hw : ∀ n m, ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hlin : ∀ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 →
      ‖jacobianAtOrigin fun m => (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖a‖ ^ (p - 1))
    (h0 : jacobianAtOrigin (fun m => ((sq 0).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖) ∧
    ∀ d : ℝ, d < 1 → ∃ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 → d < ‖a‖ := by
  have hbig := hβ.big
  haveI : CharP P p := charP_of_algebra k
  have hmaxi : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  have hT : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun n m => ((hT n).1.1 m).2
  have hl0 : jacobianAtOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ≠ 0 := by
    rw [← constantCoeff_jac]; exact hβ.jc.1
  set C0 : ℝ := ∑ a, Desingularization.NonarchimedeanAnalysis.supNorm (β a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hC0
  have hC0n : 0 ≤ C0 := Finset.sum_nonneg fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  set B : ℝ := (Nat.factorial j : ℝ) * C0 ^ j with hB
  have hbound : ∀ n, ‖jacobianAtOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ B * ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ := by
    intro n
    have e : (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
      funext (sq n).eq
    rw [e, jacobianAtOrigin_subst (hw0 n), norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [jacobianAtOrigin_eq_det]
    refine norm_det_le_factorial_mul_pow _ hC0n fun a b => ?_
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((sq n).b a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 ((sq n).b a).2
    calc ‖linearPartMatrix (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a b‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm ((sq n).b a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd _
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (β a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by rw [(sq n).eq a, ((hT n).2.1 _ hbd).2]
      _ ≤ C0 := Finset.single_le_sum (f := fun a => Desingularization.NonarchimedeanAnalysis.supNorm (β a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
          (Finset.mem_univ a)
  have hB0 : 0 < B := by
    by_contra hB0; push Not at hB0
    have h1 := hbound 0
    have h2 : ‖jacobianAtOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 0 :=
      h1.trans (mul_nonpos_of_nonpos_of_nonneg hB0 (norm_nonneg _))
    exact hl0 (norm_le_zero_iff.1 h2)
  set c := ‖jacobianAtOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ / B with hc
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 hl0) hB0
  have hcle : ∀ n, c ≤ ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ := fun n => by
    rw [hc, div_le_iff₀ hB0, mul_comm]; exact hbound n
  refine ⟨⟨c, hcpos, hcle⟩, fun d hd1 => ?_⟩
  by_contra hcon
  push Not at hcon
  choose a ha hane hale using hcon
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hale 0)
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hstep : ∀ n, ‖jacobianAtOrigin fun m => (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ d := fun n =>
    (hlin n _ (ha n) (hane n)).trans ((pow_le_pow_left₀ (norm_nonneg _) (hale n) _).trans
      (pow_le_of_le_one hd0 hd1.le hp1))
  have hpow : ∀ n, ‖jacobianAtOrigin fun m => ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ d ^ n := by
    intro n
    induction n with
    | zero => rw [h0, norm_one, pow_zero]
    | succ n ih =>
      have e : (fun m => ((sq (n + 1)).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
          fun m => subst (fun a => ((sq n).w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w' n m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := funext (hw n)
      rw [e, jacobianAtOrigin_subst (hw0 n), norm_mul, pow_succ, mul_comm (d ^ n)]
      exact mul_le_mul (hstep n) ih (norm_nonneg _) hd0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hcpos hd1
  linarith [hcle n, hpow n]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

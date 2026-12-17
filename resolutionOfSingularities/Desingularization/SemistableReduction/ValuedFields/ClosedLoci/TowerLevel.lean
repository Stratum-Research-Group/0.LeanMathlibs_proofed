import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralSubst
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

structure TowerLevel (k : Type u) [Field k] (p : ℕ) {j : ℕ} {P : Type u} [NormedField P] [Algebra k P]
    (G : GlobalFrame p j P) (β : Fin j → G.O) : Type u where
  r : ℕ
  w : Fin j → G.O
  b : Fin j → G.O
  tower : IsTower p r fun m => (w m : series j P)
  hpd : PropertyDatum k p G b
  eq : ∀ m, (β m : series j P) = subst (fun a => (w a : series j P)) (b m : series j P)

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : GlobalFrame p j P)

def initialTowerLevel (β : Fin j → G.O) (hβ : PropertyDatum k p G β) : TowerLevel k p G β where
  r := 0
  w := G.u
  b := β
  tower := by rw [coe_uniformizer]; exact IsTower.base _ ⟨isAutomorphism_X, fun m => by simp⟩
  hpd := hβ
  eq := fun m => by rw [coe_uniformizer, subst_X_self]

lemma linearPart_level_zero (β : Fin j → G.O) (hβ : PropertyDatum k p G β) :
    linearPart (fun m => ((initialTowerLevel G β hβ).w m : series j P)) = 1 := by
  show linearPart (fun m => (G.u m : series j P)) = 1
  rw [coe_uniformizer, linearPart_eq]
  have hM : linearMap (fun m => (X m : series j P)) = 1 := by
    ext a b
    simp only [linearMap, Matrix.of_apply, coeff_X, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  rw [hM, Matrix.det_one]

theorem level_succ_spec (hBD : BreaksDeckGroup k p) (hQuotientTower : quotientTower k p) (hQuotientPropertyDatum : quotientPropertyDatum k p) (hFE : fiberExtension k p)
    (hTL : towerOfExtensions.{u} p) {β : Fin j → G.O} (S : TowerLevel k p G β) :
    ∃ (S' : TowerLevel k p G β) (w' : Fin j → G.O) (r' : ℕ), IsTower p r' (fun m => (w' m : series j P)) ∧
      (∀ m, (S'.w m : series j P) = subst (fun a => (S.w a : series j P)) (w' m : series j P)) ∧
      ∀ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (S.b m : series j P)), a ≠ 0 →
        ‖linearPart fun m => (w' m : series j P)‖ ≤ ‖a‖ ^ (p - 1) := by
  have hbig := S.hpd.big
  haveI : CharP P p := charP_polynomial k
  have hmaxi : IsMaximallyComplete P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  obtain ⟨r', w', b', htw, hhpd, heq, hlin⟩ := exists_succ_level G hBD hQuotientTower hQuotientPropertyDatum hFE hTL S.b S.hpd
  have hT := hTL j P hmaxi S.r _ S.tower
  have hw0 : ∀ m, constantCoeff (S.w m : series j P) = 0 := fun m => (hT.1.1 m).2
  have hw'0 : ∀ m, constantCoeff (w' m : series j P) = 0 :=
    fun m => ((hTL j P hmaxi r' _ htw).1.1 m).2
  let wN : Fin j → G.O := fun m => ⟨subst (fun a => (S.w a : series j P)) (w' m : series j P),
    (G.O_eq _).2 (hT.2.1 _ ((G.O_eq _).1 (w' m).2)).1⟩
  have heqN : ∀ m, (β m : series j P) = subst (fun a => (wN a : series j P)) (b' m : series j P) := by
    intro m; rw [S.eq m, heq m, subst_subst hw'0 hw0]
  let S' : TowerLevel k p G β :=
    { r := S.r + r'
      w := wN
      b := b'
      tower := hT.2.2.1 r' _ htw
      hpd := hhpd
      eq := heqN }
  exact ⟨S', w', r', htw, fun m => rfl, hlin⟩

theorem seq_spec (hTL : towerOfExtensions.{u} p) {β : Fin j → G.O} (hβ : PropertyDatum k p G β)
    (sq : ℕ → TowerLevel k p G β) (w' : ℕ → Fin j → G.O)
    (hw : ∀ n m, ((sq (n + 1)).w m : series j P) = subst (fun a => ((sq n).w a : series j P)) (w' n m : series j P))
    (hlin : ∀ n, ∀ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => ((sq n).b m : series j P)), a ≠ 0 →
      ‖linearPart fun m => (w' n m : series j P)‖ ≤ ‖a‖ ^ (p - 1))
    (h0 : linearPart (fun m => ((sq 0).w m : series j P)) = 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖linearPart fun m => ((sq n).w m : series j P)‖) ∧
    ∀ d : ℝ, d < 1 → ∃ n, ∀ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => ((sq n).b m : series j P)), a ≠ 0 → d < ‖a‖ := by
  have hbig := hβ.big
  haveI : CharP P p := charP_polynomial k
  have hmaxi : IsMaximallyComplete P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  have hT : ∀ n, _ := fun n => hTL j P hmaxi (sq n).r _ (sq n).tower
  have hw0 : ∀ n m, constantCoeff ((sq n).w m : series j P) = 0 := fun n m => ((hT n).1.1 m).2
  have hl0 : linearPart (fun m => (β m : series j P)) ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hβ.jc.1
  set C0 : ℝ := ∑ a, supNorm (β a : series j P) with hC0
  have hC0n : 0 ≤ C0 := Finset.sum_nonneg fun a _ => supNorm_nonneg _
  set B : ℝ := (Nat.factorial j : ℝ) * C0 ^ j with hB
  have hbound : ∀ n, ‖linearPart fun m => (β m : series j P)‖ ≤ B * ‖linearPart fun m => ((sq n).w m : series j P)‖ := by
    intro n
    have e : (fun m => (β m : series j P)) = fun m => subst (fun a => ((sq n).w a : series j P)) ((sq n).b m : series j P) :=
      funext (sq n).eq
    rw [e, linearPart_subst_comp (hw0 n), norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [linearPart_eq]
    refine norm_det_le _ hC0n fun a b => ?_
    have hbd : IsBounded ((sq n).b a : series j P) := (G.O_eq _).1 ((sq n).b a).2
    calc ‖linearMap (fun m => ((sq n).b m : series j P)) a b‖ ≤ supNorm ((sq n).b a : series j P) := norm_coeff_le_supNorm hbd _
      _ = supNorm (β a : series j P) := by rw [(sq n).eq a, ((hT n).2.1 _ hbd).2]
      _ ≤ C0 := Finset.single_le_sum (f := fun a => supNorm (β a : series j P)) (fun a _ => supNorm_nonneg _)
          (Finset.mem_univ a)
  have hB0 : 0 < B := by
    by_contra hB0; push Not at hB0
    have h1 := hbound 0
    have h2 : ‖linearPart fun m => (β m : series j P)‖ ≤ 0 :=
      h1.trans (mul_nonpos_of_nonpos_of_nonneg hB0 (norm_nonneg _))
    exact hl0 (norm_le_zero_iff.1 h2)
  set c := ‖linearPart fun m => (β m : series j P)‖ / B with hc
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 hl0) hB0
  have hcle : ∀ n, c ≤ ‖linearPart fun m => ((sq n).w m : series j P)‖ := fun n => by
    rw [hc, div_le_iff₀ hB0, mul_comm]; exact hbound n
  refine ⟨⟨c, hcpos, hcle⟩, fun d hd1 => ?_⟩
  by_contra hcon
  push Not at hcon
  choose a ha hane hale using hcon
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hale 0)
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hstep : ∀ n, ‖linearPart fun m => (w' n m : series j P)‖ ≤ d := fun n =>
    (hlin n _ (ha n) (hane n)).trans ((pow_le_pow_left₀ (norm_nonneg _) (hale n) _).trans
      (pow_le_of_le_one hd0 hd1.le hp1))
  have hpow : ∀ n, ‖linearPart fun m => ((sq n).w m : series j P)‖ ≤ d ^ n := by
    intro n
    induction n with
    | zero => rw [h0, norm_one, pow_zero]
    | succ n ih =>
      have e : (fun m => ((sq (n + 1)).w m : series j P)) =
          fun m => subst (fun a => ((sq n).w a : series j P)) (w' n m : series j P) := funext (hw n)
      rw [e, linearPart_subst_comp (hw0 n), norm_mul, pow_succ, mul_comm (d ^ n)]
      exact mul_le_mul (hstep n) ih (norm_nonneg _) hd0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hcpos hd1
  linarith [hcle n, hpow n]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

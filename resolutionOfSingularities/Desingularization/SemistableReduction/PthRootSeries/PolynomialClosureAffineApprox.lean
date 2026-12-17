import Desingularization.SemistableReduction.PthRootSeries.TargetPolynomialInClosedSubring
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem exists_polynomialClosure_near_eval₂_affine (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {p : ℕ} [Fact p.Prime] [CharP Q p]
    {e j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hflowQ : ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))) (MvPowerSeries.map ι (β m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (MvPowerSeries.map ι (β m)) + if m = i then ι lam * w none else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1)
    {π₂ : P} (hπ₂0 : π₂ ≠ 0) (hπ₂1 : ‖π₂‖ < 1) {ρ₀ : ℝ} (hρ₀ : ρ₀ < ‖π₂‖)
    (a : Fin j → Q) (ha : ∀ m, ‖a m‖ ≤ ρ₀)
    (hsol : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (targetPolynomial β i lam (p ^ e) m).eval₂ ι T)
    (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) {ε : ℝ} (hε0 : 0 < ε)
    (happ : ∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε) (hερ : ε ≤ ρ₀)
    (hL1 : B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * (2 * B * ε / ‖π₂‖) ≤ 1)
    (hL2 : B * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)) ^ 2 *
      (2 * B * ε / ‖π₂‖) ≤ 1 / 2)
    {c : P} (hc : ‖c‖ ≤ 1) {Q₁ H₂ : P[X]} (hHe : H = Q₁ * H₂) {s0 : ℝ} (hs00 : 0 ≤ s0)
    (hin : ∀ z ∈ Q₁.roots, ‖z - c‖ ≤ s0) (hout : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖)
    {π : P} (hs0 : s0 < ‖π‖) (hπ1 : ‖π‖ < 1) {N : ℕ}
    (hsN : 1 / 2 ≤ ‖π‖ ^ (H.natDegree * N)) (hsρ : ρ₀ ≤ ‖π‖ ^ H.natDegree * ‖π₂‖)
    (hN : ‖π₂‖ ^ (N + 1) ≤ ε) :
    H.eval₂ ι (ι c + ι π * T) ≠ 0 ∧ ∃ V : Fin j → Q, (∀ m, V m ∈ polynomialClosure ι T) ∧
      ∀ m, ‖(G m).eval₂ ι (ι c + ι π * T) / H.eval₂ ι (ι c + ι π * T) - V m‖ ≤
        ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) *
          (2 * B * ε / ‖π₂‖)) := by
  classical
  set ρ₂ := ‖π₂‖ with hρ₂
  set q := p ^ e with hq
  set η := 2 * B * ε / ρ₂ with hη
  have hρ₂0 : 0 < ρ₂ := norm_pos_iff.2 hπ₂0
  have hρ₀0 : 0 < ρ₀ := hε0.trans_le hερ
  have hρ₀1 : ρ₀ < 1 := hρ₀.trans hπ₂1
  have hη0 : 0 ≤ η := by positivity
  have hπp : 0 < ‖π‖ := lt_of_le_of_lt hs00 hs0
  set fβ : Fin j → MvPowerSeries (Fin j) Q := fun m => MvPowerSeries.map ι (β m) with hfβ
  have hfB : ∀ m I, ‖MvPowerSeries.coeff I (fβ m)‖ ≤ B := fun m I => by
    rw [hfβ, norm_coeff_map hι]; exact hB m I
  obtain ⟨W, hW⟩ := exists_truncation_norm_sub_le β (zero_le_one.trans hB1) hB G H N
  have htr := hW Q ι hι
  have hEvalDenomNeZero : H.eval₂ ι T ≠ 0 := hT.eval₂_ne_zero hι hH
  have hAT : ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ρ₀ := fun m => by
    have e1 : (G m).eval₂ ι T / H.eval₂ ι T = a m - (a m - (G m).eval₂ ι T / H.eval₂ ι T) := by ring
    rw [e1]; exact (Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint.norm_sub_le_max _ _).trans (max_le (ha m) ((happ m).trans hερ))
  have hET : ∀ m, ‖(W m - targetPolynomial β i lam q m * H ^ N).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤
      B * ε / ρ₂ := by
    intro m
    have e1 : (W m - targetPolynomial β i lam q m * H ^ N).eval₂ ι T / H.eval₂ ι T ^ N =
        ((W m).eval₂ ι T / H.eval₂ ι T ^ N -
          Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι T / H.eval₂ ι T) (fβ m)) +
          (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι T / H.eval₂ ι T) (fβ m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (fβ m)) := by
      rw [hfβ, hsol m, eval₂_sub, eval₂_mul, eval₂_pow]; field_simp; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_sub_rev]
      refine (htr T hEvalDenomNeZero ρ₀ hρ₀0.le hρ₀1 hAT m).trans ?_
      calc B * ρ₀ ^ (N + 1) ≤ B * ρ₂ ^ (N + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀0.le hρ₀.le _) (by linarith)
        _ ≤ B * ε := mul_le_mul_of_nonneg_left hN (by linarith)
        _ ≤ B * ε / ρ₂ := by
            rw [le_div_iff₀ hρ₂0]
            exact mul_le_of_le_one_right (by positivity) hπ₂1.le
    · have := norm_evalAt_sub_evalAt_le (zero_le_one.trans hB1) (hfB m) ((map_ne_zero ι).2 hπ₂0) (by rwa [hι])
        (x := fun l => (G l).eval₂ ι T / H.eval₂ ι T) (x' := a)
        (fun l => by rw [hι]; exact (hAT l).trans hρ₀.le)
        (fun l => by rw [hι]; exact (ha l).trans hρ₀.le) hε0.le
        (fun l => by rw [norm_sub_rev]; exact happ l)
      rw [hι] at this; rw [mul_div_assoc]; exact this
  have good : ∀ t : Q, ‖t‖ ≤ 1 → (∀ z ∈ H.roots, ‖π‖ * max 1 ‖z‖ ≤ ‖t - ι z‖) →
      H.eval₂ ι t ≠ 0 ∧ (∀ m, ‖(G m).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ₂) ∧
        ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι t / H.eval₂ ι t) (fβ m) -
          (targetPolynomial β i lam q m).eval₂ ι t‖ ≤ η := by
    intro t ht1 hav
    obtain ⟨h1, h2, h3⟩ := eval₂_ne_zero_and_norm_le_of_far_from_roots hι hT G W (targetPolynomial β i lam q) H hH N
      (fun m x => Desingularization.NonarchimedeanAnalysis.evalTsum x (fβ m)) ht1 hπp hav hAT hsρ hET hsN
      (fun hH0 hAl m => htr t hH0 ρ₂ hρ₂0.le hπ₂1 hAl m)
    refine ⟨h1, h2, fun m => (h3 m).trans (max_le ?_ ?_)⟩
    · calc B * ρ₂ ^ (N + 1) ≤ B * ε := mul_le_mul_of_nonneg_left hN (by linarith)
        _ ≤ η := by
            rw [hη, le_div_iff₀ hρ₂0]
            nlinarith [hπ₂1.le, hε0.le, mul_pos hε0 (show (0:ℝ) < B by linarith)]
    · rw [hη]; apply le_of_eq; ring
  have hc'1 : ‖c + π‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc hπ1.le)
  have havc : ∀ z ∈ H.roots, ‖π‖ * max 1 ‖z‖ ≤ ‖ι (c + π) - ι z‖ := by
    have hne : Q₁ * H₂ ≠ 0 := hHe ▸ hH
    intro z hz
    rw [hHe] at hz
    exact norm_mul_max_le_norm_sub_of_mem_roots hι hc hs0 hπ1 Q₁ H₂ hin hout hne z hz
  obtain ⟨-, hAc, herrc⟩ := good (ι (c + π)) (by rw [hι]; exact hc'1) havc
  have hrng : ∀ x : P, ι x ∈ ι.range := fun x => RingHom.mem_range_self ι x
  obtain ⟨a', ha'S, ha'n, ha'sol, -⟩ := exists_solution_mem_of_isClosed_subring hι β hB1 hB hJ ι.range (isClosed_range_of_isometry hι) hrng
    hπ₂0 hπ₂1 (x := fun l => (G l).eval₂ ι (ι (c + π)) / H.eval₂ ι (ι (c + π)))
    (y := fun m => (targetPolynomial β i lam q m).eval₂ ι (ι (c + π)))
    (fun m => by
      simp only [eval₂_at_apply]; rw [← map_div₀]; exact hrng _)
    (fun m => by simp only [eval₂_at_apply]; exact hrng _) hAc
    (fun m => norm_targetPolynomial_eval₂_le hι β i lam q hB1 hB hlam (by rw [hι]; exact hc'1) m) hη0 herrc hL1 hL2
  set T₁ := ι c + ι π * T with hT₁
  have hT₁1 : ‖T₁‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [hι]; exact hc)
    (by rw [norm_mul, hι]; exact mul_le_one₀ hπ1.le (norm_nonneg _) (hT.norm_le_one hι)))
  have havT : ∀ z ∈ H.roots, ‖π‖ * max 1 ‖z‖ ≤ ‖T₁ - ι z‖ := fun z _ =>
    (hT.le_norm_add_mul_sub hι hc (norm_pos_iff.1 hπp) hπ1.le z).1
  obtain ⟨hH1, hA1, herr1⟩ := good T₁ hT₁1 havT
  obtain ⟨z₁, -, hz₁n, hz₁sol, hz₁d⟩ := exists_solution_mem_of_isClosed_subring hι β hB1 hB hJ ⊤
    (by rw [Subring.coe_top]; exact isClosed_univ) (fun _ => Subring.mem_top _) hπ₂0 hπ₂1
    (x := fun l => (G l).eval₂ ι T₁ / H.eval₂ ι T₁)
    (y := fun m => (targetPolynomial β i lam q m).eval₂ ι T₁) (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) hA1 (fun m => norm_targetPolynomial_eval₂_le hι β i lam q hB1 hB hlam hT₁1 m) hη0
    herr1 hL1 hL2
  have hd : ‖T₁ - ι (c + π)‖ = ‖π‖ := by
    have e1 : T₁ - ι (c + π) = ι π * (T - ι 1) := by rw [hT₁, map_add, map_one]; ring
    rw [e1, norm_mul, hι, hT 1 (by simp), mul_one]
  have hq0 : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set w : Option (Fin j) → Q := fun o => Option.elim o ((T₁ - ι (c + π)) ^ q) a' with hw
  have hw1 : ∀ o, ‖w o‖ < 1 := by
    intro o
    cases o with
    | none =>
      simp only [hw, Option.elim]; rw [norm_pow, hd]; exact pow_lt_one₀ (norm_nonneg _) hπ1 hq0
    | some l => simp only [hw, Option.elim]; exact (ha'n l).trans_lt hπ₂1
  obtain ⟨hV1, hVsol⟩ := hflowQ w hw1
  set V : Fin j → Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l)) with hV
  have hfrob : (ι (c + π)) ^ q + (T₁ - ι (c + π)) ^ q = T₁ ^ q := by
    have h := add_pow_char_pow (ι (c + π)) (T₁ - ι (c + π)) p e
    rw [add_sub_cancel] at h; exact h.symm
  have hVeq : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum V (fβ m) = (targetPolynomial β i lam q m).eval₂ ι T₁ := by
    intro m
    have hs : (fun l => w (some l)) = a' := rfl
    rw [hfβ, hVsol m, hs, ha'sol m, targetPolynomial_eval₂, targetPolynomial_eval₂]
    split_ifs
    · simp only [hw, Option.elim]; rw [add_assoc, ← mul_add, hfrob]
    · simp
  have hzV : z₁ = V := hinjQ z₁ V (fun m => (hz₁n m).trans_lt hπ₂1) hV1
    (fun m => by rw [hz₁sol m]; exact (hVeq m).symm)
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  have hTA : T ∈ polynomialClosure ι T := by simpa using eval₂_mem_polynomialClosure ι T X
  have hT₁A : T₁ ∈ polynomialClosure ι T :=
    (polynomialClosure ι T).add_mem (map_mem_polynomialClosure ι T c) ((polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T π) hTA)
  have hwA : ∀ o, w o ∈ polynomialClosure ι T := by
    intro o
    cases o with
    | none => exact (polynomialClosure ι T).pow_mem ((polynomialClosure ι T).sub_mem hT₁A (map_mem_polynomialClosure ι T _)) _
    | some l =>
      obtain ⟨x, hx⟩ := ha'S l
      simp only [hw, Option.elim]; rw [← hx]; exact map_mem_polynomialClosure ι T x
  have hVA : ∀ m, V m ∈ polynomialClosure ι T := fun l =>
    evalAt_mem_of_isClosed (polynomialClosure ι T) (isClosed_polynomialClosure ι T) ⟨1, fun I => by rw [norm_coeff_map hι]; exact hφ l I⟩
      (fun I => by rw [MvPowerSeries.coeff_map]; exact map_mem_polynomialClosure ι T _) hw1 hwA
  refine ⟨hH1, V, hVA, fun m => ?_⟩
  rw [← hzV, norm_sub_rev]
  exact hz₁d m

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

import Desingularization.SemistableReduction.PthRootSeries.PolynomialClosureAffineApprox
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

lemma eval₂_mem_polynomialClosure_of_mem {T t : Q} (ht : t ∈ polynomialClosure ι T) (W : P[X]) : W.eval₂ ι t ∈ polynomialClosure ι T := by
  rw [eval₂_eq_sum_range]
  exact (polynomialClosure ι T).sum_mem fun n _ => (polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T _) ((polynomialClosure ι T).pow_mem ht n)

theorem norm_eval₂_div_le_of_residueClassDecomposition (hι : ∀ x, ‖ι x‖ = ‖x‖) (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {T : Q}
    (hT : IsGaussPoint ι T) {p : ℕ} [Fact p.Prime] [CharP Q p]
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
    {c : P} (hc : ‖c‖ ≤ 1) {Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]} (hdec : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) :
    ∀ m, ‖(G₁ m).eval₂ ι T / Q₁.eval₂ ι T‖ ≤
      ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * (2 * B * ε / ‖π₂‖)) := by
  classical
  set bd := ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) *
    (2 * B * ε / ‖π₂‖)) with hbd
  have hρ₂0 : 0 < ‖π₂‖ := norm_pos_iff.2 hπ₂0
  have hρ₀0 : 0 < ρ₀ := hε0.trans_le hερ
  obtain ⟨s0, hs00, hs01, hs0⟩ := exists_lt_one_norm_sub_roots_le Q₁ c hdec.rootsIn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε0 hπ₂1
  obtain ⟨s', hs's0, hs'1, hs'0, hs'N, hs'ρ⟩ := exists_lt_one_pow_ge hs01
    (show ρ₀ / ‖π₂‖ < 1 by rw [div_lt_one hρ₂0]; exact hρ₀) (H.natDegree * (N + 1)) H.natDegree
  obtain ⟨π, hπ⟩ := hP s' hs'0.le
  have hπ1 : ‖π‖ < 1 := hπ ▸ hs'1
  have hπp : 0 < ‖π‖ := hπ ▸ hs'0
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hπp
  have hNle : ‖π₂‖ ^ (N + 1) ≤ ε :=
    (pow_le_pow_of_le_one hρ₂0.le hπ₂1.le (Nat.le_succ N)).trans hN.le
  obtain ⟨hH1, V, hVA, hVd⟩ := exists_polynomialClosure_near_eval₂_affine hι hT (e := e) β i lam φ hB1 hB hlam hJ hinjQ hflowQ hφ
    hπ₂0 hπ₂1 hρ₀ a ha hsol G H hH hε0 happ hερ hL1 hL2 hc hdec.eqH hs00 hs0 hdec.rootsOut
    (π := π) (hπ ▸ hs's0) hπ1 (N := N + 1) (by rw [hπ]; exact hs'N)
    (by rw [hπ]; rwa [div_le_iff₀ hρ₂0] at hs'ρ) (by
      calc ‖π₂‖ ^ (N + 1 + 1) ≤ ‖π₂‖ ^ (N + 1) :=
            pow_le_pow_of_le_one hρ₂0.le hπ₂1.le (Nat.le_succ _)
        _ ≤ ε := hNle)
  intro m
  set T₁ := ι c + ι π * T with hT₁
  have hHe := hdec.eqH
  have hQ1 : Q₁.eval₂ ι T₁ ≠ 0 := by
    intro h0; apply hH1; rw [hHe, eval₂_mul, h0, zero_mul]
  have hH2 : H₂.eval₂ ι T₁ ≠ 0 := by
    intro h0; apply hH1; rw [hHe, eval₂_mul, h0, mul_zero]
  by_cases hG0 : G₁ m = 0
  · rw [hG0, eval₂_zero, zero_div, norm_zero]; positivity
  have hsplit : (G m).eval₂ ι T₁ / H.eval₂ ι T₁ =
      (G₁ m).eval₂ ι T₁ / Q₁.eval₂ ι T₁ + (G₂ m).eval₂ ι T₁ / H₂.eval₂ ι T₁ := by
    rw [hdec.eqG m, hHe, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]; field_simp
  have hTA : T ∈ polynomialClosure ι T := by simpa using eval₂_mem_polynomialClosure ι T X
  have hT₁A : T₁ ∈ polynomialClosure ι T :=
    (polynomialClosure ι T).add_mem (map_mem_polynomialClosure ι T c) ((polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T π) hTA)
  have hH2inv : (H₂.eval₂ ι T₁)⁻¹ ∈ polynomialClosure ι T := by
    have e1 : H₂.eval₂ ι T₁ = ι H₂.leadingCoeff *
        (H₂.roots.map fun z => ι (c - z) + ι π * T).prod := by
      conv_lhs => rw [eq_C_leadingCoeff_mul_prod_roots H₂]
      rw [eval₂_mul, eval₂_C, eval₂_prod_X_sub_C]
      congr 1
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro z _; rw [hT₁, map_sub]; ring
    rw [e1, mul_inv, ← map_inv₀]
    refine (polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T _) ?_
    refine prod_inv_mem_polynomialClosure ι hι (fun z => c - z) (fun _ => π) H₂.roots fun z hz => ?_
    have h1 := hdec.rootsOut z hz
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [norm_sub_rev, h0, norm_zero] at h1; linarith
    · show ‖π‖ * ‖T‖ < ‖c - z‖
      rw [norm_sub_rev]
      calc ‖π‖ * ‖T‖ ≤ ‖π‖ := mul_le_of_le_one_right hπp.le (hT.norm_le_one hι)
        _ < 1 := hπ1
        _ ≤ ‖z - c‖ := h1
  set Y := (G₂ m).eval₂ ι T₁ / H₂.eval₂ ι T₁ - V m with hY
  have hYA : Y ∈ polynomialClosure ι T := (polynomialClosure ι T).sub_mem
    (by rw [div_eq_mul_inv]; exact (polynomialClosure ι T).mul_mem (eval₂_mem_polynomialClosure_of_mem hT₁A _) hH2inv) (hVA m)
  set ws := Q₁.roots.map fun z => (z - c) / π with hws
  set Qt : P[X] := (ws.map fun w => X - C w).prod with hQt
  have hQ1prod : Q₁ = (Q₁.roots.map fun z => X - C z).prod := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_roots Q₁]
    rw [hdec.monic.leadingCoeff, C_1, one_mul]
  have hQ1e : Q₁.eval₂ ι T₁ = ι π ^ Multiset.card Q₁.roots * Qt.eval₂ ι T := by
    conv_lhs => rw [hQ1prod]
    rw [eval₂_prod_X_sub_C, hQt, eval₂_prod_X_sub_C, hws, Multiset.map_map,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp, hT₁]
    rw [map_div₀, mul_sub, mul_div_cancel₀ _ ((map_ne_zero ι).2 hπ0), map_sub]; ring
  have hws1 : ∀ w ∈ ws, ‖w‖ ≤ s0 / ‖π‖ := by
    intro w hw; rw [hws, Multiset.mem_map] at hw; obtain ⟨z, hz, rfl⟩ := hw
    rw [norm_div]; exact div_le_div_of_nonneg_right (hs0 z hz) hπp.le
  have hθ1 : s0 / ‖π‖ < 1 := by rw [div_lt_one hπp, hπ]; exact hs's0
  obtain ⟨hQtc, -⟩ := norm_coeff_prod_X_sub_C_le ws (div_nonneg hs00 hπp.le) hθ1.le hws1
  have hQtm : Qt.Monic := monic_multiset_prod_of_monic _ _ fun w _ => monic_X_sub_C w
  have hQtd : Qt.natDegree = Multiset.card ws := natDegree_multiset_prod_X_sub_C_eq_card ws
  have hcardQ : Multiset.card ws = Q₁.natDegree := by
    rw [hws, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]
  set Gt := (G₁ m).comp (C c + C π * X) with hGt
  have hGtT : Gt.eval₂ ι T = (G₁ m).eval₂ ι T₁ := by rw [hGt, eval₂_comp]; simp [hT₁]
  have hdegG : (G₁ m).natDegree < Q₁.natDegree := natDegree_lt_natDegree hG0 (hdec.deg m)
  have hGtd : Gt.natDegree < Qt.natDegree := by
    rw [hQtd, hcardQ]
    calc Gt.natDegree ≤ (G₁ m).natDegree * (C c + C π * X).natDegree := natDegree_comp_le
      _ ≤ (G₁ m).natDegree * 1 := Nat.mul_le_mul_left _ (by compute_degree)
      _ < _ := by rw [mul_one]; exact hdegG
  have hort := gaussNorm_le_norm_eval₂_div_add hι hT hQtm (div_nonneg hs00 hπp.le) hθ1
    (fun n hn => hQtc n (by rw [← hQtd]; exact hn)) hGtd
    (y := ι π ^ Multiset.card Q₁.roots * Y)
    ((polynomialClosure ι T).mul_mem ((polynomialClosure ι T).pow_mem (map_mem_polynomialClosure ι T π) _) hYA)
  have hQt0 : Qt.eval₂ ι T ≠ 0 := by intro h0; apply hQ1; rw [hQ1e, h0, mul_zero]
  have hkey : Gt.eval₂ ι T / Qt.eval₂ ι T + ι π ^ Multiset.card Q₁.roots * Y =
      ι π ^ Multiset.card Q₁.roots * ((G m).eval₂ ι T₁ / H.eval₂ ι T₁ - V m) := by
    rw [hsplit, hY, hGtT, hQ1e]
    have hπ' : ι π ≠ 0 := (map_ne_zero ι).2 hπ0
    field_simp
    ring
  have hbd0 : 0 ≤ bd := by rw [hbd]; positivity
  have hGtle : gaussNorm Gt ≤ ‖π‖ ^ Multiset.card Q₁.roots * bd := by
    refine hort.trans ?_
    rw [hkey, norm_mul, norm_pow, hι]
    exact mul_le_mul_of_nonneg_left (hVd m) (by positivity)
  have hlow : gaussNorm (G₁ m) * ‖π‖ ^ (G₁ m).natDegree ≤ gaussNorm Gt := by
    rw [← hT.norm_eval₂_eq_gaussNorm hι Gt, hGtT]
    exact gaussNorm_mul_pow_le_norm_eval₂ hι hπp (G₁ m) fun z _ => (hT.le_norm_add_mul_sub hι hc hπ0 hπ1.le z).1
  have hgn : gaussNorm (G₁ m) ≤ bd := by
    set a' := (G₁ m).natDegree
    set k := Q₁.natDegree - (G₁ m).natDegree
    have hcard : Multiset.card Q₁.roots = a' + k := by
      rw [IsAlgClosed.card_roots_eq_natDegree]; omega
    have h3 : gaussNorm (G₁ m) * ‖π‖ ^ a' ≤ (‖π‖ ^ k * bd) * ‖π‖ ^ a' := by
      refine (hlow.trans hGtle).trans (le_of_eq ?_)
      rw [hcard, pow_add]; ring
    have h4 := le_of_mul_le_mul_right h3 (pow_pos hπp a')
    exact h4.trans (mul_le_of_le_one_left hbd0 (pow_le_one₀ hπp.le hπ1.le))
  have hQ1T : ‖Q₁.eval₂ ι T‖ = 1 := by
    rw [hQ1prod, norm_eval₂_prod_X_sub_C]
    apply Multiset.prod_eq_one
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    apply hT z
    have h1 := hdec.rootsIn z hz
    have : z = (z - c) + c := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hc)
  rw [norm_div, hQ1T, div_one, hT.norm_eval₂_eq_gaussNorm hι]
  exact hgn

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

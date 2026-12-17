import Desingularization.LogResolution.IsometricExtensions.BoundedSeriesEmbedding
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma coe_algebraMap_boundedSubalgebra (a : P) : ((algebraMap P G.O a : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C a := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma norm_constantToField (a : P) : ‖constantToField G a‖ = ‖a‖ := by
  rw [constantToField, G.iso, coe_algebraMap_boundedSubalgebra]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

variable {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma apply_constantToField {σ : G.E →+* G.E}
    (hσ2 : ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f') (a : P) :
    σ (constantToField G a) = constantToField G a :=
  hσ2 _ _ (by rw [coe_algebraMap_boundedSubalgebra, MvPowerSeries.subst_C])

lemma exists_approx_pow_embedding_of_subst {σ : G.E →+* G.E}
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g))
    (hσ2 : ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f')
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {q : ℕ} (hq : 0 < q) {c : ℝ}
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ q - subst W g) ≤ c)
    (f : G.O) : ∃ s ∈ σ.fieldRange, ‖G.ψ f ^ q - s‖ ≤ c * ‖G.ψ f‖ ^ q := by
  by_cases hf : f = 0
  · refine ⟨0, zero_mem _, ?_⟩
    simp [hf, zero_pow hq.ne']
  have hfb := hasBoundedCoeffs_coe G f
  have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hfb (fun h => hf (Subtype.ext h))
  obtain ⟨l, hl⟩ := hon _ hpos.le
  have hl0 : l ≠ 0 := fun h => by rw [h, norm_zero] at hl; exact hpos.ne' hl.symm
  set f1 : G.O := algebraMap P G.O l⁻¹ * f
  have hf1 : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
    simp only [f1, MulMemClass.coe_mul, coe_algebraMap_boundedSubalgebra, coeff_C_mul, norm_mul, norm_inv, hl]
    rw [inv_mul_le_iff₀ hpos, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hfb I
  obtain ⟨g, hgi, hgc⟩ := hrad _ hf1
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hgi⟩
  let gO : G.O := ⟨g, (G.O_eq _).2 hgb⟩
  let sO : G.O := ⟨subst W g, (G.O_eq _).2 (hb g hgb)⟩
  have hs : σ (G.ψ gO) = G.ψ sO := hσ2 _ _ rfl
  have hff : f = algebraMap P G.O l * f1 := by
    simp only [f1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul]
  refine ⟨σ (G.ψ gO * constantToField G l ^ q), ⟨_, rfl⟩, ?_⟩
  have hcst := apply_constantToField hσ2 l
  have : G.ψ f ^ q - σ (G.ψ gO * constantToField G l ^ q) = constantToField G l ^ q * G.ψ (f1 ^ q - sO) := by
    rw [map_mul, map_pow, hcst, hs, map_sub, map_pow, hff, map_mul]
    simp only [constantToField]; ring
  rw [this, norm_mul, norm_pow, norm_constantToField, G.iso, hl, G.iso, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa [sO] using hgc

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_eq_of_norm_sub_lt {x y : E} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖x‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max x (-(x - y))
    rwa [norm_neg, show x + -(x - y) = y by ring] at this
  have h2 : ‖x‖ ≤ max ‖y‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y); simpa using this
  rcases le_total ‖y‖ ‖x - y‖ with h3 | h3
  · rw [max_eq_right h3] at h2; linarith
  · rw [max_eq_left h3] at h2; rw [max_eq_left h.le] at h1; linarith

variable {K : Subfield E} {q : ℕ} {c : ℝ}

lemma exists_approx_pow_div (hq : 0 < q) (hc0 : 0 ≤ c) (hc : c < 1) {A B : E} (hB : B ≠ 0)
    (hA : ∃ s ∈ K, ‖A ^ q - s‖ ≤ c * ‖A‖ ^ q) (hB' : ∃ s ∈ K, ‖B ^ q - s‖ ≤ c * ‖B‖ ^ q) :
    ∃ s ∈ K, ‖(A / B) ^ q - s‖ ≤ c * ‖A / B‖ ^ q := by
  obtain ⟨sA, hsA, hA⟩ := hA
  obtain ⟨sB, hsB, hB'⟩ := hB'
  have hBq : 0 < ‖B‖ ^ q := pow_pos (norm_pos_iff.2 hB) q
  have hsBn : ‖sB‖ = ‖B‖ ^ q := by
    rw [← norm_pow]; refine norm_eq_of_norm_sub_lt ?_
    rw [norm_pow]; exact lt_of_le_of_lt hB' (by nlinarith)
  have hsB0 : sB ≠ 0 := fun h => by rw [h, norm_zero] at hsBn; linarith
  refine ⟨sA / sB, div_mem hsA hsB, ?_⟩
  have : (A / B) ^ q - sA / sB = (A ^ q * (sB - B ^ q) + B ^ q * (A ^ q - sA)) / (B ^ q * sB) := by
    rw [div_pow, div_sub_div _ _ (pow_ne_zero q hB) hsB0]; congr 1; ring
  rw [this, norm_div, norm_mul, hsBn, norm_pow B, norm_div, div_pow]
  rw [div_le_iff₀ (by positivity)]
  calc ‖A ^ q * (sB - B ^ q) + B ^ q * (A ^ q - sA)‖
      ≤ max ‖A ^ q * (sB - B ^ q)‖ ‖B ^ q * (A ^ q - sA)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * ‖A‖ ^ q * ‖B‖ ^ q := by
        refine max_le ?_ ?_
        · rw [norm_mul, norm_pow, norm_sub_rev]
          calc ‖A‖ ^ q * ‖B ^ q - sB‖ ≤ ‖A‖ ^ q * (c * ‖B‖ ^ q) :=
                mul_le_mul_of_nonneg_left hB' (by positivity)
            _ = c * ‖A‖ ^ q * ‖B‖ ^ q := by ring
        · rw [norm_mul, norm_pow]
          calc ‖B‖ ^ q * ‖A ^ q - sA‖ ≤ ‖B‖ ^ q * (c * ‖A‖ ^ q) :=
                mul_le_mul_of_nonneg_left hA (by positivity)
            _ = c * ‖A‖ ^ q * ‖B‖ ^ q := by ring
    _ = c * (‖A‖ ^ q / ‖B‖ ^ q) * (‖B‖ ^ q * ‖B‖ ^ q) := by field_simp

lemma exists_approx_pow_mul_char {p : ℕ} [Fact p.Prime] [CharP E p] (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ z : E, ∃ s ∈ K, ‖z ^ q - s‖ ≤ c * ‖z‖ ^ q) (z : E) :
    ∃ s ∈ K, ‖z ^ (q * p) - s‖ ≤ c * ‖z‖ ^ (q * p) := by
  obtain ⟨s, hs, h1⟩ := h z
  refine ⟨s ^ p, pow_mem hs p, ?_⟩
  rw [pow_mul, ← sub_pow_char, norm_pow, pow_mul]
  calc ‖z ^ q - s‖ ^ p ≤ (c * ‖z‖ ^ q) ^ p := pow_le_pow_left₀ (norm_nonneg _) h1 p
    _ = c ^ p * (‖z‖ ^ q) ^ p := mul_pow _ _ _
    _ ≤ c * (‖z‖ ^ q) ^ p := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hc0 hc1 (Fact.out : p.Prime).ne_zero) (by positivity)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma exists_approx_pow_of_forall_boundedSubalgebra {K : Subfield G.E} (N : ℕ) {c : ℝ} (hc1 : c < 1) (hc2 : 1 / 2 ≤ c)
    (h : ∀ f : G.O, ∃ s ∈ K, ‖G.ψ f ^ p ^ N - s‖ ≤ c * ‖G.ψ f‖ ^ p ^ N) (z : G.E) :
    ∃ s ∈ K, ‖z ^ p ^ N - s‖ ≤ c * ‖z‖ ^ p ^ N := by
  have := charP_field G
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  by_cases hz : z = 0
  · exact ⟨0, zero_mem _, by simp [hz, zero_pow hq.ne']⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨a, b, hab⟩ := G.dense z (‖z‖ / 2) (by positivity)
  set w := G.ψ a / G.ψ b
  have hw : ‖w‖ = ‖z‖ := norm_eq_of_norm_sub_lt (lt_of_lt_of_le hab (by linarith))
  have hb : G.ψ b ≠ 0 := fun h0 => by
    rw [show w = 0 by simp [w, h0], norm_zero] at hw; linarith
  obtain ⟨s, hs, h1⟩ := exists_approx_pow_div hq (by linarith) hc1 hb (h a) (h b)
  refine ⟨s, hs, ?_⟩
  have h2 : ‖z ^ p ^ N - w ^ p ^ N‖ ≤ c * ‖z‖ ^ p ^ N := by
    rw [← sub_pow_char_pow, norm_pow]
    calc ‖z - w‖ ^ p ^ N ≤ (‖z‖ / 2) ^ p ^ N := pow_le_pow_left₀ (norm_nonneg _) hab.le _
      _ = (1 / 2) ^ p ^ N * ‖z‖ ^ p ^ N := by rw [div_pow, one_div_pow]; ring
      _ ≤ c * ‖z‖ ^ p ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_trans (pow_le_of_le_one (by norm_num) (by norm_num) hq.ne') hc2
  rw [hw] at h1
  calc ‖z ^ p ^ N - s‖ = ‖(z ^ p ^ N - w ^ p ^ N) + (w ^ p ^ N - s)‖ := by ring_nf
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * ‖z‖ ^ p ^ N := max_le h2 h1

theorem eq_top_of_exists_approx_pow {K F : Subfield G.E} (hKF : K ≤ F) (hu : ∀ m, G.ψ (G.u m) ∈ F)
    (hF : IsClosed (F : Set G.E)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (e : ℕ)
    (hrad : ∀ z : G.E, ∃ s ∈ K, ‖z ^ p ^ (e + 1) - s‖ ≤ c * ‖z‖ ^ p ^ (e + 1)) : F = ⊤ := by
  have := charP_field G
  have happ : ∀ x, ∃ y ∈ F, ‖x - y‖ ≤ c * ‖x‖ := by
    intro x
    have hON := TaylorLevelComponents.isPowOrthonormalBasis_boxBasis_pow_succ (p := p) G.opb e
    obtain ⟨a, ha⟩ := hON.span x
    choose s hsK hs using fun I => hrad (a I)
    have hbas : ∀ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I ∈ F := fun I => by
      unfold TaylorLevelComponents.boxBasis TaylorLevelComponents.monomial
      exact prod_mem fun m _ => pow_mem (hu m) _
    refine ⟨∑ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I * s I,
      sum_mem fun I _ => mul_mem (hbas I) (hKF (hsK I)), ?_⟩
    have hx : x - ∑ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I * s I =
        ∑ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I * (a I ^ p ^ (e + 1) - s I) := by
      conv_lhs => rw [ha]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun I _ => by ring
    rw [hx]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    rw [norm_mul]
    have ho := hON.orth a I
    rw [← ha] at ho
    calc _ ≤ 1 * (c * ‖a I‖ ^ p ^ (e + 1)) :=
          mul_le_mul (hON.le1 I) (hs I) (norm_nonneg _) zero_le_one
      _ ≤ c * ‖x‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left ho hc0.le
  ext x
  simp only [Subfield.mem_top, iff_true]
  by_contra hx
  have hne : (F : Set G.E).Nonempty := ⟨0, F.zero_mem⟩
  have hd := (hF.notMem_iff_infDist_pos hne).1 hx
  have hlt : Metric.infDist x F < Metric.infDist x F / c := by
    rw [lt_div_iff₀ hc0]; nlinarith
  obtain ⟨y, hyF, hy⟩ := (Metric.infDist_lt_iff hne).1 hlt
  obtain ⟨y', hy'F, hy'⟩ := happ (x - y)
  have h1 : Metric.infDist x F ≤ dist x (y + y') :=
    Metric.infDist_le_dist_of_mem (add_mem hyF hy'F)
  rw [dist_eq_norm, show x - (y + y') = x - y - y' by ring] at h1
  rw [dist_eq_norm] at hy
  have : c * ‖x - y‖ < Metric.infDist x F := by
    calc c * ‖x - y‖ < c * (Metric.infDist x F / c) := mul_lt_mul_of_pos_left hy hc0
      _ = Metric.infDist x F := by field_simp
  linarith

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

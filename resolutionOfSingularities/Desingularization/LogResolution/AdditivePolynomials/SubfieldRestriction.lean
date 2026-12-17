import Desingularization.LogResolution.AdditivePolynomials.BoundedSeriesEvaluation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def restrictSubfield (x : U.AA →+* P) : U.K' →+* P where
  toFun g := x (ofSubfield U g)
  map_one' := by rw [← x.map_one]; rfl
  map_mul' a b := by rw [← x.map_mul]; rfl
  map_zero' := by rw [← x.map_zero]; rfl
  map_add' a b := by rw [← x.map_add]; rfl

theorem norm_baseCoords_le_one (l : Fin j) : ‖((U.u l : U.K') : P)‖ ≤ 1 :=
  (U.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 l

theorem evalBounded_taylor [CompleteSpace P] (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) (x : U.AA →+* P) {cx : ℝ} (hcx : cx < 1)
    (hx1 : ∀ y : U.AA, ‖x y‖ ≤ ‖(y : P)‖)
    (hx2 : ∀ y : U.AA, (y : P) ∈ U.K' → ‖x y - y‖ ≤ cx * ‖(y : P)‖)
    (e : Fin j → P) (he_def : ∀ l, e l = x (ofSubfield U (U.u l)) - U.u l) (he : ∀ m, ‖e m‖ < 1) :
    ∀ g, evalBounded U e he (U.taylor g) = x (ofSubfield U g) := by
  set c0 := max cx 0
  have hc0 : 0 ≤ c0 := le_max_right _ _
  have hel : ∀ l, ‖e l‖ ≤ c0 := fun l => by
    rw [he_def]
    refine (hx2 _ (U.u l).2).trans ?_
    calc cx * ‖((U.u l : U.K') : P)‖ ≤ c0 * ‖((U.u l : U.K') : P)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ c0 * 1 := mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U l) hc0
      _ = c0 := mul_one _
  have hφ := (hUU (↥U.K') (Fin j) U.u U.opb P (restrictSubfield U x) (fun g => hx1 _)).1
    ((evalBounded U e he).comp U.taylor) c0 (max_lt hcx zero_lt_one) ?_ ?_
  · exact fun g => RingHom.congr_fun hφ g
  · intro g
    simp only [RingHom.comp_apply]
    have h1 := norm_sub_constantCoeff_le_mul_supNorm U.O_eq (isContractive_evalBounded U e he) hc0
      (fun l => by rw [evalBounded_X]; exact hel l) (U.taylor g)
    rw [U.constantCoeff_taylor, supNorm_taylor] at h1
    have h2 : ‖(g : P) - restrictSubfield U x g‖ ≤ c0 * ‖(g : P)‖ := by
      rw [norm_sub_rev]
      exact (hx2 (ofSubfield U g) g.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have : evalBounded U e he (U.taylor g) - restrictSubfield U x g = (evalBounded U e he (U.taylor g) - g) + ((g : P) - restrictSubfield U x g) := by
      ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  · intro l
    simp only [RingHom.comp_apply]
    rw [evalBounded_apply, U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, he_def]
    show _ = x (ofSubfield U (U.u l))
    ring

lemma ofAdjoinRange_ofSubfield (g : U.K') : U.jA (ofSubfield U g) = U.jO (U.taylor g) := U.compat g

theorem norm_sum_map_mul_le_norm_sum (ψ0 : U.O →+* P) (hψ0 : IsContractive (O := U.O) ψ0) (x : U.AA →+* P)
    (hx1 : ∀ y : U.AA, ‖x y‖ ≤ ‖(y : P)‖) (htay : ∀ g, ψ0 (U.taylor g) = x (ofSubfield U g))
    (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA) :
    ‖∑ i, ψ0 (c i) * x (m i)‖ ≤ ‖∑ i, U.jO (c i) * U.jA (m i)‖ := by
  obtain ⟨t, b, hb, hbA, hsp⟩ := exists_isOrthonormal_spanning U.sph U.aff.2.2.1 (exists_mem_coeffField_norm_eq U) s (fun i => (m i : P))
    (fun i => (m i).2)
  choose a ha hm using hsp
  set B : Fin t → U.AA := fun l => ⟨b l, hbA l⟩
  set A : Fin s → Fin t → U.K' := fun i l => ⟨a i l, ha i l⟩
  have hmi : ∀ i, m i = ∑ l, ofSubfield U (A i l) * B l := fun i => by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hm i
  set d : Fin t → U.O := fun l => ∑ i, c i * U.taylor (A i l)
  have hv : ∑ i, U.jO (c i) * U.jA (m i) = ∑ l, U.jO (d l) * U.jA (B l) := by
    simp only [d, hmi, map_sum, map_mul, ofAdjoinRange_ofSubfield, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have he : ∑ i, ψ0 (c i) * x (m i) = ∑ l, ψ0 (d l) * x (B l) := by
    simp only [d, hmi, map_sum, map_mul, ← htay, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [he, hv]
  have hd := (U.orthO t B (fun l => hb.1 l) hb.2 d _ (norm_nonneg _)).1 le_rfl
  refine norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun l _ => ?_
  rw [norm_mul]
  calc ‖ψ0 (d l)‖ * ‖x (B l)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm ((d l : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * 1 :=
        mul_le_mul (hψ0.1 _) ((hx1 _).trans (hb.1 l)) (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hd l

end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

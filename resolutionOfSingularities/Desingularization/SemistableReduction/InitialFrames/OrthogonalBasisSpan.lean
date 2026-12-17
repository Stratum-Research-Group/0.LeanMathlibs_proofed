import Desingularization.SemistableReduction.InitialFrames.OrthonormalPBasisSpan
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {p j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (w : Fin j → G.O) (σ : G.E →+* G.E)
  (hσ : UniversalPolydiscs.IsTowerFieldMap G w σ)
  (hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  {d : ℕ} (bas : Fin d → G.O)

noncomputable def substBounded (g : G.O) : G.O :=
  ⟨subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (hsub _ ((G.O_eq _).1 g.2))⟩

include hσ in
lemma map_embedding_eq_embedding_substBounded (g : G.O) : σ (G.ψ g) = G.ψ (substBounded G w hsub g) := hσ.2.1 g _ rfl

lemma coe_sum_boundedSeries (f : Fin d → G.O) : ((∑ i, f i : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ i, (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  push_cast; rfl

include hσ in
lemma sum_map_embedding_mul_eq (cO : Fin d → G.O) :
    ∑ i, σ (G.ψ (cO i)) * G.ψ (bas i) = G.ψ (∑ i, substBounded G w hsub (cO i) * bas i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_embedding_eq_embedding_substBounded G w σ hσ hsub]

include hσ hsub in
lemma isInBasisSpan_embedding_of_span
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (f : G.O) : IsInBasisSpan σ (fun i => G.ψ (bas i)) (G.ψ f) := by
  obtain ⟨c, hcb, hc⟩ := hspan f ((G.O_eq _).1 f.2)
  let cO : Fin d → G.O := fun i => ⟨c i, (G.O_eq _).2 (hcb i)⟩
  refine ⟨fun i => G.ψ (cO i), ?_⟩
  rw [sum_map_embedding_mul_eq G w σ hσ hsub bas cO]
  congr 1
  apply Subtype.ext
  rw [hc, coe_sum_boundedSeries]
  rfl

include hσ hsub in
lemma norm_embedding_coeff_le_norm_sum
    (horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (cO : Fin d → G.O) (i : Fin d) :
    ‖G.ψ (cO i)‖ ≤ ‖∑ l, σ (G.ψ (cO l)) * G.ψ (bas l)‖ := by
  rw [sum_map_embedding_mul_eq G w σ hσ hsub bas cO, G.iso, G.iso, coe_sum_boundedSeries]
  exact horth (fun l => (cO l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun l => (G.O_eq _).1 (cO l).2) i

lemma exists_norm_sub_div_lt (x : G.E) (ε : ℝ) (hε : 0 < ε) : ∃ a b : G.O, G.ψ b ≠ 0 ∧ ‖x - G.ψ a / G.ψ b‖ < ε := by
  obtain ⟨a, b, h⟩ := G.dense x ε hε
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hb, div_zero] at h
    simpa using h
  · exact ⟨a, b, hb, h⟩

include hσ hsub in
lemma norm_le_norm_sum_of_orthogonal
    (horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hb1 : ∀ l, ‖G.ψ (bas l)‖ ≤ 1) (c : Fin d → G.E) (i : Fin d) :
    ‖c i‖ ≤ ‖∑ l, σ (c l) * G.ψ (bas l)‖ := by
  classical
  set S := ∑ l, σ (c l) * G.ψ (bas l) with hS
  by_contra hlt
  rw [not_le] at hlt
  set ε := (‖S‖ + ‖c i‖) / 2 with hε
  have hε0 : 0 < ε := by have := norm_nonneg S; rw [hε]; linarith
  choose an bd hbd happ using fun l => exists_norm_sub_div_lt G (c l) ε hε0
  set c' : Fin d → G.E := fun l => G.ψ (an l) / G.ψ (bd l) with hc'
  have hfrac : ‖c' i‖ ≤ ‖∑ l, σ (c' l) * G.ψ (bas l)‖ := by
    set t := ∏ l, G.ψ (bd l) with ht
    have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hbd l
    let cO : Fin d → G.O := fun l => an l * ∏ m ∈ Finset.univ.erase l, bd m
    have hcO : ∀ l, G.ψ (cO l) = t * c' l := by
      intro l
      simp only [cO, c', t, map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun m => G.ψ (bd m)) (Finset.mem_univ l)]
      field_simp [hbd l]
    have h2 : ∑ l, σ (t * c' l) * G.ψ (bas l) = σ t * ∑ l, σ (c' l) * G.ψ (bas l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, mul_assoc]
    have h := norm_embedding_coeff_le_norm_sum G w σ hσ hsub bas horth cO i
    simp only [hcO] at h
    rw [h2, norm_mul, norm_mul, hσ.1 t] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.2 ht0)
  have hdiff : ‖∑ l, σ (c' l) * G.ψ (bas l) - S‖ ≤ ε := by
    rw [hS, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0.le fun l _ => ?_
    rw [← sub_mul, ← map_sub, norm_mul, hσ.1]
    have h1 : ‖c' l - c l‖ ≤ ε := by rw [norm_sub_rev]; exact (happ l).le
    calc ‖c' l - c l‖ * ‖G.ψ (bas l)‖ ≤ ε * 1 := mul_le_mul h1 (hb1 l) (norm_nonneg _) hε0.le
      _ = ε := mul_one ε
  have h3 : ‖∑ l, σ (c' l) * G.ψ (bas l)‖ ≤ max ‖S‖ ε := by
    have e : S + (∑ l, σ (c' l) * G.ψ (bas l) - S) = ∑ l, σ (c' l) * G.ψ (bas l) := by abel
    have := IsUltrametricDist.norm_add_le_max S (∑ l, σ (c' l) * G.ψ (bas l) - S)
    rw [e] at this
    exact this.trans (max_le_max le_rfl hdiff)
  have h4 : ‖c i‖ ≤ max ‖c' i‖ ε := by
    have e : c' i + (c i - c' i) = c i := by abel
    have := IsUltrametricDist.norm_add_le_max (c' i) (c i - c' i)
    rw [e] at this
    exact this.trans (max_le_max le_rfl (happ i).le)
  have h5 : ‖c i‖ ≤ max ‖S‖ ε := h4.trans (max_le (hfrac.trans h3) (le_max_right _ _))
  have h6 : max ‖S‖ ε < ‖c i‖ := max_lt hlt (by rw [hε]; linarith)
  linarith

include hσ hsub in
lemma isInBasisSpan_of_span_of_orthogonal
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hb1 : ∀ l, ‖G.ψ (bas l)‖ ≤ 1) (x : G.E) : IsInBasisSpan σ (fun i => G.ψ (bas i)) x := by
  refine isInBasisSpan_of_forall_dist_lt σ _ hσ.1 (fun c i => norm_le_norm_sum_of_orthogonal G w σ hσ hsub bas horth hb1 c i) x fun ε hε => ?_
  obtain ⟨a, b, hb, h⟩ := exists_norm_sub_div_lt G x ε hε
  refine ⟨_, ?_, h⟩
  have hbb : ∀ i l, IsInBasisSpan σ (fun i => G.ψ (bas i)) (G.ψ (bas i) * G.ψ (bas l)) := fun i l => by
    rw [← map_mul]
    exact isInBasisSpan_embedding_of_span G w σ hσ hsub bas hspan _
  have h1 : IsInBasisSpan σ (fun i => G.ψ (bas i)) 1 := by
    rw [← map_one G.ψ]
    exact isInBasisSpan_embedding_of_span G w σ hσ hsub bas hspan 1
  rw [div_eq_mul_inv]
  exact isInBasisSpan_mul σ _ hbb (isInBasisSpan_embedding_of_span G w σ hσ hsub bas hspan a)
    (isInBasisSpan_inv σ _ h1 hbb (isInBasisSpan_embedding_of_span G w σ hσ hsub bas hspan b))

end

end Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions

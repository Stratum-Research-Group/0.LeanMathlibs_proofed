import Desingularization.SemistableReduction.LevelSubgroups.OrthonormalExtension
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

theorem nonempty_orthonormalSpanningBasis : ∀ (r : ℕ) (h : Fin r → Y.S.M), Nonempty (OrthonormalSpanningBasis Y h) := by
  intro r
  induction r with
  | zero =>
    intro h
    exact ⟨⟨0, Fin.elim0, fun a => a.elim0, Fin.elim0, fun l => l.elim0,
      ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩⟩
  | succ r ih =>
    intro h
    obtain ⟨O'⟩ := ih (fun i => h i.castSucc)
    set y := η (h (Fin.last r)) with hy
    obtain ⟨c, hc, hmin⟩ := ContractiveEvaluation.exists_best_approximation Y.Kj_sph O'.b y
    set d := y - ∑ l, c l * O'.b l with hd
    by_cases hd0 : d = 0
    · refine ⟨⟨O'.t', fun l => (O'.ι l).castSucc, O'.A, O'.b, O'.hb, O'.orth,
        Fin.snoc (α := fun _ => Fin O'.t' → P) (fun i => O'.B i) c, fun s l => ?_, fun s => ?_⟩⟩
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · rw [Fin.snoc_last]; exact hc l
        · rw [Fin.snoc_castSucc]; exact O'.hB i l
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · rw [Fin.snoc_last]; exact sub_eq_zero.1 hd0
        · rw [Fin.snoc_castSucc]; exact O'.hBe i
    obtain ⟨lam, hlamK, hlam⟩ := exists_mem_levelField_norm_eq Y ‖d‖ (norm_nonneg _)
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hlam
      exact hd0 (norm_eq_zero.1 hlam.symm)
    let cK : Fin O'.t' → Y.Kj := fun l => ⟨c l, hc l⟩
    let lamK : Y.Kj := ⟨lam, hlamK⟩
    let A : Matrix (Fin (O'.t' + 1)) (Fin (O'.t' + 1)) Y.Kj :=
      Fin.snoc (α := fun _ => Fin (O'.t' + 1) → Y.Kj)
        (fun l => Fin.snoc (α := fun _ => Y.Kj) (fun m => O'.A l m) 0)
        (Fin.snoc (α := fun _ => Y.Kj) (fun m => -(lamK⁻¹ * ∑ l, cK l * O'.A l m)) lamK⁻¹)
    refine ⟨⟨O'.t' + 1, Fin.snoc (α := fun _ => Fin (r + 1)) (fun l => (O'.ι l).castSucc) (Fin.last r),
      A, Fin.snoc (α := fun _ => P) O'.b (lam⁻¹ * d), fun l => ?_,
      isOrthonormal_snoc O'.orth hc hmin hlamK hlam.symm hd0,
      Fin.snoc (α := fun _ => Fin (O'.t' + 1) → P) (fun i => Fin.snoc (α := fun _ => P) (O'.B i) 0)
        (Fin.snoc (α := fun _ => P) c lam), fun s l => ?_, fun s => ?_⟩⟩
    · refine Fin.lastCases ?_ (fun l₀ => ?_) l
      · rw [Fin.snoc_last, Fin.sum_univ_castSucc]
        simp only [A, Fin.snoc_last, Fin.snoc_castSucc]
        have e1 : ∀ x, ((-(lamK⁻¹ * ∑ l, cK l * O'.A l x) : Y.Kj) : P) =
            -(lam⁻¹ * ∑ l, c l * (O'.A l x : P)) :=
          fun x => by simp [cK, lamK]
        have e2 : ((lamK⁻¹ : Y.Kj) : P) = lam⁻¹ := by simp [lamK]
        simp only [e1, e2]
        rw [hd]
        have key : ∑ l, c l * O'.b l =
            ∑ x, (∑ l, c l * (O'.A l x : P)) * η (h (O'.ι x).castSucc) := by
          simp only [O'.hb, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring
        rw [key, mul_sub, Finset.mul_sum]
        simp only [neg_mul, Finset.sum_neg_distrib]
        have e3 : ∀ x, lam⁻¹ * ((∑ l, c l * (O'.A l x : P)) * η (h (O'.ι x).castSucc)) =
            lam⁻¹ * (∑ l, c l * (O'.A l x : P)) * η (h (O'.ι x).castSucc) := fun x => by ring
        simp only [e3]
        ring
      · rw [Fin.snoc_castSucc, Fin.sum_univ_castSucc]
        simp only [A, Fin.snoc_last, Fin.snoc_castSucc, Subfield.coe_zero, zero_mul, add_zero]
        exact O'.hb l₀
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · rw [Fin.snoc_last]
        refine Fin.lastCases ?_ (fun m => ?_) l
        · rw [Fin.snoc_last]; exact hlamK
        · rw [Fin.snoc_castSucc]; exact hc m
      · rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun m => ?_) l
        · rw [Fin.snoc_last]; exact Y.Kj.zero_mem
        · rw [Fin.snoc_castSucc]; exact O'.hB i m
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · rw [Fin.snoc_last, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hd]
        ring
      · rw [Fin.snoc_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, zero_mul, add_zero]
        exact O'.hBe i
end
end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries

import Desingularization.LogResolution.IsometricExtensions.PullbackOrthonormalBasis
open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

variable (p) in
def IsRadicial (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (e : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g) ≤ c

lemma CoeffClose.add {ε : ℝ} {f f' g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h1 : CoeffClose ε f f') (h2 : CoeffClose ε g g') :
    CoeffClose ε (f + g) (f' + g') := fun I => by
  have e : f + g - (f' + g') = (f - f') + (g - g') := by ring
  rw [e, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 I) (h2 I))

lemma coeffClose_sum {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) (F F' : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (h : ∀ i ∈ s, CoeffClose ε (F i) (F' i)) : CoeffClose ε (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffClose_refl hε (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact CoeffClose.add (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isRadicial_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) {e e' : ℕ} {c c' : ℝ}
    (h1 : IsRadicial p w e c) (h2 : IsRadicial p u e' c') : IsRadicial p (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) (e + e') (max c c') := by
  have := charP_polydiscSeries (j := j) (P := P) p
  refine ⟨le_max_of_le_left h1.1, max_lt h1.2.1 h2.2.1, fun f hf => ?_⟩
  obtain ⟨g, hg, hE1⟩ := h1.2.2 f hf
  obtain ⟨g', hg', hE2⟩ := h2.2.2 g hg
  refine ⟨g', hg', ?_⟩
  have hbg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := HasIntegralCoeffs.hasBoundedCoeffs hg
  have hbg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' := HasIntegralCoeffs.hasBoundedCoeffs hg'
  obtain ⟨E1, hd1⟩ : ∃ E1, f ^ p ^ e = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g + E1 := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨E2, hd2⟩ : ∃ E2, g ^ p ^ e' = Desingularization.NonarchimedeanAnalysis.Polydisc.comp u g' + E2 := ⟨_, (add_sub_cancel _ _).symm⟩
  have e1 : E1 = f ^ p ^ e - Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := by rw [hd1]; ring
  have e2 : E2 = g ^ p ^ e' - Desingularization.NonarchimedeanAnalysis.Polydisc.comp u g' := by rw [hd2]; ring
  have hE1b : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs E1 := by
    rw [e1]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (HasIntegralCoeffs.hasBoundedCoeffs hf) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hw le_rfl zero_le_one hbg)
  have hE2b : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs E2 := by
    rw [e2]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hbg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hbg')
  have key : f ^ p ^ (e + e') - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) g' = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w E2 + E1 ^ p ^ e' := by
    rw [pow_add, pow_mul, hd1, add_pow_char_pow, ← comp_pow hw hbg, hd2,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hw le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hbg') hE2b, comp_comp hw hu hbg']
    ring
  rw [key]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hw le_rfl zero_le_one hE2b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hE1b _)).trans (max_le ?_ ?_)
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hw le_rfl zero_le_one hE2b).trans ((e2 ▸ hE2).trans (le_max_right _ _))
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hE1b]
    have h3 : Desingularization.NonarchimedeanAnalysis.supNorm E1 ≤ c := e1 ▸ hE1
    exact (pow_le_of_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (h3.trans h1.2.1.le)
      (pow_ne_zero _ hp.out.ne_zero)).trans (h3.trans (le_max_left _ _))

lemma isRadicial_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : IsRadicial p v 0 0 := by
  obtain ⟨u, hu, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine ⟨le_rfl, zero_lt_one, fun f hf => ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, hasIntegralCoeffs_comp hu hf, ?_⟩⟩
  rw [← comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu (HasIntegralCoeffs.hasBoundedCoeffs hf), funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, pow_zero, pow_one,
    sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]

variable {a : Fin j} {π : P}

lemma coeffClose_X_pow_artinSchreierSubst (a : Fin j) (π : P) : CoeffClose (‖π‖ ^ (p - 1)) (X a ^ p) (artinSchreierSubst p a π a) := fun I => by
  classical
  rw [artinSchreierSubst_self, sub_sub_cancel, coeff_C_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hasIntegralCoeffs_X a I)

lemma isRadicial_artinSchreierSubst (hπ : ‖π‖ < 1) : IsRadicial p (artinSchreierSubst p a π) 1 (‖π‖ ^ (p - 1)) := by
  classical
  have := charP_polydiscSeries (j := j) (P := P) p
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hε0 : 0 ≤ ‖π‖ ^ (p - 1) := pow_nonneg (norm_nonneg _) _
  refine ⟨hε0, norm_pow_pred_lt_one (p := p) hπ, fun f hf => ?_⟩
  obtain ⟨G, hG, hGf⟩ := exists_sumCompMulXPow_eq (p := p) (a := a) hπ (HasIntegralCoeffs.hasBoundedCoeffs hf)
  have hGi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G m) := fun m => hasIntegralCoeffs_of_supNorm_le_one (hG m)
    ((supNorm_le_supNorm_sumCompMulXPow hπ hG m).trans (hGf ▸ HasIntegralCoeffs.supNorm_le_one hf))
  refine ⟨∑ m : Fin p, G m ^ p * X a ^ (m : ℕ),
    hasIntegralCoeffs_sum _ _ fun m _ => hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hGi m) _) (hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _), ?_⟩
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε0 ?_
  have hbd : ∀ m : Fin p, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m ^ p * X a ^ (m : ℕ)) := fun m =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hG m) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)
  rw [pow_one, ← hGf, sumCompMulXPow, sum_pow_char, comp_sum hA _ _ hbd]
  refine coeffClose_sum _ hε0 _ _ fun m _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hA le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hG m) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _),
    comp_pow hA (hG m), comp_pow hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, mul_pow, ← pow_mul, mul_comm (m : ℕ) p, pow_mul]
  exact CoeffClose.mul hε0 (hasIntegralCoeffs_pow (hasIntegralCoeffs_comp hA (hGi m)) _) (hasIntegralCoeffs_pow (hA a).1 _) (coeffClose_refl hε0 _)
    (CoeffClose.pow hε0 (hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _) (hA a).1 (coeffClose_X_pow_artinSchreierSubst a π) _)

lemma isPullbackOrthonormalBasis_artinSchreierSubst (hπ : ‖π‖ < 1) : IsPullbackOrthonormalBasis (artinSchreierSubst p a π) (fun m : Fin p => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (m : ℕ)) := by
  refine ⟨fun m => hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _, fun f hf => ?_, fun c hc i => supNorm_le_supNorm_sumCompMulXPow hπ hc i⟩
  obtain ⟨G, hG, hGf⟩ := exists_sumCompMulXPow_eq (p := p) (a := a) hπ hf
  exact ⟨G, hG, hGf.symm⟩

lemma isPullbackIsometry_artinSchreierSubst (hπ : ‖π‖ < 1) : IsPullbackIsometry (artinSchreierSubst p a π) := fun g hg => by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hg) ?_
  let z : Fin p := ⟨0, hp.out.pos⟩
  let G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => if m = z then g else 0
  have hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m) := fun m => by
    by_cases h : m = z
    · simp only [G, if_pos h]; exact hg
    · simp only [G, if_neg h]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  have e : sumCompMulXPow p a (artinSchreierSubst p a π) G = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g := by
    rw [sumCompMulXPow, Finset.sum_eq_single z]
    · simp [G, z]
    · intro m _ hm; simp [G, hm, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
    · simp
  have := supNorm_le_supNorm_sumCompMulXPow (a := a) hπ hG z
  simpa [G, e] using this

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

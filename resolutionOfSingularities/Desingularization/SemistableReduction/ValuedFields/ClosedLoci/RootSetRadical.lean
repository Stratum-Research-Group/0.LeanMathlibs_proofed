import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleAutomorphism
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

variable (p) in
def radius (w : Fin j → series j P) (e : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ c < 1 ∧ ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - comparison w g) ≤ c

lemma closure.add_mem {ε : ℝ} {f f' g g' : series j P} (h1 : closure ε f f') (h2 : closure ε g g') :
    closure ε (f + g) (f' + g') := fun I => by
  have e : f + g - (f' + g') = (f - f') + (g - g') := by ring
  rw [e, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 I) (h2 I))

lemma closure_sum {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) (F F' : ι → series j P)
    (h : ∀ i ∈ s, closure ε (F i) (F' i)) : closure ε (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using closure_refl hε (0 : series j P)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact closure.add_mem (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma radical_comp {w u : Fin j → series j P} (hw : IsAdmissible 0 w) (hu : IsAdmissible 0 u) {e e' : ℕ} {c c' : ℝ}
    (h1 : radius p w e c) (h2 : radius p u e' c') : radius p (fun m => comparison w (u m)) (e + e') (max c c') := by
  have := charP_powerSeries (j := j) (P := P) p
  refine ⟨le_max_of_le_left h1.1, max_lt h1.2.1 h2.2.1, fun f hf => ?_⟩
  obtain ⟨g, hg, hE1⟩ := h1.2.2 f hf
  obtain ⟨g', hg', hE2⟩ := h2.2.2 g hg
  refine ⟨g', hg', ?_⟩
  have hbg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g := HasIntegralCoeffs.hasBoundedCoeffs hg
  have hbg' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g' := HasIntegralCoeffs.hasBoundedCoeffs hg'
  obtain ⟨E1, hd1⟩ : ∃ E1, f ^ p ^ e = comparison w g + E1 := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨E2, hd2⟩ : ∃ E2, g ^ p ^ e' = comparison u g' + E2 := ⟨_, (add_sub_cancel _ _).symm⟩
  have e1 : E1 = f ^ p ^ e - comparison w g := by rw [hd1]; ring
  have e2 : E2 = g ^ p ^ e' - comparison u g' := by rw [hd2]; ring
  have hE1b : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded E1 := by
    rw [e1]; exact hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (HasIntegralCoeffs.hasBoundedCoeffs hf) _) (hasBoundedCoeffs_comp hw le_rfl zero_le_one hbg)
  have hE2b : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded E2 := by
    rw [e2]; exact hasBoundedCoeffs_sub (hasBoundedCoeffs_pow hbg _) (hasBoundedCoeffs_comp hu le_rfl zero_le_one hbg')
  have key : f ^ p ^ (e + e') - comparison (fun m => comparison w (u m)) g' = comparison w E2 + E1 ^ p ^ e' := by
    rw [pow_add, pow_mul, hd1, add_pow_char_pow, ← compose_pow hw hbg, hd2,
      comp_add hw le_rfl zero_lt_one (hasBoundedCoeffs_comp hu le_rfl zero_le_one hbg') hE2b, compose_comp hw hu hbg']
    ring
  rw [key]
  refine (supNorm_add_le (hasBoundedCoeffs_comp hw le_rfl zero_le_one hE2b) (hasBoundedCoeffs_pow hE1b _)).trans (max_le ?_ ?_)
  · exact (supNorm_comp_le hw le_rfl zero_le_one hE2b).trans ((e2 ▸ hE2).trans (le_max_right _ _))
  · rw [supNorm_pow hE1b]
    have h3 : supNorm E1 ≤ c := e1 ▸ hE1
    exact (pow_le_of_le_one (supNorm_nonneg _) (h3.trans h1.2.1.le)
      (pow_ne_zero _ hp.out.ne_zero)).trans (h3.trans (le_max_left _ _))

lemma radical_automorphism {v : Fin j → series j P} (hv : autIdentityComponent v) : radius p v 0 0 := by
  obtain ⟨u, hu, h1, _⟩ := automorphism_inv hv
  refine ⟨le_rfl, zero_lt_one, fun f hf => ⟨comparison u f, isIntegral_compose hu hf, ?_⟩⟩
  rw [← compose_comp (isAdmissible_automorphism hv) hu (HasIntegralCoeffs.hasBoundedCoeffs hf), funext h1, comp_X_eq_self, pow_zero, pow_one,
    sub_self, supNorm_zero]

variable {a : Fin j} {π : P}

lemma closure_X_pow (a : Fin j) (π : P) : closure (‖π‖ ^ (p - 1)) (X a ^ p) (artinSchreier p a π a) := fun I => by
  classical
  rw [aeval_self, sub_sub_cancel, coeff_C_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (isIntegral_X a I)

lemma radical_rootSet (hπ : ‖π‖ < 1) : radius p (artinSchreier p a π) 1 (‖π‖ ^ (p - 1)) := by
  classical
  have := charP_powerSeries (j := j) (P := P) p
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  have hε0 : 0 ≤ ‖π‖ ^ (p - 1) := pow_nonneg (norm_nonneg _) _
  refine ⟨hε0, epsilon_lt_one (p := p) hπ, fun f hf => ?_⟩
  obtain ⟨G, hG, hGf⟩ := exists_termSeries (p := p) (a := a) hπ (HasIntegralCoeffs.hasBoundedCoeffs hf)
  have hGi : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (G m) := fun m => isIntegral_of_supNorm_le (hG m)
    ((supNorm_le_termSeries hπ hG m).trans (hGf ▸ HasIntegralCoeffs.supNorm_le_one hf))
  refine ⟨∑ m : Fin p, G m ^ p * X a ^ (m : ℕ),
    isIntegral_sum _ _ fun m _ => isIntegral_mul (isIntegral_pow (hGi m) _) (isIntegral_pow (isIntegral_X a) _), ?_⟩
  refine supNorm_le hε0 ?_
  have hbd : ∀ m : Fin p, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m ^ p * X a ^ (m : ℕ)) := fun m =>
    hasBoundedCoeffs_mul (hasBoundedCoeffs_pow (hG m) _) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _)
  rw [pow_one, ← hGf, term, sum_pow_char, compose_sum hA _ _ hbd]
  refine closure_sum _ hε0 _ _ fun m _ => ?_
  rw [comp_mul hA le_rfl zero_lt_one (hasBoundedCoeffs_pow (hG m) _) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _),
    compose_pow hA (hG m), compose_pow hA (hasBoundedCoeffs_X a), comp_X, mul_pow, ← pow_mul, mul_comm (m : ℕ) p, pow_mul]
  exact closure.mul hε0 (isIntegral_pow (isIntegral_compose hA (hGi m)) _) (isIntegral_pow (hA a).1 _) (closure_refl hε0 _)
    (closure.pow hε0 (isIntegral_pow (isIntegral_X a) _) (hA a).1 (closure_X_pow a π) _)

lemma basis_rootSet (hπ : ‖π‖ < 1) : base (artinSchreier p a π) (fun m : Fin p => (X a : series j P) ^ (m : ℕ)) := by
  refine ⟨fun m => isIntegral_pow (isIntegral_X a) _, fun f hf => ?_, fun c hc i => supNorm_le_termSeries hπ hc i⟩
  obtain ⟨G, hG, hGf⟩ := exists_termSeries (p := p) (a := a) hπ hf
  exact ⟨G, hG, hGf.symm⟩

lemma isIso_rootSet (hπ : ‖π‖ < 1) : equiv (artinSchreier p a π) := fun g hg => by
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  refine le_antisymm (supNorm_comp_le hA le_rfl zero_le_one hg) ?_
  let z : Fin p := ⟨0, hp.out.pos⟩
  let G : Fin p → series j P := fun m => if m = z then g else 0
  have hG : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (G m) := fun m => by
    by_cases h : m = z
    · simp only [G, if_pos h]; exact hg
    · simp only [G, if_neg h]; exact hasBoundedCoeffs_zero
  have e : term p a (artinSchreier p a π) G = comparison (artinSchreier p a π) g := by
    rw [term, Finset.sum_eq_single z]
    · simp [G, z]
    · intro m _ hm; simp [G, hm, comp_zero]
    · simp
  have := supNorm_le_termSeries (a := a) hπ hG z
  simpa [G, e] using this

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

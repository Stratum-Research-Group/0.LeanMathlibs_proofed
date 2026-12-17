import Desingularization.CompleteValuedFields.TruncTensorSeminorm

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

variable (v Θ p) in
def linearPartCosts (y : Fin n → P) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ f, HasBoxPresentationLE v Θ p 1 c f ∧ constantCoeff f = 0 ∧ ∀ l, coeff (Finsupp.single l 1) f = y l}

variable (v Θ p) in
noncomputable def linearPartSeminorm (y : Fin n → P) : ℝ := sInf (linearPartCosts v Θ p y)

variable (hX : HasUnitCostCoordinatePresentation v Θ) (hp : 2 ≤ p)
include hX hp

lemma linearPartCosts_nonempty (y : Fin n → P) : (linearPartCosts v Θ p y).Nonempty := by
  classical
  refine ⟨_, truncCostBound_nonneg 1 (∑ l, y l • X l), ∑ l, y l • X l, hasBoxPresentationLE_truncCostBound hX 1 _, ?_, fun l => ?_⟩
  · simp [map_sum]
  · simp only [map_sum, coeff_smul, coeff_X, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb
      rw [if_neg]
      · simp
      intro h
      exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp

omit hX hp in
lemma bddBelow_linearPartCosts (y : Fin n → P) : BddBelow (linearPartCosts v Θ p y) := ⟨0, fun _ hc => hc.1⟩

omit hX hp in
lemma linearPartSeminorm_le {y : Fin n → P} {c : ℝ} (h : c ∈ linearPartCosts v Θ p y) : linearPartSeminorm v Θ p y ≤ c :=
  csInf_le (bddBelow_linearPartCosts y) h

lemma linearPartSeminorm_nonneg (y : Fin n → P) : 0 ≤ linearPartSeminorm v Θ p y := le_csInf (linearPartCosts_nonempty hX hp y) fun _ hc => hc.1

lemma mem_linearPartCosts_of_linearPartSeminorm_lt {y : Fin n → P} {c : ℝ} (h : linearPartSeminorm v Θ p y < c) : c ∈ linearPartCosts v Θ p y := by
  obtain ⟨c', ⟨h0, f, hf, hf0, hf1⟩, hlt⟩ := exists_lt_of_csInf_lt (linearPartCosts_nonempty hX hp y) h
  exact ⟨h0.trans hlt.le, f, hf.mono hlt.le, hf0, hf1⟩

lemma linearPartSeminorm_le_of_forall_lt {y : Fin n → P} {a : ℝ} (ha : 0 ≤ a) (h : ∀ c, a < c → c ∈ linearPartCosts v Θ p y) :
    linearPartSeminorm v Θ p y ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c hc => linearPartSeminorm_le (h c hc)

lemma linearPartSeminorm_smul_le (b : P) (y : Fin n → P) : linearPartSeminorm v Θ p (b • y) ≤ ‖b‖ * linearPartSeminorm v Θ p y := by
  refine linearPartSeminorm_le_of_forall_lt hX hp (by have := linearPartSeminorm_nonneg hX hp y; positivity) fun c hc => ?_
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨(by rw [norm_zero, zero_mul] at hc; exact hc.le), 0, HasBoxPresentationLE.zero 1 c, by simp,
      fun l => by simp⟩
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨h0, f, hf, hf0, hf1⟩ :=
    mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (y := y) (c := c / ‖b‖) (by rwa [lt_div_iff₀ hb', mul_comm])
  refine ⟨(lt_of_le_of_lt (by have := linearPartSeminorm_nonneg hX hp y; positivity) hc).le, b • f, ?_,
    by simp [hf0], fun l => by simp [hf1]⟩
  have := hf.smul b
  rwa [mul_div_cancel₀ _ hb'.ne'] at this

lemma isUltrametricSeminorm_linearPartSeminorm : IsUltrametricSeminorm (P := P) (linearPartSeminorm v Θ p) where
  add y z := linearPartSeminorm_le_of_forall_lt hX hp (le_max_of_le_left (linearPartSeminorm_nonneg hX hp y)) fun c hc => by
    obtain ⟨h0, f, hf, hf0, hf1⟩ := mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (lt_of_le_of_lt (le_max_left _ _) hc)
    obtain ⟨-, g, hg, hg0, hg1⟩ := mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (lt_of_le_of_lt (le_max_right _ _) hc)
    exact ⟨h0, f + g, hf.add hg, by simp [hf0, hg0], fun l => by simp [hf1, hg1]⟩
  smul b y := by
    refine le_antisymm (linearPartSeminorm_smul_le hX hp b y) ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [norm_zero, zero_mul]
      exact linearPartSeminorm_nonneg hX hp _
    have := linearPartSeminorm_smul_le hX hp b⁻¹ (b • y)
    rw [smul_smul, inv_mul_cancel₀ hb, one_smul, norm_inv] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hb)] at this

lemma norm_le_mul_linearPartSeminorm {C : ℝ} (hC : 0 < C) (hΘb : ∀ g I, ‖coeff I (Θ g)‖ ≤ C ^ I.degree * v g)
    (y : Fin n → P) (l : Fin n) : ‖y l‖ ≤ C * linearPartSeminorm v Θ p y := by
  rw [← div_le_iff₀' hC]
  refine le_csInf (linearPartCosts_nonempty hX hp y) fun c ⟨hc0, f, ⟨r, h, a, hcost, he⟩, _, hf1⟩ => ?_
  rw [div_le_iff₀' hC, ← hf1 l, he _ (isInBox_one_single hp l), map_sum]
  refine norm_sum_le_of_forall_norm_le _ _ (by positivity) fun s _ => ?_
  rw [coeff_smul, norm_mul]
  calc ‖a s‖ * ‖coeff (Finsupp.single l 1) (Θ (h s))‖ ≤ ‖a s‖ * (C * v (h s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [Finsupp.degree_single] using hΘb (h s) (Finsupp.single l 1)
    _ = C * (‖a s‖ * v (h s)) := by ring
    _ ≤ C * c := mul_le_mul_of_nonneg_left (hcost s) hC.le

theorem exists_orthonormal_basis_linearPartSeminorm (hP : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {C : ℝ}
    (hC : 0 < C) (hΘb : ∀ g I, ‖coeff I (Θ g)‖ ≤ C ^ I.degree * v g) :
    ∃ x : Fin n → (Fin n → P), (∀ m, linearPartSeminorm v Θ p (x m) ≤ 1) ∧
      ∀ (c : Fin n → P) (m : Fin n), ‖c m‖ ≤ linearPartSeminorm v Θ p (∑ j, c j • x j) := by
  classical
  obtain ⟨f, hspan, hlow⟩ := exists_orthogonal_spanning_family hP (isUltrametricSeminorm_linearPartSeminorm hX hp) n (fun i => Pi.single i (1 : P))
  have htop : Submodule.span P
      (Set.range fun i : Fin n => (Pi.single i (1 : P) : Fin n → P)) = ⊤ := by
    have := (Pi.basisFun P (Fin n)).span_eq
    have he : (⇑(Pi.basisFun P (Fin n))) = fun i => (Pi.single i (1 : P) : Fin n → P) :=
      funext fun i => Pi.basisFun_apply P (Fin n) i
    rwa [he] at this
  have hli : LinearIndependent P f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan, htop]) (by simp)
  have hpos : ∀ i, 0 < linearPartSeminorm v Θ p (f i) := by
    intro i
    obtain ⟨l, hl⟩ : ∃ l, f i l ≠ 0 := by
      by_contra h
      push Not at h
      exact hli.ne_zero i (funext h)
    have := norm_le_mul_linearPartSeminorm hX hp hC hΘb (f i) l
    have h1 : 0 < ‖f i l‖ := norm_pos_iff.2 hl
    by_contra h2
    push Not at h2
    nlinarith [linearPartSeminorm_nonneg hX hp (f i)]
  choose b hb using fun i => honto (linearPartSeminorm v Θ p (f i))⁻¹ (inv_nonneg.2 (hpos i).le)
  refine ⟨fun i => b i • f i, fun m => ?_, fun c m => ?_⟩
  · rw [(isUltrametricSeminorm_linearPartSeminorm hX hp).smul, hb, inv_mul_cancel₀ (hpos m).ne']
  · have h := hlow (fun j => c j * b j) m
    have heq : ∑ j, (c j * b j) • f j = ∑ j, c j • b j • f j := by simp [smul_smul]
    rw [heq, norm_mul, hb, mul_assoc, inv_mul_cancel₀ (hpos m).ne', mul_one] at h
    exact h

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

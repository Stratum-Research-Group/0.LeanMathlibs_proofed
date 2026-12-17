import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RestrictedWeightedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

def IsRestrictedWeighted (w : (σ →₀ ℕ) → ℝ) (f : MvPowerSeries σ E) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖f I‖ * w I}.Finite

theorem isRestrictedWeighted_add {w : (σ →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I) {f g : MvPowerSeries σ E} (hf : IsRestrictedWeighted w f)
    (hg : IsRestrictedWeighted w g) : IsRestrictedWeighted w (f + g) := by
  intro δ hδ
  refine ((hf δ hδ).union (hg δ hδ)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  have h1 : ‖(f + g) I‖ ≤ max ‖f I‖ ‖g I‖ := IsUltrametricDist.norm_add_le_max (f I) (g I)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
  have h2 : ‖(f + g) I‖ * w I ≤ max (‖f I‖ * w I) (‖g I‖ * w I) := by
    rw [← max_mul_of_nonneg _ _ (hw I)]; exact mul_le_mul_of_nonneg_right h1 (hw I)
  have h3 := lt_of_le_of_lt h2 (max_lt hc.1 hc.2)
  linarith

theorem isRestrictedWeighted_neg {w : (σ →₀ ℕ) → ℝ} {f : MvPowerSeries σ E} (hf : IsRestrictedWeighted w f) : IsRestrictedWeighted w (-f) := by
  intro δ hδ
  refine (hf δ hδ).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have : ‖(-f) I‖ = ‖f I‖ := norm_neg (f I)
  rwa [this] at hI

theorem isRestrictedWeighted_sub {w : (σ →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I) {f g : MvPowerSeries σ E} (hf : IsRestrictedWeighted w f)
    (hg : IsRestrictedWeighted w g) : IsRestrictedWeighted w (f - g) := by
  rw [sub_eq_add_neg]; exact isRestrictedWeighted_add hw hf (isRestrictedWeighted_neg hg)

theorem isRestrictedWeighted_zero {w : (σ →₀ ℕ) → ℝ} : IsRestrictedWeighted w (0 : MvPowerSeries σ E) := by
  intro δ hδ
  refine Set.finite_empty.subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  have : ‖(0 : MvPowerSeries σ E) I‖ = 0 := norm_zero
  rw [this, zero_mul] at hI
  linarith

theorem isRestrictedWeighted_sum {w : (σ →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I) {ι : Type} (s : Finset ι)
    (f : ι → MvPowerSeries σ E) (hf : ∀ i, IsRestrictedWeighted w (f i)) : IsRestrictedWeighted w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isRestrictedWeighted_zero (w := w) (E := E))
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact isRestrictedWeighted_add hw (hf a) ih

theorem exists_bound_of_isRestrictedWeighted {w : (σ →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I) {f : MvPowerSeries σ E} (hf : IsRestrictedWeighted w f) :
    ∃ B : ℝ, 0 < B ∧ ∀ I, ‖f I‖ * w I ≤ B := by
  have hS := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hS.toFinset, ‖f I‖ * w I, ?_, ?_⟩
  · have : 0 ≤ ∑ I ∈ hS.toFinset, ‖f I‖ * w I :=
      Finset.sum_nonneg fun I _ => mul_nonneg (norm_nonneg _) (hw I)
    linarith
  · intro I
    have h0 : 0 ≤ ∑ I ∈ hS.toFinset, ‖f I‖ * w I :=
      Finset.sum_nonneg fun I _ => mul_nonneg (norm_nonneg _) (hw I)
    by_cases hI : 1 ≤ ‖f I‖ * w I
    · have hm : I ∈ hS.toFinset := by simpa using hI
      have := Finset.single_le_sum (f := fun I => ‖f I‖ * w I)
        (fun I _ => mul_nonneg (norm_nonneg _) (hw I)) hm
      linarith
    · linarith

theorem isRestrictedWeighted_mul {w : (σ →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I) (hwm : ∀ I J, w (I + J) = w I * w J)
    {f g : MvPowerSeries σ E} (hf : IsRestrictedWeighted w f) (hg : IsRestrictedWeighted w g) : IsRestrictedWeighted w (f * g) := by
  classical
  intro δ hδ
  obtain ⟨A, hA, hfA⟩ := exists_bound_of_isRestrictedWeighted hw hf
  obtain ⟨B, hB, hgB⟩ := exists_bound_of_isRestrictedWeighted hw hg
  refine (Set.Finite.image2 (· + ·) (hf (δ / B) (by positivity)) (hg (δ / A) (by positivity))).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  have hc : (f * g) I = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal I, f pq.1 * g pq.2 := MvPowerSeries.coeff_mul I f g
  have hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty := ⟨(0, I), by simp⟩
  obtain ⟨pq, hpq, hle⟩ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne (fun pq => f pq.1 * g pq.2)
  have hI' : pq.1 + pq.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.1 hpq
  have key : δ ≤ (‖f pq.1‖ * w pq.1) * (‖g pq.2‖ * w pq.2) := by
    calc δ ≤ ‖(f * g) I‖ * w I := hI
    _ ≤ ‖f pq.1 * g pq.2‖ * w I := by rw [hc]; exact mul_le_mul_of_nonneg_right hle (hw I)
    _ = _ := by rw [norm_mul, ← hI', hwm]; ring
  refine ⟨pq.1, ?_, pq.2, ?_, hI'⟩
  · show δ / B ≤ ‖f pq.1‖ * w pq.1
    rw [div_le_iff₀ hB]
    exact key.trans (mul_le_mul_of_nonneg_left (hgB _) (mul_nonneg (norm_nonneg _) (hw _)))
  · show δ / A ≤ ‖g pq.2‖ * w pq.2
    rw [div_le_iff₀ hA]
    calc δ ≤ _ := key
    _ ≤ A * (‖g pq.2‖ * w pq.2) :=
        mul_le_mul_of_nonneg_right (hfA _) (mul_nonneg (norm_nonneg _) (hw _))
    _ = _ := mul_comm _ _

theorem isRestrictedWeighted_coe (w : (σ →₀ ℕ) → ℝ) (φ : MvPolynomial σ E) : IsRestrictedWeighted w (φ : MvPowerSeries σ E) := by
  classical
  intro δ hδ
  refine φ.support.finite_toSet.subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  simp only [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0
  have : (φ : MvPowerSeries σ E) I = 0 := by
    rw [← h0]; exact MvPolynomial.coeff_coe (φ := φ) I
  rw [this, norm_zero, zero_mul] at hI
  linarith

noncomputable def truncOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ E) : MvPolynomial σ E :=
  ∑ I ∈ S, MvPolynomial.monomial I (MvPowerSeries.coeff I f)

theorem coeff_truncOn [DecidableEq σ] (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ E) (J : σ →₀ ℕ) :
    MvPowerSeries.coeff J (truncOn S f : MvPowerSeries σ E) = if J ∈ S then MvPowerSeries.coeff J f else 0 := by
  classical
  rw [MvPolynomial.coeff_coe, truncOn, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hJ : J ∈ S
  · rw [Finset.sum_eq_single_of_mem J hJ (fun b _ hb => if_neg hb), if_pos rfl, if_pos hJ]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = J) => hJ (e ▸ hb))), if_neg hJ]

theorem norm_coeff_mul_le_mul {f g : MvPowerSeries σ E} {A B : ℝ} (hA : 0 ≤ A) (hf : ∀ I, ‖f I‖ ≤ A)
    (hg : ∀ I, ‖g I‖ ≤ B) (I : σ →₀ ℕ) : ‖(f * g) I‖ ≤ A * B := by
  classical
  have hc : (f * g) I = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal I, f pq.1 * g pq.2 := MvPowerSeries.coeff_mul I f g
  have hne : (Finset.HasAntidiagonal.antidiagonal I).Nonempty := ⟨(0, I), by simp⟩
  obtain ⟨pq, _, hle⟩ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne (fun pq => f pq.1 * g pq.2)
  rw [hc]
  refine hle.trans ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA

theorem exists_mvPolynomial_norm_coeff_sub_mul_le {q F : MvPowerSeries σ E} (hq : Desingularization.NonarchimedeanAnalysis.IsRestricted q) {B c : ℝ}
    (hF : ∀ J, ‖F J‖ ≤ B) (hc : 0 < c) :
    ∃ q' : MvPolynomial σ E, ∀ I, ‖((q - (q' : MvPowerSeries σ E)) * F) I‖ ≤ c := by
  classical
  have hB1 : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hS := hq (c / max B 1) (by positivity)
  refine ⟨truncOn hS.toFinset q, fun I => ?_⟩
  have hd : ∀ J, ‖(q - (truncOn hS.toFinset q : MvPowerSeries σ E)) J‖ ≤ c / max B 1 := by
    intro J
    have e : (q - (truncOn hS.toFinset q : MvPowerSeries σ E)) J =
        MvPowerSeries.coeff J q - MvPowerSeries.coeff J (truncOn hS.toFinset q : MvPowerSeries σ E) := rfl
    rw [e, coeff_truncOn]
    split_ifs with hJ
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_zero]
      have : ¬ (c / max B 1 ≤ ‖MvPowerSeries.coeff J q‖) := by simpa using hJ
      exact le_of_lt (not_le.1 this)
  refine (norm_coeff_mul_le_mul (by positivity) hd (fun J => (hF J).trans (le_max_left B 1)) I).trans ?_
  rw [div_mul_cancel₀ _ hB1.ne']

theorem exists_lt_one_bound_of_isRestricted {h : MvPowerSeries σ E} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted h) (h1 : ∀ I, ‖h I‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ I, ‖h I‖ ≤ c := by
  have hS := hr (1 / 2) (by norm_num)
  rcases hS.toFinset.eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun I => ?_⟩
    by_contra hc
    have : I ∈ hS.toFinset := hS.mem_toFinset.2 (le_of_lt (not_le.1 hc))
    rw [he] at this; simp at this
  · obtain ⟨I0, _, hmax⟩ := hS.toFinset.exists_max_image (fun I => ‖h I‖) hne
    refine ⟨max (1 / 2) ‖h I0‖, by positivity, max_lt (by norm_num) (h1 I0), fun I => ?_⟩
    by_cases hI : 1 / 2 ≤ ‖h I‖
    · exact (hmax I (hS.mem_toFinset.2 hI)).trans (le_max_right _ _)
    · exact (le_of_lt (not_le.1 hI)).trans (le_max_left _ _)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

def xDegree {m M1 : ℕ} (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℕ := I.sum fun i n => Sum.elim (fun _ => n) (fun _ => 0) i
def yDegree {m M1 : ℕ} (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℕ := I.sum fun i n => Sum.elim (fun _ => 0) (fun _ => n) i
noncomputable def weight {m M1 : ℕ} (R ε : ℝ) (I : Fin m ⊕ Fin M1 →₀ ℕ) : ℝ := R ^ xDegree I * ε ^ yDegree I

theorem xDegree_add {m M1 : ℕ} (I J : Fin m ⊕ Fin M1 →₀ ℕ) : xDegree (I + J) = xDegree I + xDegree J :=
  Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> simp)

theorem yDegree_add {m M1 : ℕ} (I J : Fin m ⊕ Fin M1 →₀ ℕ) : yDegree (I + J) = yDegree I + yDegree J :=
  Finsupp.sum_add_index' (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> simp)

theorem weight_nonneg {m M1 : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (I : Fin m ⊕ Fin M1 →₀ ℕ) :
    0 ≤ weight R ε I := by unfold weight; positivity

theorem weight_add {m M1 : ℕ} (R ε : ℝ) (I J : Fin m ⊕ Fin M1 →₀ ℕ) :
    weight R ε (I + J) = weight R ε I * weight R ε J := by
  unfold weight; rw [xDegree_add, yDegree_add, pow_add, pow_add]; ring

theorem pow_degree_nonneg {m : ℕ} {R : ℝ} (hR : 0 ≤ R) (I : Fin m →₀ ℕ) : 0 ≤ R ^ I.degree := by positivity

theorem pow_degree_add {m : ℕ} (R : ℝ) (I J : Fin m →₀ ℕ) :
    R ^ (I + J).degree = R ^ I.degree * R ^ J.degree := by
  rw [map_add, pow_add]

theorem isRestrictedWeighted_weight_of_isWeightedRestricted {m M1 : ℕ} {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (h : IsWeightedRestricted R ε f) :
    IsRestrictedWeighted (weight R ε) f := by
  intro δ hδ
  refine (h δ hδ).subset ?_
  intro I hI
  have h2 : δ ≤ ‖f I‖ * weight R ε I := hI
  rw [weight, ← mul_assoc] at h2
  exact h2

theorem isRestrictedWeighted_restrictYZero {m M1 : ℕ} {R : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (h : IsRestrictedWeighted (weight R 0) f) :
    IsRestrictedWeighted (fun I : Fin m →₀ ℕ => R ^ I.degree) (restrictYZero f) := by
  intro δ hδ
  refine (Set.Finite.preimage (Finsupp.mapDomain_injective Sum.inl_injective).injOn (h δ hδ)).subset ?_
  intro J hJ
  have hJ' : δ ≤ ‖f (Finsupp.mapDomain Sum.inl J)‖ * R ^ J.degree := hJ
  have hx : xDegree (Finsupp.mapDomain Sum.inl J : Fin m ⊕ Fin M1 →₀ ℕ) = J.degree := by
    unfold xDegree
    rw [Finsupp.sum_mapDomain_index (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> simp)]
    rfl
  have hy : yDegree (Finsupp.mapDomain Sum.inl J : Fin m ⊕ Fin M1 →₀ ℕ) = 0 := by
    unfold yDegree
    rw [Finsupp.sum_mapDomain_index (fun i => by cases i <;> rfl) (fun i a b => by cases i <;> simp)]
    simp [Finsupp.sum]
  show δ ≤ ‖f (Finsupp.mapDomain Sum.inl J)‖ * weight R 0 (Finsupp.mapDomain Sum.inl J)
  rw [weight, hx, hy, pow_zero, mul_one]
  exact hJ'

theorem isRestrictedWeighted_C {σ : Type} (w : (σ →₀ ℕ) → ℝ) (c : E) : IsRestrictedWeighted w (MvPowerSeries.C c : MvPowerSeries σ E) := by
  rw [← MvPolynomial.coe_C]; exact isRestrictedWeighted_coe w _

theorem isRestrictedWeighted_X {σ : Type} (w : (σ →₀ ℕ) → ℝ) (s : σ) : IsRestrictedWeighted w (MvPowerSeries.X s : MvPowerSeries σ E) := by
  rw [← MvPolynomial.coe_X]; exact isRestrictedWeighted_coe w _

theorem isRestrictedWeighted_one {σ : Type} (w : (σ →₀ ℕ) → ℝ) : IsRestrictedWeighted w (1 : MvPowerSeries σ E) := by
  rw [← MvPolynomial.coe_one]; exact isRestrictedWeighted_coe w _

theorem isRestrictedWeighted_eval₂ {σ τ : Type} {κ : Type u} [CommSemiring κ] {w : (σ →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I)
    (hwm : ∀ I J, w (I + J) = w I * w J) (g : κ →+* MvPowerSeries σ E) (hg : ∀ c, IsRestrictedWeighted w (g c))
    (v : τ → MvPowerSeries σ E) (hv : ∀ n, IsRestrictedWeighted w (v n)) (φ : MvPolynomial τ κ) :
    IsRestrictedWeighted w (MvPolynomial.eval₂ g v φ) := by
  induction φ using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact hg c
  | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact isRestrictedWeighted_add hw hp hq
  | mul_X p n hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact isRestrictedWeighted_mul hw hwm hp (hv n)

theorem isRestrictedWeighted_frameCoordInl {m M1 : ℕ} (w : (Fin m ⊕ Fin M1 →₀ ℕ) → ℝ) (l : Fin m) :
    IsRestrictedWeighted w (frameCoordInl l : MvPowerSeries (Fin m ⊕ Fin M1) E) := by
  unfold frameCoordInl; split_ifs
  · exact isRestrictedWeighted_one w
  · exact isRestrictedWeighted_X w _

theorem isRestrictedWeighted_frameLinearForms {m M1 : ℕ} {w : (Fin m ⊕ Fin M1 →₀ ℕ) → ℝ} (hw : ∀ I, 0 ≤ w I)
    (hwm : ∀ I J, w (I + J) = w I * w J) (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E)
    (n : Fin m ⊕ Fin M1) : IsRestrictedWeighted w (frameLinearForms M a n) := by
  have hl : ∀ l, IsRestrictedWeighted w (∑ l', MvPowerSeries.C (M⁻¹ l l') * (frameCoordInl l' : MvPowerSeries (Fin m ⊕ Fin M1) E)) :=
    fun l => isRestrictedWeighted_sum hw _ _ fun l' => isRestrictedWeighted_mul hw hwm (isRestrictedWeighted_C w _) (isRestrictedWeighted_frameCoordInl w l')
  cases n with
  | inl l => exact hl l
  | inr r =>
    exact isRestrictedWeighted_add hw (isRestrictedWeighted_X w _) (isRestrictedWeighted_sum hw _ _ fun l => isRestrictedWeighted_mul hw hwm (isRestrictedWeighted_C w _) (hl l))

theorem exists_one_lt_radius_bound_lt_one {m : ℕ} {g : MvPowerSeries (Fin m) E} {R0 c : ℝ} (hR0 : 1 < R0)
    (hg : IsRestrictedWeighted (fun I : Fin m →₀ ℕ => R0 ^ I.degree) g) (hc1 : c < 1) (hgc : ∀ I, ‖g I‖ ≤ c) :
    ∃ r : ℝ, 1 < r ∧ r ≤ R0 ∧ ∃ b : ℝ, b < 1 ∧ ∀ I, ‖g I‖ * r ^ I.degree ≤ b := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hgc 0)
  have hc' : c < (1 + c) / 2 := by linarith
  have hc'1 : (1 + c) / 2 < 1 := by linarith
  have hS := hg ((1 + c) / 2) (by linarith)
  obtain ⟨D, hD⟩ := (hS.image (fun I : Fin m →₀ ℕ => I.degree)).bddAbove
  have hcont : ContinuousAt (fun x : ℝ => c * x ^ D) 1 :=
    (continuous_const.mul (continuous_pow D)).continuousAt
  have hev : ∀ᶠ x in nhds (1 : ℝ), c * x ^ D < (1 + c) / 2 :=
    hcont.eventually (gt_mem_nhds (by simpa using hc'))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hr1 : 1 < min R0 (1 + ε / 2) := lt_min hR0 (by linarith)
  refine ⟨min R0 (1 + ε / 2), hr1, min_le_left _ _, (1 + c) / 2, hc'1, fun I => ?_⟩
  by_cases hI : (1 + c) / 2 ≤ ‖g I‖ * R0 ^ I.degree
  · have hdeg : I.degree ≤ D := hD ⟨I, hI, rfl⟩
    have hrD : c * (min R0 (1 + ε / 2)) ^ D < (1 + c) / 2 := by
      apply hball
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_right R0 (1 + ε / 2)]
    calc ‖g I‖ * (min R0 (1 + ε / 2)) ^ I.degree ≤ c * (min R0 (1 + ε / 2)) ^ D :=
          mul_le_mul (hgc I) (pow_le_pow_right₀ hr1.le hdeg) (by positivity) hc0
    _ ≤ (1 + c) / 2 := hrD.le
  · calc ‖g I‖ * (min R0 (1 + ε / 2)) ^ I.degree ≤ ‖g I‖ * R0 ^ I.degree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (min_le_left _ _) _) (norm_nonneg _)
    _ ≤ (1 + c) / 2 := (not_le.1 hI).le

theorem norm_lt_one_of_residue_eq_zero (a : (NormedField.valuation (K := E)).valuationSubring)
    (h : IsLocalRing.residue _ a = 0) : ‖(a : E)‖ < 1 := by
  have hm : a ∈ IsLocalRing.maximalIdeal _ := (IsLocalRing.residue_eq_zero_iff a).1 h
  have hle : ‖(a : E)‖ ≤ 1 := by
    have h1 : ‖(a : E)‖₊ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 a.2
    exact_mod_cast h1
  refine lt_of_le_of_ne hle fun heq => ?_
  have ha0 : (a : E) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
  have hinv : (a : E)⁻¹ ∈ (NormedField.valuation (K := E)).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    have : ‖(a : E)⁻¹‖ ≤ 1 := by rw [norm_inv, heq, inv_one]
    exact_mod_cast this
  have hmul : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
  have hu : IsUnit a := ⟨⟨a, ⟨_, hinv⟩, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  exact ((IsLocalRing.mem_maximalIdeal a).1 hm) hu

theorem exists_truncation_totalDegree_le {m : ℕ} (G : MvPowerSeries (Fin m) E) (d : ℕ) :
    ∃ G0 : MvPolynomial (Fin m) E, G0.totalDegree ≤ d ∧ ∀ I, MvPowerSeries.coeff I (G0 : MvPowerSeries (Fin m) E) =
      if I.degree ≤ d then MvPowerSeries.coeff I G else 0 := by
  classical
  have hfin := Finsupp.finite_of_degree_le (σ := Fin m) d
  refine ⟨truncOn hfin.toFinset G, ?_, fun I => ?_⟩
  · refine Finset.sup_le fun s hs => ?_
    have hc := MvPolynomial.mem_support_iff.1 hs
    have hs' : s ∈ hfin.toFinset := by
      by_contra hn
      apply hc
      have := coeff_truncOn hfin.toFinset G s
      rw [MvPolynomial.coeff_coe, if_neg hn] at this
      exact this
    exact hfin.mem_toFinset.1 hs'
  · rw [coeff_truncOn]
    by_cases hI : I.degree ≤ d
    · rw [if_pos (hfin.mem_toFinset.2 hI), if_pos hI]
    · rw [if_neg (fun h => hI (hfin.mem_toFinset.1 h)), if_neg hI]

end

section
theorem norm_sub_le_max {E : Type u} [NormedField E] [IsUltrametricDist E] (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max x (-y)

variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]

theorem isRestrictedWeighted_pow_degree_relationsAtZero (F : FrobeniusFiniteFrame p E κ) {R0 : ℝ} (hR0 : 1 ≤ R0) (hρ : F.ρ * R0 < 1) (i : Fin F.nf) :
    IsRestrictedWeighted (fun I : Fin F.m →₀ ℕ => R0 ^ I.degree) (F.relationsAtZero i) := by
  have hw := weight_nonneg (m := F.m) (M1 := F.M1) (by linarith : (0 : ℝ) ≤ R0) (le_refl (0 : ℝ))
  have hwm := weight_add (m := F.m) (M1 := F.M1) R0 0
  unfold FrobeniusFiniteFrame.relationsAtZero FrobeniusFiniteFrame.relationSeries
  exact isRestrictedWeighted_restrictYZero (isRestrictedWeighted_eval₂ hw hwm F.alT
    (fun c => isRestrictedWeighted_weight_of_isWeightedRestricted (F.alT_in R0 0 hR0 le_rfl zero_lt_one hρ c)) _ (isRestrictedWeighted_frameLinearForms hw hwm F.M F.a) (F.f i))

theorem exists_lowDegree_lift_add_small_of_isReduction (F : FrobeniusFiniteFrame p E κ) {R0 : ℝ} (hR0 : 1 < R0)
    (hF0 : ∀ i, IsRestrictedWeighted (fun I : Fin F.m →₀ ℕ => R0 ^ I.degree) (F.relationsAtZero i))
    (Gb : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (hGbd : Gb.totalDegree ≤ F.dg)
    (G : MvPowerSeries (Fin F.m) E) (hGi : CoeffNormLeOne G) (hGr : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hMemRelations : F.MemIdealRelationsAtZeroWithUnit G) (hGIsReduction : Desingularization.NonarchimedeanAnalysis.IsReduction G Gb) :
    ∃ (G0 : MvPolynomial (Fin F.m) E) (G1 : MvPowerSeries (Fin F.m) E) (r b : ℝ), 1 < r ∧ r ≤ R0 ∧ b < 1 ∧
      G0.totalDegree ≤ F.dg ∧ (∀ I, ‖G0.coeff I‖ ≤ 1) ∧ Desingularization.NonarchimedeanAnalysis.IsReduction (G0 : MvPowerSeries (Fin F.m) E) Gb ∧
      (∀ R'', F.MemIdealRelationsAtZeroWithUnitOfRadius R'' ((G0 : MvPowerSeries (Fin F.m) E) + G1)) ∧ ∀ I, ‖G1 I‖ * r ^ I.degree ≤ b := by
  classical
  obtain ⟨G0, hG0d, hG0c⟩ := exists_truncation_totalDegree_le G F.dg
  have hh : ∀ I, (G - (G0 : MvPowerSeries (Fin F.m) E)) I =
      if I.degree ≤ F.dg then 0 else MvPowerSeries.coeff I G := by
    intro I
    have e : (G - (G0 : MvPowerSeries (Fin F.m) E)) I =
        MvPowerSeries.coeff I G - MvPowerSeries.coeff I (G0 : MvPowerSeries (Fin F.m) E) := rfl
    rw [e, hG0c I]
    split_ifs
    · exact sub_self _
    · exact sub_zero _
  have hlt : ∀ I, ‖(G - (G0 : MvPowerSeries (Fin F.m) E)) I‖ < 1 := by
    intro I
    rw [hh I]
    split_ifs with hI
    · rw [norm_zero]; exact one_pos
    · obtain ⟨a, ha, hres⟩ := hGIsReduction I
      have hz : Gb.coeff I = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply]; exact lt_of_le_of_lt hGbd (not_le.1 hI))
      rw [hz] at hres
      have h1 := norm_lt_one_of_residue_eq_zero a hres
      rw [ha] at h1
      exact h1
  have hhr : Desingularization.NonarchimedeanAnalysis.IsRestricted (G - (G0 : MvPowerSeries (Fin F.m) E)) := by
    intro ε hε
    refine (hGr ε hε).subset ?_
    intro I hI
    have hI' : ε ≤ ‖(G - (G0 : MvPowerSeries (Fin F.m) E)) I‖ := hI
    rw [hh I] at hI'
    split_ifs at hI' with hd
    · rw [norm_zero] at hI'; linarith
    · exact hI'
  obtain ⟨c, hc0, hc1, hcb⟩ := exists_lt_one_bound_of_isRestricted hhr hlt
  have hw : ∀ I : Fin F.m →₀ ℕ, 0 ≤ R0 ^ I.degree := fun I => pow_degree_nonneg (by linarith) I
  have hwm : ∀ I J : Fin F.m →₀ ℕ, R0 ^ (I + J).degree = R0 ^ I.degree * R0 ^ J.degree := pow_degree_add R0
  have hbd : ∀ f : MvPowerSeries (Fin F.m) E, IsRestrictedWeighted (fun I : Fin F.m →₀ ℕ => R0 ^ I.degree) f →
      ∃ B, 0 ≤ B ∧ ∀ J, ‖f J‖ ≤ B := by
    intro f hf
    obtain ⟨B, hB, hfB⟩ := exists_bound_of_isRestrictedWeighted hw hf
    refine ⟨B, hB.le, fun J => le_trans ?_ (hfB J)⟩
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR0.le)
  obtain ⟨q, q0, hq, hq0, hGe⟩ := hMemRelations
  have hX : IsRestrictedWeighted (fun I : Fin F.m →₀ ℕ => R0 ^ I.degree)
      ((X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) E)) := isRestrictedWeighted_sub hw (isRestrictedWeighted_X _ _) (isRestrictedWeighted_one _)
  obtain ⟨BX, _, hXb⟩ := hbd _ hX
  have hpair : ∀ i, ∃ q' : MvPolynomial (Fin F.m) E,
      ∀ I, ‖((q i - (q' : MvPowerSeries (Fin F.m) E)) * F.relationsAtZero i) I‖ ≤ c := by
    intro i
    obtain ⟨B, _, hFB⟩ := hbd _ (hF0 i)
    exact exists_mvPolynomial_norm_coeff_sub_mul_le (hq i) hFB hc0
  choose q' hq' using hpair
  obtain ⟨q0', hq0'⟩ := exists_mvPolynomial_norm_coeff_sub_mul_le hq0 hXb hc0
  obtain ⟨S, hS⟩ : ∃ S : MvPowerSeries (Fin F.m) E, S = ∑ i, (q' i : MvPowerSeries (Fin F.m) E) * F.relationsAtZero i +
      (q0' : MvPowerSeries (Fin F.m) E) * (X ⟨0, F.m_pos⟩ - 1) := ⟨_, rfl⟩
  have hid : S - (G0 : MvPowerSeries (Fin F.m) E) = (G - (G0 : MvPowerSeries (Fin F.m) E)) -
      ∑ i, (q i - (q' i : MvPowerSeries (Fin F.m) E)) * F.relationsAtZero i -
      (q0 - (q0' : MvPowerSeries (Fin F.m) E)) * (X ⟨0, F.m_pos⟩ - 1) := by
    rw [hS, hGe]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
  have hG1c : ∀ I, ‖(S - (G0 : MvPowerSeries (Fin F.m) E)) I‖ ≤ c := by
    intro I
    change ‖MvPowerSeries.coeff I (S - (G0 : MvPowerSeries (Fin F.m) E))‖ ≤ c
    rw [hid, map_sub, map_sub, map_sum]
    refine (norm_sub_le_max _ _).trans (max_le ((norm_sub_le_max _ _).trans
      (max_le (hcb I) ?_)) (hq0' I))
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0.le (fun i _ => hq' i I)
  have hG1r : IsRestrictedWeighted (fun I : Fin F.m →₀ ℕ => R0 ^ I.degree) (S - (G0 : MvPowerSeries (Fin F.m) E)) := by
    rw [hS]
    exact isRestrictedWeighted_sub hw (isRestrictedWeighted_add hw (isRestrictedWeighted_sum hw _ _ fun i => isRestrictedWeighted_mul hw hwm (isRestrictedWeighted_coe _ _) (hF0 i))
      (isRestrictedWeighted_mul hw hwm (isRestrictedWeighted_coe _ _) hX)) (isRestrictedWeighted_coe _ _)
  obtain ⟨r, hr1, hrR0, b, hb1, hbb⟩ := exists_one_lt_radius_bound_lt_one hR0 hG1r hc1 hG1c
  refine ⟨G0, S - (G0 : MvPowerSeries (Fin F.m) E), r, b, hr1, hrR0, hb1, hG0d, ?_, ?_, ?_, hbb⟩
  · intro I
    have e := hG0c I
    rw [MvPolynomial.coeff_coe] at e
    rw [e]
    split_ifs
    · exact hGi I
    · rw [norm_zero]; exact zero_le_one
  · intro I
    by_cases hd : I.degree ≤ F.dg
    · obtain ⟨a, ha, hres⟩ := hGIsReduction I
      exact ⟨a, by rw [hG0c I, if_pos hd]; exact ha, hres⟩
    · refine ⟨0, by rw [hG0c I, if_neg hd]; rfl, ?_⟩
      rw [map_zero, MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        (by rw [← Finsupp.degree_apply]; exact lt_of_le_of_lt hGbd (not_le.1 hd))]
  · intro R''
    refine ⟨fun i => (q' i : MvPowerSeries (Fin F.m) E), (q0' : MvPowerSeries (Fin F.m) E),
      fun i => isRestrictedWeighted_coe (fun I : Fin F.m →₀ ℕ => R'' ^ I.degree) _,
      isRestrictedWeighted_coe (fun I : Fin F.m →₀ ℕ => R'' ^ I.degree) _, ?_⟩
    rw [add_sub_cancel, hS]

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RestrictedWeightedSeries

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.RestrictedWeightedSeries

theorem existsLiftOfRelationsXZeroEqOne (p : ℕ) : ExistsLiftOfRelationsXZeroEqOne p := by
  intro E _ _ _ κ _ F R hIb hR a Gb hGb
  have hm0 : 0 ≤ max F.ρ 0 := le_max_right _ _
  have hm1 : max F.ρ 0 < 1 := max_lt F.ρ_lt one_pos
  have h2 : 1 < 2 / (1 + max F.ρ 0) := by rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨R0, hR0def⟩ : ∃ R0 : ℝ, R0 = min R (2 / (1 + max F.ρ 0)) := ⟨_, rfl⟩
  have hR0 : 1 < R0 := by rw [hR0def]; exact lt_min hR h2
  have hR0R : R0 ≤ R := by rw [hR0def]; exact min_le_left _ _
  have hρ : F.ρ * R0 < 1 := by
    have hR0pos : 0 < R0 := by linarith
    calc F.ρ * R0 ≤ max F.ρ 0 * R0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0pos.le
    _ ≤ max F.ρ 0 * (2 / (1 + max F.ρ 0)) :=
        mul_le_mul_of_nonneg_left (by rw [hR0def]; exact min_le_right _ _) hm0
    _ < 1 := by rw [mul_div_assoc', div_lt_one (by linarith)]; linarith
  have hF0 := fun i => isRestrictedWeighted_pow_degree_relationsAtZero F hR0.le hρ i
  have hExistsSplit : ∀ s, ∃ (G0 : MvPolynomial (Fin F.m) E) (G1 : MvPowerSeries (Fin F.m) E) (r b : ℝ),
      1 < r ∧ r ≤ R0 ∧ b < 1 ∧
      G0.totalDegree ≤ F.dg ∧ (∀ I, ‖G0.coeff I‖ ≤ 1) ∧ Desingularization.NonarchimedeanAnalysis.IsReduction (G0 : MvPowerSeries (Fin F.m) E) (Gb s) ∧
      (∀ R'', F.MemIdealRelationsAtZeroWithUnitOfRadius R'' ((G0 : MvPowerSeries (Fin F.m) E) + G1)) ∧ ∀ I, ‖G1 I‖ * r ^ I.degree ≤ b := by
    intro s
    obtain ⟨hd, G, hGi, hGr, hMemRelations, hGIsReduction⟩ := (hIb (Gb s)).1 (hGb s)
    exact exists_lowDegree_lift_add_small_of_isReduction F hR0 hF0 (Gb s) hd G hGi hGr hMemRelations hGIsReduction
  choose G0 G1 r b hr1 hrR0 hb1 hG0d hG0c hG0r hIn hbd using hExistsSplit
  obtain ⟨rr, hrr⟩ : ∃ x : ℝ, x = (insert R0 (Finset.univ.image r)).min' (Finset.insert_nonempty _ _) :=
    ⟨_, rfl⟩
  obtain ⟨bb, hbbd⟩ : ∃ x : ℝ, x = (insert (1 / 2) (Finset.univ.image b)).max' (Finset.insert_nonempty _ _) :=
    ⟨_, rfl⟩
  have hrr1 : 1 < rr := by
    have hmem : rr ∈ insert R0 (Finset.univ.image r) := by rw [hrr]; exact Finset.min'_mem _ _
    rcases Finset.mem_insert.1 hmem with h | h
    · rw [h]; exact hR0
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.1 h
      rw [← hs]; exact hr1 s
  have hrrR : rr ≤ R0 := by rw [hrr]; exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hrrs : ∀ s, rr ≤ r s := fun s => by
    rw [hrr]
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  have hbb1 : bb < 1 := by
    have hmem : bb ∈ insert (1 / 2) (Finset.univ.image b) := by rw [hbbd]; exact Finset.max'_mem _ _
    rcases Finset.mem_insert.1 hmem with h | h
    · rw [h]; norm_num
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.1 h
      rw [← hs]; exact hb1 s
  have hbbpos : 0 < bb := by
    have : (1 / 2 : ℝ) ≤ bb := by rw [hbbd]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    linarith
  have hbbs : ∀ s, b s ≤ bb := fun s => by
    rw [hbbd]
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  refine ⟨-Real.log bb, rr, G0, G1, ?_, hrr1, hrrR.trans hR0R,
    fun s => ⟨hG0d s, hG0c s, hG0r s, hIn s rr, ?_⟩⟩
  · have := Real.log_neg hbbpos hbb1; linarith
  · rw [neg_neg, Real.exp_log hbbpos]
    refine ciSup_le fun I => ?_
    calc ‖G1 s I‖ * rr ^ I.degree ≤ ‖G1 s I‖ * r s ^ I.degree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hrrs s) _) (norm_nonneg _)
    _ ≤ b s := hbd s I
    _ ≤ bb := hbbs s

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

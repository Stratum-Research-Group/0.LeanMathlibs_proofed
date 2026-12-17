import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ModelGluingConditions

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.RealPowerOfNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem rpow_le_rpow_iff {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) : a ^ t ≤ b ^ t ↔ a ≤ b :=
  Real.rpow_le_rpow_iff ha hb ht

theorem rpow_lt_rpow_iff {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) : a ^ t < b ^ t ↔ a < b :=
  Real.rpow_lt_rpow_iff ha hb ht

noncomputable def rpow (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) : SeminormPoint k K where
  R := w.R
  v := fun x => w.v x ^ t
  junk x hx := by simp [w.junk x hx, Real.zero_rpow ht.ne']
  nonneg x := Real.rpow_nonneg (w.nonneg x) t
  one := by simp [w.one]
  mul x hx y hy := by rw [w.mul x hx y hy, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  add x hx y hy := by
    have h := Real.rpow_le_rpow (w.nonneg _) (w.add x hx y hy) ht.le
    rcases le_total (w.v x) (w.v y) with h' | h'
    · rw [max_eq_right h'] at h
      rwa [max_eq_right (Real.rpow_le_rpow (w.nonneg _) h' ht.le)]
    · rw [max_eq_left h'] at h
      rwa [max_eq_left (Real.rpow_le_rpow (w.nonneg _) h' ht.le)]
  triv c := Real.rpow_le_one (w.nonneg _) (w.triv c) ht.le
  supp x hx := by rw [← w.supp x hx]; exact Real.rpow_eq_zero (w.nonneg x) ht.ne'

theorem toFun_rpow (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) (x : K) : (rpow w t ht).v x = w.v x ^ t := rfl

theorem support_rpow (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) : (rpow w t ht).R = w.R := rfl

theorem hasCenter_rpow_iff (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) (R : Subalgebra k K) :
    (rpow w t ht).HasCenterOn R ↔ w.HasCenterOn R := by
  unfold SeminormPoint.HasCenterOn
  simp only [support_rpow, toFun_rpow]
  have e1 : ∀ f, w.v f ^ t ≤ 1 ↔ w.v f ≤ 1 := fun f => by
    conv_lhs => rw [← Real.one_rpow t]
    exact rpow_le_rpow_iff (w.nonneg f) zero_le_one ht
  have e2 : ∀ f, w.v f ^ t < 1 ↔ w.v f < 1 := fun f => by
    conv_lhs => rw [← Real.one_rpow t]
    exact rpow_lt_rpow_iff (w.nonneg f) zero_le_one ht
  simp only [e1, e2]

theorem sSup_image_rpow {S : Set ℝ} (hS : ∀ x ∈ S, 0 ≤ x) {t : ℝ} (ht : 0 < t) :
    sSup ((fun x => x ^ t) '' S) = sSup S ^ t := by
  by_cases hne : S.Nonempty
  · by_cases hb : BddAbove S
    · let f : ℝ → ℝ := fun x => (max x 0) ^ t
      have hm : Monotone f := fun a b h =>
        Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) ht.le
      have hc : Continuous f := (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr ht.le)
      have e1 : f '' S = (fun x => x ^ t) '' S :=
        Set.image_congr (fun x hx => by simp only [f, max_eq_left (hS x hx)])
      have h0 : 0 ≤ sSup S := le_csSup_of_le hb hne.some_mem (hS _ hne.some_mem)
      rw [← e1, ← hm.map_csSup_of_continuousAt hc.continuousAt hne hb]
      simp only [f, max_eq_left h0]
    · have hb' : ¬ BddAbove ((fun x => x ^ t) '' S) := by
        rintro ⟨M, hM⟩
        apply hb
        refine ⟨(max M 0) ^ t⁻¹, fun x hx => ?_⟩
        have h1 : x ^ t ≤ M := hM ⟨x, hx, rfl⟩
        calc x = (x ^ t) ^ t⁻¹ := (Real.rpow_rpow_inv (hS x hx) ht.ne').symm
          _ ≤ (max M 0) ^ t⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg (hS x hx) _)
              (le_max_of_le_left h1) (inv_nonneg.2 ht.le)
      rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb', Real.zero_rpow ht.ne']
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    simp [Real.zero_rpow ht.ne']

theorem idealNorm_rpow (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) :
    idealNorm W J (rpow w t ht) = idealNorm W J w ^ t := by
  unfold idealNorm
  rw [← sSup_image_rpow (by rintro _ ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f) ht]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨_, ⟨R, hR, (hasCenter_rpow_iff w ht R).1 c, f, hf, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨R, hR, c, f, hf, rfl⟩, rfl⟩
    exact ⟨R, hR, (hasCenter_rpow_iff w ht R).2 c, f, hf, rfl⟩

theorem gaussNorm_rpow {σ : Type} (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) (g : MvPowerSeries σ K) :
    gaussNorm (rpow w t ht) g = gaussNorm w g ^ t := by
  unfold gaussNorm
  show sSup (Set.range _) = sSup (Set.range _) ^ t
  rw [← sSup_image_rpow (by rintro _ ⟨d, rfl⟩; exact w.nonneg _) ht, ← Set.range_comp]
  rfl

theorem idealNorm_nonneg (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) : 0 ≤ idealNorm W J w :=
  Real.sSup_nonneg (by rintro _ ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)

theorem gaussNorm_nonneg {σ : Type} (w : SeminormPoint k K) (g : MvPowerSeries σ K) : 0 ≤ gaussNorm w g :=
  Real.iSup_nonneg (fun _ => w.nonneg _)

theorem gaussNorm_le_idealNorm_rpow_iff {σ : Type} (W : BirationalSpace k K) (J : IdealSheaf k K) (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t)
    (g : MvPowerSeries σ K) : gaussNorm (rpow w t ht) g ≤ idealNorm W J (rpow w t ht) ↔ gaussNorm w g ≤ idealNorm W J w := by
  rw [gaussNorm_rpow, idealNorm_rpow]
  exact rpow_le_rpow_iff (gaussNorm_nonneg w g) (idealNorm_nonneg W J w) ht

theorem modelControlsIdealAt_rpow_iff {j : ℕ} (F : TorusVarietyWithBoundary k K j) (I J : IdealSheaf k K) (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) :
    ModelControlsIdealAt F I J (rpow w t ht) ↔ ModelControlsIdealAt F I J w := by
  unfold ModelControlsIdealAt HasTaylorFamily
  simp only [hasCenter_rpow_iff, gaussNorm_le_idealNorm_rpow_iff]

theorem rpow_mem_tube_iff {j : ℕ} (F : TorusVarietyWithBoundary k K j) (A : BirationalSpace k K) (w : SeminormPoint k K) {t : ℝ} (ht : 0 < t) :
    rpow w t ht ∈ F.tube A ↔ w ∈ F.tube A := by
  unfold TorusVarietyWithBoundary.tube
  simp only [Set.mem_ofPred_eq, support_rpow, hasCenter_rpow_iff]

theorem neg_one_div_log_pos {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : 0 < -1 / Real.log c :=
  div_pos_of_neg_of_neg (by norm_num) (Real.log_neg h0 h1)

theorem rpow_mem_normalizedTube {j : ℕ} (F : TorusVarietyWithBoundary k K j) (w : SeminormPoint k K) (hw : w ∈ F.tube F.X) (h0 : 0 < idealNorm F.X F.π w)
    (h1 : idealNorm F.X F.π w < 1) : rpow w _ (neg_one_div_log_pos h0 h1) ∈ F.normalizedTube := by
  refine ⟨(rpow_mem_tube_iff F F.X w _).2 hw, ?_⟩
  rw [idealNorm_rpow, Real.rpow_def_of_pos h0]
  congr 1
  have : Real.log (idealNorm F.X F.π w) ≠ 0 := (Real.log_neg h0 h1).ne
  field_simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.RealPowerOfNorm

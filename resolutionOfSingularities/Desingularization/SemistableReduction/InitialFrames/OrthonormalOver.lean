import Desingularization.SemistableReduction.InitialFrames.FullHullFrobenius
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FiniteBestApproximation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (F : Subfield Q)

def IsOrthonormalOver {m : ℕ} (w : Fin m → Q) : Prop :=
  ∀ y : Fin m → Q, (∀ b, y b ∈ F) → ∀ a, ‖y a‖ ≤ ‖∑ b, y b * w b‖

theorem smul_eq_coe_mul (c : F) (x : Q) : c • x = (c : Q) * x := rfl

theorem linearIndependent_of_isOrthonormalOver {m : ℕ} {w : Fin m → Q} (hw : IsOrthonormalOver F w) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := hw (fun b => (g b : Q)) (fun b => (g b).2) i
  have h0 : ∑ b, (g b : Q) * w b = 0 := by
    rw [← hg]; exact Finset.sum_congr rfl fun b _ => (smul_eq_coe_mul F _ _).symm
  rw [h0, norm_zero] at h1
  exact Subtype.ext (norm_le_zero_iff.mp h1)

theorem isOrthonormalOver_comp_equiv {m m' : ℕ} {w : Fin m → Q} (hw : IsOrthonormalOver F w) (e : Fin m' ≃ Fin m) : IsOrthonormalOver F (w ∘ e) := by
  intro y hy a
  have h1 := hw (y ∘ e.symm) (fun b => hy _) (e a)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [← Equiv.sum_comp e]; simp

theorem exists_norm_sub_sum_le_of_sphericallyComplete (hF : Desingularization.AbsorbingWords.SphericallyComplete F) {m : ℕ} (w : Fin m → Q) (x : Q) :
    ∃ c : Fin m → F, ∀ c' : Fin m → F,
      ‖x - ∑ i, (c i : Q) * w i‖ ≤ ‖x - ∑ i, (c' i : Q) * w i‖ := by
  obtain ⟨c, hc⟩ := BestApproximation.exists_forall_norm_sub_sum_smul_le (N := 1) F hF m (fun i _ => w i) (fun _ => x)
  refine ⟨c, fun c' => ?_⟩
  have e : ∀ c : Fin m → F, ((fun _ : Fin 1 => x) - ∑ i, (c i : Q) • (fun _ : Fin 1 => w i)) =
      fun _ => x - ∑ i, (c i : Q) * w i := by
    intro c; funext z; simp [Finset.sum_apply]
  have h1 := hc c'
  rw [e, e, pi_norm_const, pi_norm_const] at h1
  exact h1

theorem sum_coe_mul_mem_of_forall_mem {m : ℕ} (c : Fin m → F) (w : Fin m → Q) (V : Submodule F Q) (hw : ∀ i, w i ∈ V) :
    ∑ i, (c i : Q) * w i ∈ V :=
  V.sum_mem fun i _ => by rw [← smul_eq_coe_mul]; exact V.smul_mem _ (hw i)

theorem exists_isOrthonormalOver_snoc_of_not_mem_span (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    {m : ℕ} {w : Fin m → Q} (hw : IsOrthonormalOver F w) (V : Submodule F Q) (hwV : ∀ i, w i ∈ V) {x : Q}
    (hxV : x ∈ V) (hx : x ∉ Submodule.span F (Set.range w)) :
    ∃ u ∈ V, ‖u‖ = 1 ∧ IsOrthonormalOver F (Fin.snoc w u : Fin (m + 1) → Q) := by
  obtain ⟨c, hc⟩ := exists_norm_sub_sum_le_of_sphericallyComplete F hF w x
  set u0 := x - ∑ i, (c i : Q) * w i with hu0
  have hu0ne : u0 ≠ 0 := by
    intro h0; apply hx
    rw [hu0, sub_eq_zero] at h0
    rw [h0]
    exact sum_coe_mul_mem_of_forall_mem F c w _ fun i => Submodule.subset_span ⟨i, rfl⟩
  have hn0 : 0 < ‖u0‖ := norm_pos_iff.mpr hu0ne
  obtain ⟨e, heF, he⟩ := hv ‖u0‖ hn0
  have he0 : e ≠ 0 := by rintro rfl; rw [norm_zero] at he; exact hn0.ne he
  refine ⟨e⁻¹ * u0, ?_, ?_, ?_⟩
  · have h1 : e⁻¹ * u0 = ((⟨e⁻¹, F.inv_mem heF⟩ : F) : Q) * u0 := rfl
    rw [h1, ← smul_eq_coe_mul]
    exact V.smul_mem _ (V.sub_mem hxV (sum_coe_mul_mem_of_forall_mem F c w V hwV))
  · rw [norm_mul, norm_inv, he, inv_mul_cancel₀ hn0.ne']
  · intro y hy a
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set S := ∑ i : Fin m, y (Fin.castSucc i) * w i with hS
    set z := y (Fin.last m) with hz
    have h1 : ‖z‖ ≤ ‖S + z * (e⁻¹ * u0)‖ := by
      by_cases hz0 : z = 0
      · rw [hz0, norm_zero]; exact norm_nonneg _
      · have hmem : ∀ i, e * z⁻¹ * y (Fin.castSucc i) ∈ F := fun i =>
          F.mul_mem (F.mul_mem heF (F.inv_mem (hy _))) (hy _)
        set c' : Fin m → F := fun i => c i - ⟨e * z⁻¹ * y (Fin.castSucc i), hmem i⟩ with hc'
        have hsum : ∑ i, (c' i : Q) * w i = ∑ i, (c i : Q) * w i - e * z⁻¹ * S := by
          rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hc', Subfield.coe_sub]
          ring
        have key : S + z * (e⁻¹ * u0) = (z * e⁻¹) * (x - ∑ i, (c' i : Q) * w i) := by
          rw [hsum, hu0]
          field_simp
          ring
        rw [key, norm_mul, norm_mul, norm_inv, he]
        have h2 := hc c'
        calc ‖z‖ = ‖z‖ * ‖u0‖⁻¹ * ‖u0‖ := by field_simp
          _ ≤ ‖z‖ * ‖u0‖⁻¹ * ‖x - ∑ i, (c' i : Q) * w i‖ := by gcongr
    have hzu : ‖z * (e⁻¹ * u0)‖ = ‖z‖ := by
      rw [norm_mul, norm_mul, norm_inv, he, inv_mul_cancel₀ hn0.ne', mul_one]
    have h2 : ‖S‖ ≤ ‖S + z * (e⁻¹ * u0)‖ := by
      have h3 := IsUltrametricDist.norm_add_le_max (S + z * (e⁻¹ * u0)) (-(z * (e⁻¹ * u0)))
      rw [← sub_eq_add_neg, add_sub_cancel_right, norm_neg, hzu] at h3
      exact h3.trans (max_le le_rfl h1)
    induction a using Fin.lastCases with
    | last => exact h1
    | cast i => exact (hw (fun b => y (Fin.castSucc b)) (fun b => hy _) i).trans h2

theorem exists_isOrthonormalOver_extend_finrank (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    (V : Submodule F Q) [FiniteDimensional F V] (R : ℕ) (hR : Module.finrank F V = R) :
    ∀ k m (w : Fin m → Q) (hk : m + k = R), IsOrthonormalOver F w → (∀ i, w i ∈ V) →
    ∃ w' : Fin R → Q, IsOrthonormalOver F w' ∧ (∀ i, w' i ∈ V) ∧
      (∀ i : Fin m, w' (Fin.castLE (Nat.le.intro hk) i) = w i) ∧
      ∀ i : Fin R, m ≤ (i : ℕ) → ‖w' i‖ = 1 := by
  intro k
  induction k with
  | zero =>
    intro m w hk hw hwV
    have e : R = m := by omega
    exact ⟨w ∘ finCongr e, isOrthonormalOver_comp_equiv F hw _, fun i => hwV _, fun i => congrArg w (Fin.ext rfl),
      fun i hi => absurd i.isLt (by omega)⟩
  | succ k ih =>
    intro m w hk hw hwV
    have hnot : ¬ V ≤ Submodule.span F (Set.range w) := by
      intro hle
      have : FiniteDimensional F (Submodule.span F (Set.range w)) :=
        FiniteDimensional.span_of_finite F (Set.finite_range w)
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalOver F hw), Fintype.card_fin, hR] at h1
      omega
    obtain ⟨x, hxV, hx⟩ := SetLike.not_le_iff_exists.mp hnot
    obtain ⟨u, huV, hu1, hon⟩ := exists_isOrthonormalOver_snoc_of_not_mem_span F hF hv hw V hwV hxV hx
    have hwV' : ∀ i, (Fin.snoc w u : Fin (m + 1) → Q) i ∈ V := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa using huV
      | cast i => simpa using hwV i
    obtain ⟨w', h1, h2, h3, h4⟩ := ih (m + 1) (Fin.snoc w u) (by omega) hon hwV'
    refine ⟨w', h1, h2, fun i => ?_, fun i hi => ?_⟩
    · have := h3 (Fin.castSucc i)
      rw [Fin.snoc_castSucc] at this
      rw [← this]; exact congrArg w' (Fin.ext rfl)
    · rcases Nat.lt_or_ge m i with h | h
      · exact h4 i h
      · have e2 : w' i = (Fin.snoc w u : Fin (m + 1) → Q) (Fin.last m) := by
          rw [← h3 (Fin.last m)]; exact congrArg w' (Fin.ext (by simp; omega))
        rw [e2, Fin.snoc_last, hu1]

theorem exists_linearIndependent_subfamily_span_eq {T : ℕ} (g : Fin T → Q) : ∃ (R : ℕ) (a : Fin R → Fin T), LinearIndependent F (g ∘ a) ∧
    Submodule.span F (Set.range (g ∘ a)) = Submodule.span F (Set.range g) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F g
  have : Finite κ := Finite.of_injective a ha
  let e := Finite.equivFin κ
  refine ⟨Nat.card κ, a ∘ e.symm, hli.comp _ e.symm.injective, ?_⟩
  show Submodule.span F (Set.range ((g ∘ a) ∘ e.symm)) = _
  rw [e.symm.surjective.range_comp, hsp]

theorem exists_isOrthonormalOver_extend_in_span (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    {T N : ℕ} (g : Fin T → Q) (v : Fin N → Q) (hvON : IsOrthonormalOver F v)
    (hvV : ∀ b, v b ∈ Submodule.span F (Set.range g)) :
    ∃ (R : ℕ) (hNR : N ≤ R) (a : Fin R → Fin T) (w : Fin R → Q) (A' : Fin R → Fin R → F),
      IsOrthonormalOver F w ∧ (∀ b, w b = ∑ l, (A' b l : Q) * g (a l)) ∧ ∀ b : Fin N, w (Fin.castLE hNR b) = v b := by
  obtain ⟨R, a, hli, hsp⟩ := exists_linearIndependent_subfamily_span_eq F g
  have : FiniteDimensional F (Submodule.span F (Set.range g)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range g)
  have hR : Module.finrank F (Submodule.span F (Set.range g)) = R := by
    rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hNR : N ≤ R := by
    have hle : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range g) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hvV)
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalOver F hvON), Fintype.card_fin, hR] at h1
    exact h1
  obtain ⟨w, hw, hwV, hwv, -⟩ := exists_isOrthonormalOver_extend_finrank F hF hv _ R hR (R - N) N v (by omega) hvON hvV
  have hco : ∀ b, ∃ c : Fin R → F, ∑ l, c l • (g ∘ a) l = w b := by
    intro b
    have h1 := hwV b
    rw [← hsp] at h1
    exact (Submodule.mem_span_range_iff_exists_fun F).mp h1
  choose A' hA' using hco
  refine ⟨R, hNR, a, w, A', hw, fun b => ?_, fun b => hwv b⟩
  rw [← hA' b]; exact Finset.sum_congr rfl fun l _ => smul_eq_coe_mul F _ _

theorem exists_isOrthonormalOver_norm_one_basis_span (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    {T : ℕ} (g : Fin T → Q) :
    ∃ (R : ℕ) (w : Fin R → Q) (A : Fin R → Fin T → F) (B : Fin T → Fin R → F),
      IsOrthonormalOver F w ∧ (∀ b, ‖w b‖ = 1) ∧ (∀ b, w b = ∑ l, (A b l : Q) * g l) ∧
      ∀ l, g l = ∑ b, (B l b : Q) * w b := by
  have : FiniteDimensional F (Submodule.span F (Set.range g)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range g)
  obtain ⟨w, hw, hwV, -, hn⟩ := exists_isOrthonormalOver_extend_finrank F hF hv (Submodule.span F (Set.range g)) _ rfl
    (Module.finrank F (Submodule.span F (Set.range g))) 0 (fun i : Fin 0 => i.elim0) (by omega)
    (fun _ _ a => a.elim0) (fun i => i.elim0)
  have hsp : Submodule.span F (Set.range w) = Submodule.span F (Set.range g) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hwV))
      (by rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalOver F hw), Fintype.card_fin])
  choose A hA using fun b => (Submodule.mem_span_range_iff_exists_fun F).mp (hwV b)
  have hg : ∀ l, g l ∈ Submodule.span F (Set.range w) := fun l => by
    rw [hsp]; exact Submodule.subset_span ⟨l, rfl⟩
  choose B hB using fun l => (Submodule.mem_span_range_iff_exists_fun F).mp (hg l)
  refine ⟨_, w, A, B, hw, fun b => hn b (Nat.zero_le _), fun b => ?_, fun l => ?_⟩
  · rw [← hA b]; exact Finset.sum_congr rfl fun l _ => smul_eq_coe_mul F _ _
  · rw [← hB l]; exact Finset.sum_congr rfl fun b _ => smul_eq_coe_mul F _ _

end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies

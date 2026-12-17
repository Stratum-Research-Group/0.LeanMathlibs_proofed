import Desingularization.SemistableReduction.LevelSubgroups.ContinuousExtensionFromDenseSubring
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupActions
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (D : DeckGroupAction U)

noncomputable def radius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  unfold radius
  have : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

lemma radius_lt_one (n : ℕ) : radius n < 1 := by
  unfold radius
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma radius_mono {n m : ℕ} (h : n ≤ m) : radius n ≤ radius m := by
  unfold radius
  have : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  linarith

lemma norm_sub_le_of_displacement_le {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : D.d δ ≤ ρ) (i : Fin j)
    (y : U.AA) (hy : (y : P) = U.u i) : ‖(δ y : P) - y‖ ≤ ρ :=
  (D.d_eq δ hδ ρ hρ).1 hd i y hy

def closeSubgroup (n : ℕ) : Subgroup (U.AA ≃+* U.AA) where
  carrier := {δ | δ ∈ D.Γ ∧ D.d δ ≤ radius n}
  mul_mem' := by
    rintro a b ⟨ha, had⟩ ⟨hb, hbd⟩
    refine ⟨D.Γ.mul_mem ha hb, (D.d_eq _ (D.Γ.mul_mem ha hb) _ (radius_nonneg n)).2 fun i y hy => ?_⟩
    show ‖((a (b y) : U.AA) : P) - y‖ ≤ _
    have e : ((a (b y) : U.AA) : P) - y = ((a (b y - y) : U.AA) : P) + (((a y : U.AA) : P) - y) := by
      rw [map_sub]; push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_sub_le_of_displacement_le D ha (radius_nonneg n) had i y hy))
    rw [D.iso a ha]; push_cast; exact norm_sub_le_of_displacement_le D hb (radius_nonneg n) hbd i y hy
  one_mem' := ⟨D.Γ.one_mem, (D.d_eq _ D.Γ.one_mem _ (radius_nonneg n)).2 fun i y hy => by
    show ‖(y : P) - y‖ ≤ _
    rw [sub_self, norm_zero]; exact radius_nonneg n⟩
  inv_mem' := by
    rintro a ⟨ha, had⟩
    refine ⟨D.Γ.inv_mem ha, (D.d_eq _ (D.Γ.inv_mem ha) _ (radius_nonneg n)).2 fun i y hy => ?_⟩
    have h1 := D.iso a ha (a⁻¹ y - y)
    have h2 : a (a⁻¹ y) = y := RingEquiv.apply_symm_apply a y
    rw [map_sub, h2] at h1
    push_cast at h1
    rw [← h1, norm_sub_rev]
    exact norm_sub_le_of_displacement_le D ha (radius_nonneg n) had i y hy

lemma conj_mem_closeSubgroup (n : ℕ) (γ : U.AA ≃+* U.AA) (hγ : γ ∈ D.Γ) (δ : U.AA ≃+* U.AA)
    (hδ : δ ∈ closeSubgroup D n) : γ * δ * γ⁻¹ ∈ closeSubgroup D n := by
  obtain ⟨hδΓ, hδd⟩ := hδ
  have hγi := D.Γ.inv_mem hγ
  refine ⟨D.Γ.mul_mem (D.Γ.mul_mem hγ hδΓ) hγi,
    (D.d_eq _ (D.Γ.mul_mem (D.Γ.mul_mem hγ hδΓ) hγi) _ (radius_nonneg n)).2 fun i y hy => ?_⟩
  set z := γ⁻¹ y with hz
  have hyK : (y : P) ∈ U.K' := hy ▸ (U.u i).2
  have hzK := (D.base _ hγi y hyK).1
  have hγz : γ z = y := RingEquiv.apply_symm_apply γ y
  show ‖((γ (δ z) : U.AA) : P) - y‖ ≤ _
  have e1 : ((γ (δ z) : U.AA) : P) - y = ((γ (δ z - z) : U.AA) : P) := by
    rw [map_sub, hγz]; push_cast; ring
  rw [e1, D.iso γ hγ]
  have e2 : ((δ z - z : U.AA) : P) = (((δ y : U.AA) : P) - y) + (((δ (z - y) : U.AA) : P) - ((z - y : U.AA) : P)) := by
    rw [map_sub]; push_cast; ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_sub_le_of_displacement_le D hδΓ (radius_nonneg n) hδd i y hy) ?_)
  have hwK : ((z - y : U.AA) : P) ∈ U.K' := by push_cast; exact U.K'.sub_mem hzK hyK
  refine (D.base δ hδΓ _ hwK).2.trans ?_
  have hw : ‖((z - y : U.AA) : P)‖ ≤ 1 := by
    push_cast
    refine (D.base _ hγi y hyK).2.trans ?_
    have h1 := (D.d_lt _ hγi)
    have h2 : ‖(y : P)‖ ≤ 1 := by rw [hy]; exact norm_baseCoords_le_one U i
    nlinarith [norm_nonneg (y : P)]
  have h0 := (D.d_lt δ hδΓ).1
  nlinarith

lemma closeSubgroup_finite (n : ℕ) : ((closeSubgroup D n : Subgroup (U.AA ≃+* U.AA)) : Set (U.AA ≃+* U.AA)).Finite :=
  D.fin (radius n) (radius_lt_one n)

lemma closeSubgroup_monotone : Monotone (closeSubgroup D) := fun _ _ h _ hδ => ⟨hδ.1, hδ.2.trans (radius_mono h)⟩

lemma closeSubgroup_le_group (n : ℕ) : closeSubgroup D n ≤ D.Γ := fun _ hδ => hδ.1

lemma exists_mem_closeSubgroup (δ : U.AA ≃+* U.AA) (hδ : δ ∈ D.Γ) : ∃ n, δ ∈ closeSubgroup D n := by
  have h := D.d_lt δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h.2)
  refine ⟨n, hδ, ?_⟩
  unfold radius
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma movesByAtMost_displacement_of_mem {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : MovesByAtMost U (D.d δ) δ :=
  ⟨(D.d_lt δ hδ).1, (D.d_lt δ hδ).2, D.iso δ hδ, D.base δ hδ⟩

lemma movesByAtMost_displacement_inv_symm {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : MovesByAtMost U (D.d δ⁻¹) δ.symm :=
  movesByAtMost_displacement_of_mem D (D.Γ.inv_mem hδ)

theorem exists_continuous_extension_of_mem_group {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : ∃ Δ : U.OO ≃+* U.OO, U.IsContractingExtension δ Δ ∧
    (∀ f : U.O, Δ (U.jO f) = U.jO (seriesRingHom (movesByAtMost_displacement_of_mem D hδ) f)) ∧ Continuous Δ :=
  exists_continuous_extension_of_movesByAtMost (movesByAtMost_displacement_of_mem D hδ) (movesByAtMost_displacement_inv_symm D hδ) (movesByAtMost_displacement_of_mem D hδ)

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup

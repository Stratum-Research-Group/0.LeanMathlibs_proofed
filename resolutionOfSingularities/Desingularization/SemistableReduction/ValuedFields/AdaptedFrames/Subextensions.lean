import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UniformExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckAction
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (D : DeckAction U)

noncomputable def representation (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma rho_nonneg (n : ℕ) : 0 ≤ representation n := by
  unfold representation
  have : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

lemma rho_lt_one (n : ℕ) : representation n < 1 := by
  unfold representation
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma rho_monotone {n m : ℕ} (h : n ≤ m) : representation n ≤ representation m := by
  unfold representation
  have : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  linarith

lemma le_of_degree {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : D.d δ ≤ ρ) (i : Fin j)
    (y : U.AA) (hy : (y : P) = U.u i) : ‖(δ y : P) - y‖ ≤ ρ :=
  (D.d_eq δ hδ ρ hρ).1 hd i y hy

def intermediateField (n : ℕ) : Subgroup (U.AA ≃+* U.AA) where
  carrier := {δ | δ ∈ D.Γ ∧ D.d δ ≤ representation n}
  mul_mem' := by
    rintro a b ⟨ha, had⟩ ⟨hb, hbd⟩
    refine ⟨D.Γ.mul_mem ha hb, (D.d_eq _ (D.Γ.mul_mem ha hb) _ (rho_nonneg n)).2 fun i y hy => ?_⟩
    show ‖((a (b y) : U.AA) : P) - y‖ ≤ _
    have e : ((a (b y) : U.AA) : P) - y = ((a (b y - y) : U.AA) : P) + (((a y : U.AA) : P) - y) := by
      rw [map_sub]; push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (le_of_degree D ha (rho_nonneg n) had i y hy))
    rw [D.iso a ha]; push_cast; exact le_of_degree D hb (rho_nonneg n) hbd i y hy
  one_mem' := ⟨D.Γ.one_mem, (D.d_eq _ D.Γ.one_mem _ (rho_nonneg n)).2 fun i y hy => by
    show ‖(y : P) - y‖ ≤ _
    rw [sub_self, norm_zero]; exact rho_nonneg n⟩
  inv_mem' := by
    rintro a ⟨ha, had⟩
    refine ⟨D.Γ.inv_mem ha, (D.d_eq _ (D.Γ.inv_mem ha) _ (rho_nonneg n)).2 fun i y hy => ?_⟩
    have h1 := D.iso a ha (a⁻¹ y - y)
    have h2 : a (a⁻¹ y) = y := RingEquiv.apply_symm_apply a y
    rw [map_sub, h2] at h1
    push_cast at h1
    rw [← h1, norm_sub_rev]
    exact le_of_degree D ha (rho_nonneg n) had i y hy

lemma subextension_normal (n : ℕ) (γ : U.AA ≃+* U.AA) (hγ : γ ∈ D.Γ) (δ : U.AA ≃+* U.AA)
    (hδ : δ ∈ intermediateField D n) : γ * δ * γ⁻¹ ∈ intermediateField D n := by
  obtain ⟨hδΓ, hδd⟩ := hδ
  have hγi := D.Γ.inv_mem hγ
  refine ⟨D.Γ.mul_mem (D.Γ.mul_mem hγ hδΓ) hγi,
    (D.d_eq _ (D.Γ.mul_mem (D.Γ.mul_mem hγ hδΓ) hγi) _ (rho_nonneg n)).2 fun i y hy => ?_⟩
  set z := γ⁻¹ y with hz
  have hyK : (y : P) ∈ U.K' := hy ▸ (U.u i).2
  have hzK := (D.base _ hγi y hyK).1
  have hγz : γ z = y := RingEquiv.apply_symm_apply γ y
  show ‖((γ (δ z) : U.AA) : P) - y‖ ≤ _
  have e1 : ((γ (δ z) : U.AA) : P) - y = ((γ (δ z - z) : U.AA) : P) := by
    rw [map_sub, hγz]; push_cast; ring
  rw [e1, D.iso γ hγ]
  have e2 : ((δ z - z : U.AA) : P) =
      (((δ y : U.AA) : P) - y) + (((δ (z - y) : U.AA) : P) - ((z - y : U.AA) : P)) := by
    rw [map_sub]; push_cast; ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (le_of_degree D hδΓ (rho_nonneg n) hδd i y hy) ?_)
  have hwK : ((z - y : U.AA) : P) ∈ U.K' := by push_cast; exact U.K'.sub_mem hzK hyK
  refine (D.base δ hδΓ _ hwK).2.trans ?_
  have hw : ‖((z - y : U.AA) : P)‖ ≤ 1 := by
    push_cast
    refine (D.base _ hγi y hyK).2.trans ?_
    have h1 := (D.d_lt _ hγi)
    have h2 : ‖(y : P)‖ ≤ 1 := by rw [hy]; exact norm_unit_le U i
    nlinarith [norm_nonneg (y : P)]
  have h0 := (D.d_lt δ hδΓ).1
  nlinarith

lemma subextension_finite (n : ℕ) : ((intermediateField D n : Subgroup (U.AA ≃+* U.AA)) : Set (U.AA ≃+* U.AA)).Finite :=
  D.fin (representation n) (rho_lt_one n)

lemma subextension_mono : Monotone (intermediateField D) := fun _ _ h _ hδ => ⟨hδ.1, hδ.2.trans (rho_monotone h)⟩

lemma subextension_le (n : ℕ) : intermediateField D n ≤ D.Γ := fun _ hδ => hδ.1

lemma subextension_cover (δ : U.AA ≃+* U.AA) (hδ : δ ∈ D.Γ) : ∃ n, δ ∈ intermediateField D n := by
  have h := D.d_lt δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h.2)
  refine ⟨n, hδ, ?_⟩
  unfold representation
  have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma mvPolynomialOf {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : NormalizationDatum U (D.d δ) δ :=
  ⟨(D.d_lt δ hδ).1, (D.d_lt δ hδ).2, D.iso δ hδ, D.base δ hδ⟩

lemma mvPolynomialOf_symm {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : NormalizationDatum U (D.d δ⁻¹) δ.symm :=
  mvPolynomialOf D (D.Γ.inv_mem hδ)

theorem ext_of_mem {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) : ∃ Δ : U.OO ≃+* U.OO, U.IsExtension δ Δ ∧
    (∀ f : U.O, Δ (U.jO f) = U.jO (normMap (mvPolynomialOf D hδ) f)) ∧ Continuous Δ :=
  isExtension_of (mvPolynomialOf D hδ) (mvPolynomialOf_symm D hδ) (mvPolynomialOf D hδ)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization

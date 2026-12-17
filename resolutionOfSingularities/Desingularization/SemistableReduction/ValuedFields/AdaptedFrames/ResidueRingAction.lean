import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueRingOfStalk
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def algebraEquiv (δ : U.AA ≃+* U.AA) : Prop := ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖

def seriesAction (δ : U.AA ≃+* U.AA) (hδ : algebraEquiv U δ) : residueSeriesRing U →+* residueSeriesRing U where
  toFun y := ⟨δ ⟨y, y.2.1⟩, (δ _).2, by rw [hδ]; exact y.2.2⟩
  map_one' := Subtype.ext (by
    change ((δ 1 : U.AA) : P) = 1
    rw [map_one]; rfl)
  map_mul' a b := Subtype.ext (by
    change ((δ (⟨a, a.2.1⟩ * ⟨b, b.2.1⟩) : U.AA) : P) = _
    rw [map_mul]; rfl)
  map_zero' := Subtype.ext (by
    change ((δ 0 : U.AA) : P) = 0
    rw [map_zero]; rfl)
  map_add' a b := Subtype.ext (by
    change ((δ (⟨a, a.2.1⟩ + ⟨b, b.2.1⟩) : U.AA) : P) = _
    rw [map_add]; rfl)

lemma coe_subringAction (δ : U.AA ≃+* U.AA) (hδ : algebraEquiv U δ) (y : residueSeriesRing U) :
    ((seriesAction U δ hδ y : residueSeriesRing U) : P) = ((δ ⟨y, y.2.1⟩ : U.AA) : P) := rfl

def residueRingAction (δ : U.AA ≃+* U.AA) (hδ : algebraEquiv U δ) : residueRing U →+* residueRing U :=
  Ideal.Quotient.lift _ ((reduction U).comp (seriesAction U δ hδ)) (by
    intro y hy
    rw [RingHom.comp_apply, residue_eq_zero_iff, coe_subringAction, hδ]
    exact hy)

lemma action_residue (δ : U.AA ≃+* U.AA) (hδ : algebraEquiv U δ) (y : residueSeriesRing U) :
    residueRingAction U δ hδ (reduction U y) = reduction U (seriesAction U δ hδ y) := rfl

lemma algEquiv_one : algebraEquiv U 1 := fun _ => rfl

lemma action_one (r : residueRing U) : residueRingAction U 1 (algEquiv_one U) r = r := by
  obtain ⟨y, rfl⟩ := residue_surjective U r
  rfl

lemma action_mul {δ ε : U.AA ≃+* U.AA} (hδ : algebraEquiv U δ) (hε : algebraEquiv U ε) (hδε : algebraEquiv U (δ * ε)) (r : residueRing U) :
    residueRingAction U (δ * ε) hδε r = residueRingAction U δ hδ (residueRingAction U ε hε r) := by
  obtain ⟨y, rfl⟩ := residue_surjective U r
  rfl

def mulAction (H : Subgroup (U.AA ≃+* U.AA)) (hH : ∀ δ ∈ H, algebraEquiv U δ) : MulSemiringAction H (residueRing U) where
  smul δ r := residueRingAction U δ (hH δ δ.2) r
  one_smul r := action_one U r
  mul_smul δ ε r := action_mul U (hH δ δ.2) (hH ε ε.2) _ r
  smul_zero δ := map_zero _
  smul_add δ := map_add _
  smul_one δ := map_one _
  smul_mul δ := map_mul _

lemma mulAction_smul (H : Subgroup (U.AA ≃+* U.AA)) (hH : ∀ δ ∈ H, algebraEquiv U δ) (δ : H) (r : residueRing U) :
    (mulAction U H hH).smul δ r = residueRingAction U δ (hH δ δ.2) r := rfl

def supNormBound (δ : U.AA ≃+* U.AA) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖

lemma action_algebraMap {δ : U.AA ≃+* U.AA} (hδ : algebraEquiv U δ) (hm : supNormBound U δ) (r : residue U.K') :
    residueRingAction U δ hδ (residueFieldInclusion U r) = residueFieldInclusion U r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  rw [residue_algebraMap, action_residue, residue_eq_iff]
  obtain ⟨c, hc, hcm⟩ := hm
  have h := (hcm ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2⟩ (a : U.K').2).2
  rw [coe_subringAction]
  refine lt_of_le_of_lt h ?_
  have ha : ‖((a : U.K') : P)‖ ≤ 1 := mem_representatives.1 a.2
  by_cases hc0 : c ≤ 0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc0 (norm_nonneg _)) one_pos
  · push Not at hc0
    calc c * ‖((a : U.K') : P)‖ ≤ c * 1 := mul_le_mul_of_nonneg_left ha hc0.le
      _ < 1 := by rw [mul_one]; exact hc

lemma perfectField_pow (x : P) (hx : x ∈ U.P₀) : ∀ n : ℕ, ∃ y ∈ U.P₀, y ^ p ^ n = x := by
  intro n
  induction n with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    obtain ⟨z, hz, hzy⟩ := U.scal.1 y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul, hzy, hyx]⟩

lemma fixes_basePoint {δ : U.AA ≃+* U.AA} (hm : supNormBound U δ) (x : P) (hx : x ∈ U.P₀) :
    ((δ ⟨x, U.aff.2.2.1 (U.le₁ hx)⟩ : U.AA) : P) = x := by
  obtain ⟨c, hc, hcm⟩ := hm
  have hb : ∀ n : ℕ, ‖((δ ⟨x, U.aff.2.2.1 (U.le₁ hx)⟩ : U.AA) : P) - x‖ ≤ max c 0 ^ n * ‖x‖ := by
    intro n
    obtain ⟨y, hy, hyx⟩ := perfectField_pow U x hx n
    have hyA : y ∈ U.AA := U.aff.2.2.1 (U.le₁ hy)
    have e1 : (⟨x, U.aff.2.2.1 (U.le₁ hx)⟩ : U.AA) = (⟨y, hyA⟩ : U.AA) ^ p ^ n := Subtype.ext (by
      rw [SubmonoidClass.coe_pow]; exact hyx.symm)
    rw [e1, map_pow, SubmonoidClass.coe_pow, ← hyx, ← sub_pow_char_pow, norm_pow, norm_pow]
    have h1 := (hcm ⟨y, hyA⟩ (U.le₁ hy)).2
    have h2 : ‖((δ ⟨y, hyA⟩ : U.AA) : P) - y‖ ≤ max c 0 * ‖y‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc ‖((δ ⟨y, hyA⟩ : U.AA) : P) - y‖ ^ p ^ n ≤ (max c 0 * ‖y‖) ^ p ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) h2 _
      _ = max c 0 ^ p ^ n * ‖y‖ ^ p ^ n := mul_pow _ _ _
      _ ≤ max c 0 ^ n * ‖y‖ ^ p ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_of_le_one (le_max_right _ _) (max_le hc.le zero_le_one)
            (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have ht : Filter.Tendsto (fun n : ℕ => max c 0 ^ n * ‖x‖) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right c 0) (max_lt hc one_pos)
    simpa using this.mul_const ‖x‖
  have h0 := ge_of_tendsto' ht hb
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end

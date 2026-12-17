import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerSubstitutionDecomposition
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma subst_algebraMap {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (c : P) :
    subst w (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c := by
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero hw0)]; exact AlgHom.commutes _ c

lemma isTowerFieldMap_apply_psi_algebraMap {w : Fin j → G.O} (hw0 : ∀ m, constantCoeff (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) {σ : G.E →+* G.E}
    (hσ : IsTowerFieldMap G w σ) (c : P) : σ (G.ψ (algebraMap P G.O c)) = G.ψ (algebraMap P G.O c) :=
  hσ.2.1 _ _ (by rw [Subalgebra.coe_algebraMap]; exact (subst_algebraMap hw0 c).symm)

lemma isClosed_range_of_isIsometric (σ : G.E →+* G.E) (h : IsIsometric σ) : IsClosed (Set.range σ) :=
  (AddMonoidHomClass.isometry_of_norm σ h).isClosedEmbedding.isClosed_range

theorem isClosed_iInf_fieldRange_and_invariants (hFE : FiberThroughOriginOverExtensions k p) {β : Fin j → G.O} (sq : ℕ → TowerSubstDecomposition k p G β)
    (hw0 : ∀ n m, constantCoeff ((sq n).w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) (σ : ℕ → G.E →+* G.E)
    (hσ : ∀ n, IsTowerFieldMap G (sq n).w (σ n))
    (hd : ∀ d : ℝ, d < 1 → ∃ n, ∀ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => ((sq n).b m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), a ≠ 0 → d < ‖a‖) :
    IsClosed ((⨅ n, (σ n).fieldRange : Subfield G.E) : Set G.E) ∧
    (∀ c : P, G.ψ (algebraMap P G.O c) ∈ (⨅ n, (σ n).fieldRange)) ∧
    (∀ m, G.ψ (β m) ∈ (⨅ n, (σ n).fieldRange)) ∧
    (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
      d < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂ → ∀ a ∈ (⨅ n, (σ n).fieldRange), T₁ a = T₂ a) := by
  refine ⟨?_, fun c => Subfield.mem_iInf.2 fun n => ⟨_, isTowerFieldMap_apply_psi_algebraMap G (hw0 n) (hσ n) c⟩,
    fun m => Subfield.mem_iInf.2 fun n => ⟨_, (hσ n).2.1 _ _ ((sq n).eq m)⟩, ?_⟩
  · rw [Subfield.coe_iInf]
    exact isClosed_iInter fun n => by
      rw [RingHom.coe_fieldRange]; exact isClosed_range_of_isIsometric G _ (hσ n).1
  · intro H _ _ _ T₁ T₂ d hd1 hP a ha
    obtain ⟨n, hn⟩ := hd d hd1
    have heq : T₁.comp (σ n) = T₂.comp (σ n) := by
      by_contra hne
      have hP' : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G (sq n).b d (T₁.comp (σ n)) (T₂.comp (σ n)) := by
        refine ⟨⟨fun x => ?_, fun c => ?_, fun m => ?_⟩, fun x => ?_⟩
        · simp only [RingHom.comp_apply]
          exact ⟨((hP.1.1 _).1).trans ((hσ n).1 x), ((hP.1.1 _).2).trans ((hσ n).1 x)⟩
        · simp only [RingHom.comp_apply, isTowerFieldMap_apply_psi_algebraMap G (hw0 n) (hσ n) c]; exact hP.1.2.1 c
        · simp only [RingHom.comp_apply, (hσ n).2.1 _ _ ((sq n).eq m)]; exact hP.1.2.2 m
        · simp only [RingHom.comp_apply]; rw [← (hσ n).1 x]; exact hP.2 _
      obtain ⟨a', ha', hane, hale⟩ :=
        (hFE j P G (sq n).b (sq n).hpd).2.2.1 H _ _ d hd1 hP' hne
      linarith [hn a' ha' hane]
    obtain ⟨y, rfl⟩ := (Subfield.mem_iInf.1 ha) n
    exact RingHom.congr_fun heq y

end

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma constantCoeff_taylor_sub_C (x : G.E) : constantCoeff (G.taylor x - C x) = 0 := by
  rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma isInt_taylor_sub_C (x : G.E) (hx : ‖x‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (G.taylor x - C x) := fun I => by
  classical
  rw [map_sub, coeff_C]
  split_ifs with h
  · subst h; rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (G.norm_coeff_taylor_le x I).trans hx

lemma jacobianAtOrigin_taylor_sub_C (x : Fin j → G.E) :
    jacobianAtOrigin (fun a => G.taylor (x a) - C (x a)) = jacobianAtOrigin (fun a => G.taylor (x a)) := by
  unfold jacobianAtOrigin
  congr 1
  ext a b
  simp only [Matrix.of_apply, map_sub, coeff_single_one_C, sub_zero]

lemma norm_psi_le_one_of_isInt (f : G.O) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma subst_injective_of_jacobianAtOrigin_ne_zero (hN : IntegralInverseFunction.{u}) (V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)
    (hV : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (V a) ∧ constantCoeff (V a) = 0) (hl : jacobianAtOrigin V ≠ 0) {t t' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E}
    (h : subst V t = subst V t') : t = t' := by
  obtain ⟨⟨sV, hsV, -⟩, -⟩ := hN j G.E V hV hl
  have key : ∀ t, subst sV (subst V t) = t := fun t => by
    rw [subst_subst (fun a => (hV a).2) (fun a => (hsV a).1),
      show (fun a => subst sV (V a)) = fun a => X a from funext fun a => (hsV a).2.1, subst_X]
  rw [← key t, h, key]

lemma taylor_eq_subst_map_subst_of_isTowerFieldMap {w : Fin j → G.O} {σ : G.E →+* G.E} (hσ : IsTowerFieldMap G w σ) (U : Fin j → G.O)
    (s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (hsc : ∀ a, constantCoeff (s a) = 0)
    (hsF : ∀ a, subst (fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c))) (s a) = X a)
    (bb bt : G.O) (hb : σ (G.ψ bb) = G.ψ bt) :
    G.taylor (G.ψ bt) = subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a))))
      (map σ (subst s (G.taylor (G.ψ bb)))) := by
  set e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun a => G.taylor (G.ψ (w a)) - C (G.ψ (w a)) with he
  have he0 : ∀ a, constantCoeff (e a) = 0 := fun a => constantCoeff_taylor_sub_C G _
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c)) with hF
  have hF0 : ∀ c, constantCoeff (F c) = 0 := fun c => constantCoeff_taylor_sub_C G _
  have hmF0 : ∀ c, constantCoeff (map σ (F c)) = 0 := fun c => by
    rw [constantCoeff_map, hF0, map_zero]
  have hV : (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) = fun a => subst e (map σ (F a)) := by
    funext a
    rw [hσ.2.2, hF, map_sub, map_C, subst_sub (hasSubst_of_constantCoeff_eq_zero he0), subst_C]
  rw [← hb, hσ.2.2, hV, ← subst_subst hmF0 he0]
  congr 1
  rw [← map_subst (hasSubst_of_constantCoeff_eq_zero hF0), subst_subst hsc hF0, show (fun a => subst F (s a)) = fun a => X a from
    funext hsF, subst_X]

lemma norm_mul_pow_le_self_of_le {γ l : ℝ} (hγ0 : 0 < γ) (hγl : γ ≤ l) {x : G.E} {d : ℕ} (hd : d ≠ 0)
    (h : ‖x‖ * l ^ (2 * d) ≤ l) : ‖x‖ * γ ^ (2 * d) ≤ γ := by
  have hl0 : 0 < l := hγ0.trans_le hγl
  have hq0 : 0 ≤ γ / l := (div_pos hγ0 hl0).le
  have hq1 : γ / l ≤ 1 := (div_le_one hl0).2 hγl
  have e1 : γ ^ (2 * d) = l ^ (2 * d) * (γ / l) ^ (2 * d) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hl0 _).ne']
  have e2 : (γ / l) ^ (2 * d) ≤ γ / l := pow_le_of_le_one hq0 hq1 (by omega)
  calc ‖x‖ * γ ^ (2 * d) = (‖x‖ * l ^ (2 * d)) * (γ / l) ^ (2 * d) := by rw [e1]; ring
    _ ≤ l * (γ / l) := mul_le_mul h e2 (pow_nonneg hq0 _) hl0.le
    _ = γ := by field_simp

end

end Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

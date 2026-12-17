import Desingularization.SemistableReduction.TaylorPolydiscs.TowerFieldMapTaylor
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

theorem nonempty_towerLevel (hN : IntegralInverseFunction.{u}) (β : Fin j → G.O) (Kh : Subfield G.E) (γ : ℝ) (hγ0 : 0 < γ)
    (r : ℕ) (w : Fin j → G.O) (htow : IsArtinSchreierTower p r fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (σ : G.E →+* G.E) (hsig : IsTowerFieldMap G w σ) (hdeg : Module.finrank σ.fieldRange G.E = p ^ r)
    (htowT : IsArtinSchreierTower p r fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) (hKh : Kh ≤ σ.fieldRange)
    (U : Fin j → G.O) (hUint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hUmem : ∀ m, σ (G.ψ (U m)) ∈ Kh)
    (hbig : γ ≤ ‖jacobianAtOrigin fun m => G.taylor (G.ψ (U m))‖)
    (bb : Fin j → G.O) (hbb : ∀ m, σ (G.ψ (bb m)) = G.ψ (β m))
    (hmem : ∀ tn : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E, (∀ m, G.taylor (G.ψ (β m)) =
      subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a)))) (tn m)) → ∀ m I, coeff I (tn m) ∈ Kh) :
    Nonempty (TowerLevel p G β Kh γ) := by
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun c => G.taylor (G.ψ (U c)) - C (G.ψ (U c)) with hF
  have hFint : ∀ c, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F c) ∧ constantCoeff (F c) = 0 := fun c =>
    ⟨isInt_taylor_sub_C G _ (norm_psi_le_one_of_isInt G _ (hUint c)), constantCoeff_taylor_sub_C G _⟩
  have hlF : jacobianAtOrigin F = jacobianAtOrigin fun m => G.taylor (G.ψ (U m)) := jacobianAtOrigin_taylor_sub_C G _
  have hbig' : γ ≤ ‖jacobianAtOrigin F‖ := by rw [hlF]; exact hbig
  have hl0 : jacobianAtOrigin F ≠ 0 := by
    intro h
    rw [h, norm_zero] at hbig'
    linarith
  obtain ⟨⟨s, hs, hsb⟩, -⟩ := hN j G.E F hFint hl0
  have htn : ∀ m, G.taylor (G.ψ (β m)) = subst (fun a => G.taylor (σ (G.ψ (U a))) - C (σ (G.ψ (U a))))
      (map σ (subst s (G.taylor (G.ψ (bb m))))) := fun m =>
    taylor_eq_subst_map_subst_of_isTowerFieldMap G hsig U s (fun a => (hs a).1) (fun a => (hs a).2.2) (bb m) (β m) (hbb m)
  have hsle : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ := by
    intro m I
    by_cases hI : I.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff I).1 hI, coeff_zero_eq_constantCoeff_apply, (hs m).1, norm_zero,
        zero_mul]
      exact hγ0.le
    · exact norm_mul_pow_le_self_of_le G hγ0 hbig' hI (hsb m I)
  let L : TowerLevel p G β Kh γ :=
    { r := r
      w := w
      tower := htow
      σ := σ
      sig := hsig
      deg := hdeg
      towT := htowT
      Kh_le := hKh
      U := U
      U_int := hUint
      U_mem := hUmem
      big := hbig
      tn := fun m => map σ (subst s (G.taylor (G.ψ (bb m))))
      tn_mem := hmem _ htn
      tn_eq := htn
      s := s
      s_inv := hs
      s_le := hsle }
  exact ⟨L⟩

end

end Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

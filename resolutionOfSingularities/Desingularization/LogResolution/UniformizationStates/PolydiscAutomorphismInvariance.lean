import Desingularization.LogResolution.UniformizationStates.FiberThroughOrigin
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] [PerfectRing P p] [CompleteSpace P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}

theorem exists_isPolydiscAutomorphism_comp_eq_self [CharP k p] (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p)
    (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hFE : Desingularization.LogResolution.FiberSystems.FibersUnderBaseChange k p)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ∀ b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), b ≠ 0 → ρ ≤ ‖b‖)
    {c : Fin j → P} (hc : c ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hcρ : ‖c‖ ≤ ρ) :
    ∃ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = β m) ∧ ∀ m, constantCoeff (D m) = c m := by
  have hP := hH.big
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β m).2
  have hJ := hH.jc
  obtain ⟨Q, iN, iU, iA, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : IsAlgClosed Q := hQ.ac
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  set i : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hidef
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    show ‖ξ (G.ψ (algebraMap P G.O x))‖ = ‖x‖
    rw [hξ, G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hβQdef
  set TB : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map ξ (G.taylor (G.ψ (β m))) with hTBdef
  have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
  have hTaylorBoundedCoeffs : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (TB m) := fun m => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_map G.norm_coeff_taylor_le hξ _
  have hg := hC.1
  have hτ := hC.2.1
  have hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (TB m) = map (g : Q →+* Q) (βQ m) := hC.2.2.1
  have hτ1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ
  have hτ00 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ 0 = 0 := by rw [evalAtTuple_zero]; funext m; exact hτ0 m
  set b : Fin j → Q := fun l => i (c l) with hbdef
  have hbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := fun m => by rw [hi]; exact hc.1 m
  have hbF : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ := ⟨hbD, fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_map i hi hc.1 (hβ m), hc.2 m, ← constantCoeff_map]⟩
  have hgbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (b l) := inOpenUnitPolydisc_apply g hg hbD
  set e : Fin j → Q := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ fun l => g (b l) with hedef
  have hconstTB : ∀ m, constantCoeff (TB m) = ξ (G.ψ (β m)) := fun m => by
    rw [hTBdef]; simp only; rw [constantCoeff_map, G.constantCoeff_taylor]
  have hgc : ∀ m, g (constantCoeff (βQ m)) = constantCoeff (TB m) := fun m => by
    have := evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβQ hTaylorBoundedCoeffs hconj (w := 0) (fun l => by simp) m
    rw [hτ00] at this
    simp only [Pi.zero_apply, map_zero] at this
    rw [show (fun _ : Fin j => (0 : Q)) = 0 from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero] at this
    exact this.symm
  have hfibe : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (TB m) = ξ (G.ψ (β m)) := fun m => by
    rw [hedef, evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβQ hTaylorBoundedCoeffs hconj hgbD m]
    simp only [RingEquiv.symm_apply_apply]
    rw [hbF.2 m, hgc, hconstTB]
  have he : ∀ m, ‖e m‖ ≤ ρ := fun m => by
    have h00 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → Q) := fun l => by simp
    have := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτ1 h00 hgbD hρ0.le (fun l => by
      simp only [Pi.zero_apply, sub_zero]
      rw [hg, hi]; exact (norm_le_pi_norm c l).trans hcρ) m
    rw [hτ00] at this
    simpa using this
  obtain ⟨c0, hc0⟩ := hP.onto ρ hρ0.le
  set π : G.E := G.ψ (algebraMap P G.O c0) with hπdef
  have hπ : ‖π‖ = ρ := by
    rw [hπdef, G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, hc0]
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_evalAtTuple hτ
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hFE1 := (hFE j P G β hH).1 Q i hi
  have hsep : ∀ e' : Fin j → Q, (∀ m, ‖e' m‖ ≤ ‖π‖) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e' (TB m) = ξ (G.ψ (β m))) → (∀ m, ‖e' m - e m‖ < ‖π‖) → e' = e := by
    intro e' he' hfib' hclose
    rw [hπ] at he' hclose
    have he'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e' := fun m => (he' m).trans_lt hρ1
    have hwD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e') := inOpenUnitPolydisc_evalAtTuple hτi1 he'D
    set z : Fin j → Q := fun l => g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e' l) with hz
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inOpenUnitPolydisc_symm_apply g hg hwD
    have hzF : z ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ := ⟨hzD, fun m => by
      apply g.injective
      rw [hgc, hconstTB, ← hfib' m, ← hr e' he'D, evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβQ hTaylorBoundedCoeffs hconj hwD m]⟩
    have hbe : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e = fun l => g (b l) := hl _ hgbD
    by_contra hne
    have hzb : z ≠ b := by
      intro h; apply hne
      rw [← hr e' he'D, ← hr e (inOpenUnitPolydisc_evalAtTuple hτ1 hgbD), hbe]
      congr 1; funext l
      have := congrFun h l
      simp only [hz] at this
      rw [← this, RingEquiv.apply_symm_apply]
    have h1 := le_norm_sub_of_mem_fiberThroughOrigin hH hρ hQ i hi hFE1 hzF hbF hzb
    have h2 : ‖e' - e‖ < ρ := (pi_norm_lt_iff hρ0).2 fun m => hclose m
    have h3 : ‖z - b‖ ≤ ‖e' - e‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      have := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτi1 (inOpenUnitPolydisc_evalAtTuple hτ1 hgbD) he'D (norm_nonneg (e' - e))
        (fun m => norm_le_pi_norm (e' - e) m) l
      rw [hbe] at this
      have e1 : z l - b l = g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e' l - g (b l)) := by
        show g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e' l) - b l = _
        rw [map_sub, RingEquiv.symm_apply_apply]
      rw [Pi.sub_apply, e1, PolydiscAutomorphisms.norm_symm_apply g hg]
      exact this
    linarith
  have hπ0 : 0 < ‖π‖ := by rw [hπ]; exact hρ0
  have hπ1 : ‖π‖ < 1 := by rw [hπ]; exact hρ1
  have he' : ∀ m, ‖e m‖ ≤ ‖π‖ := fun m => by rw [hπ]; exact he m
  obtain ⟨ε, hε1, hεc, hεdeck, hεdisp⟩ :=
    exists_comp_taylor_eq_self_of_isolated β hFB hFZ hTay hJ hξ hπ0 hπ1 he' hfibe hsep
  rw [hπ] at hεdisp
  obtain ⟨κ, hκ1, hκdeck, hκdisp, hκid⟩ :=
    exists_comp_eq_self_of_conjugate hQ g hg hτ hβQ hTaylorBoundedCoeffs hconj hε1 hεdeck hρ0.le hεdisp
  have hκc : ∀ m, constantCoeff (κ m) = i (c m) := by
    have hgκ := isIntegralConstantCoeffLtOne_map g hg hκ1
    have key : e = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (κ a)) 0) := by
      funext m
      have := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum 0) (hκid m)
      rw [evalTsum_comp hτ1 (fun l => by simp) (hε1.hasBoundedCoeffs m),
        evalTsum_comp hgκ (fun l => by simp) (hτ1.hasBoundedCoeffs m), hτ00, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero, hεc] at this
      exact this
    have h0 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (κ a)) 0 = fun l => g (constantCoeff (κ l)) := by
      rw [evalAtTuple_zero]; funext l; rw [constantCoeff_map]; rfl
    rw [h0, hedef] at key
    have hinj := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_sub_le_of_norm_evalAtTuple_sub_le hτ hgbD (inOpenUnitPolydisc_apply g hg (fun l => (hκ1 l).2)) le_rfl
      (fun m => by rw [← key, sub_self, norm_zero]) l
    intro m
    have := hinj m
    rw [norm_le_zero_iff, sub_eq_zero] at this
    exact g.injective this
  obtain ⟨D, hD1, hDmap, hDc, hDdeck⟩ :=
    exists_map_eq_of_comp_map_eq_self i hi hN hP.onto hβ hJ hc.1 hc.2 hκ1 hκc hκdeck
  have hDdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ := fun m =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0.le fun I => by
      have h1 : MvPowerSeries.map i (D m - X m) = κ m - X m := by rw [map_sub, hDmap, map_X]
      have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hκ1.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) I).trans (hκdisp m)
      rw [← h1, coeff_map, hi] at this
      exact this
  exact ⟨D, isPolydiscAutomorphism_of_supNorm_sub_X_le hD1 hρ1 hDdisp, hDdisp, hDdeck, hDc⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

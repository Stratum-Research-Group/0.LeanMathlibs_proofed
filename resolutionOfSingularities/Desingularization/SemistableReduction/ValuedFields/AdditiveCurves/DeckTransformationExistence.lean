import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UniformizerSeparability
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] [PerfectRing P p] [CompleteSpace P]
  {G : GlobalFrame p j P} {β : Fin j → G.O}

theorem exists_deckTransformation [CharP k p] (hH : PropertyDatum k p G β) (hFZ : FiniteZeros.{u}) (hFB : firstBreak.{u} p)
    (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p) (hN : Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonPolygon.{u}) (hFE : Desingularization.SemistableReduction.RegularModels.HullDynamics.fiberExtension k p)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ∀ b ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (β m : series j P)), b ≠ 0 → ρ ≤ ‖b‖)
    {c : Fin j → P} (hc : c ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) (hcρ : ‖c‖ ≤ ρ) :
    ∃ D : Fin j → series j P, IsAutomorphism D ∧ (∀ m, supNorm (D m - X m) ≤ ρ) ∧
      (∀ m, comparison D (β m : series j P) = β m) ∧ ∀ m, constantCoeff (D m) = c m := by
  have hP := hH.big
  have hβ : ∀ m, IsBounded (β m : series j P) := fun m => (G.O_eq _).1 (β m).2
  have hJ := hH.jc
  obtain ⟨Q, iN, iU, iA, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have : IsAlgClosed Q := hQ.ac
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  set i : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hidef
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    show ‖ξ (G.ψ (algebraMap P G.O x))‖ = ‖x‖
    rw [hξ, G.iso, Subalgebra.coe_algebraMap, algebraMap_powerSeries, supNorm_C]
  set βQ : Fin j → series j Q := fun m => map i (β m : series j P) with hβQdef
  set TB : Fin j → series j Q := fun m => map ξ (G.taylor (G.ψ (β m))) with hTBdef
  have hβQ : ∀ m, IsBounded (βQ m) := fun m => isBounded_map i hi (hβ m)
  have hTaylorBounded : ∀ m, IsBounded (TB m) := fun m => DerivationExpansions.isBounded_map G.taylor_le hξ _
  have hg := hC.1
  have hτ := hC.2.1
  have hconj : ∀ m, comparison τ (TB m) = map (g : Q →+* Q) (βQ m) := hC.2.2.1
  have hτ1 := unitIntegral_of_isAutomorphism hτ
  have hτ00 : eval τ 0 = 0 := by rw [eval_eq_zero_of]; funext m; exact hτ0 m
  set b : Fin j → Q := fun l => i (c l) with hbdef
  have hbD : IsInDomain b := fun m => by rw [hi]; exact hc.1 m
  have hbF : b ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber βQ := ⟨hbD, fun m => by
    rw [evalAt_map i hi hc.1 (hβ m), hc.2 m, ← constantCoeff_map]⟩
  have hgbD : IsInDomain fun l => g (b l) := g_mem_domain g hg hbD
  set e : Fin j → Q := eval τ fun l => g (b l) with hedef
  have hconstTB : ∀ m, constantCoeff (TB m) = ξ (G.ψ (β m)) := fun m => by
    rw [hTBdef]; simp only; rw [constantCoeff_map, G.taylor_coeff]
  have hgc : ∀ m, g (constantCoeff (βQ m)) = constantCoeff (TB m) := fun m => by
    have := conj_pow g hg hτ hβQ hTaylorBounded hconj (w := 0) (fun l => by simp) m
    rw [hτ00] at this
    simp only [Pi.zero_apply, map_zero] at this
    rw [show (fun _ : Fin j => (0 : Q)) = 0 from rfl, evalAt_zero, evalAt_zero] at this
    exact this.symm
  have hfibe : ∀ m, evalAt e (TB m) = ξ (G.ψ (β m)) := fun m => by
    rw [hedef, conj_pow g hg hτ hβQ hTaylorBounded hconj hgbD m]
    simp only [RingEquiv.symm_apply_apply]
    rw [hbF.2 m, hgc, hconstTB]
  have he : ∀ m, ‖e m‖ ≤ ρ := fun m => by
    have h00 : IsInDomain (0 : Fin j → Q) := fun l => by simp
    have := automorphism_norm_le hτ1 h00 hgbD hρ0.le (fun l => by
      simp only [Pi.zero_apply, sub_zero]
      rw [hg, hi]; exact (norm_le_pi_norm c l).trans hcρ) m
    rw [hτ00] at this
    simpa using this
  obtain ⟨c0, hc0⟩ := hP.onto ρ hρ0.le
  set π : G.E := G.ψ (algebraMap P G.O c0) with hπdef
  have hπ : ‖π‖ = ρ := by
    rw [hπdef, G.iso, Subalgebra.coe_algebraMap, algebraMap_powerSeries, supNorm_C, hc0]
  obtain ⟨τi, hτi, hl, hr⟩ := smul_inv_mem hτ
  have hτi1 := unitIntegral_of_isAutomorphism hτi
  have hFE1 := (hFE j P G β hH).1 Q i hi
  have hsep : ∀ e' : Fin j → Q, (∀ m, ‖e' m‖ ≤ ‖π‖) →
      (∀ m, evalAt e' (TB m) = ξ (G.ψ (β m))) → (∀ m, ‖e' m - e m‖ < ‖π‖) → e' = e := by
    intro e' he' hfib' hclose
    rw [hπ] at he' hclose
    have he'D : IsInDomain e' := fun m => (he' m).trans_lt hρ1
    have hwD : IsInDomain (eval τi e') := mem_of_eval hτi1 he'D
    set z : Fin j → Q := fun l => g.symm (eval τi e' l) with hz
    have hzD : IsInDomain z := mem_of_mem_generators g hg hwD
    have hzF : z ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber βQ := ⟨hzD, fun m => by
      apply g.injective
      rw [hgc, hconstTB, ← hfib' m, ← hr e' he'D, conj_pow g hg hτ hβQ hTaylorBounded hconj hwD m]⟩
    have hbe : eval τi e = fun l => g (b l) := hl _ hgbD
    by_contra hne
    have hzb : z ≠ b := by
      intro h; apply hne
      rw [← hr e' he'D, ← hr e (mem_of_eval hτ1 hgbD), hbe]
      congr 1; funext l
      have := congrFun h l
      simp only [hz] at this
      rw [← this, RingEquiv.apply_symm_apply]
    have h1 := separable_of_quotient hH hρ hQ i hi hFE1 hzF hbF hzb
    have h2 : ‖e' - e‖ < ρ := (pi_norm_lt_iff hρ0).2 fun m => hclose m
    have h3 : ‖z - b‖ ≤ ‖e' - e‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      have := automorphism_norm_le hτi1 (mem_of_eval hτ1 hgbD) he'D (norm_nonneg (e' - e))
        (fun m => norm_le_pi_norm (e' - e) m) l
      rw [hbe] at this
      have e1 : z l - b l = g.symm (eval τi e' l - g (b l)) := by
        show g.symm (eval τi e' l) - b l = _
        rw [map_sub, RingEquiv.symm_apply_apply]
      rw [Pi.sub_apply, e1, DeckTransformations.g_spec g hg]
      exact this
    linarith
  have hπ0 : 0 < ‖π‖ := by rw [hπ]; exact hρ0
  have hπ1 : ‖π‖ < 1 := by rw [hπ]; exact hρ1
  have he' : ∀ m, ‖e m‖ ≤ ‖π‖ := fun m => by rw [hπ]; exact he m
  obtain ⟨ε, hε1, hεc, hεdeck, hεdisp⟩ :=
    closure_eq_deckGroup β hFB hFZ hTay hJ hξ hπ0 hπ1 he' hfibe hsep
  rw [hπ] at hεdisp
  obtain ⟨κ, hκ1, hκdeck, hκdisp, hκid⟩ :=
    conj_mem hQ g hg hτ hβQ hTaylorBounded hconj hε1 hεdeck hρ0.le hεdisp
  have hκc : ∀ m, constantCoeff (κ m) = i (c m) := by
    have hgκ := integral_map g hg hκ1
    have key : e = eval τ (eval (fun a => map (g : Q →+* Q) (κ a)) 0) := by
      funext m
      have := congrArg (evalAt 0) (hκid m)
      rw [eval_comp_eval hτ1 (fun l => by simp) (hε1.isBounded m),
        eval_comp_eval hgκ (fun l => by simp) (hτ1.isBounded m), hτ00, evalAt_zero, hεc] at this
      exact this
    have h0 : eval (fun a => map (g : Q →+* Q) (κ a)) 0 = fun l => g (constantCoeff (κ l)) := by
      rw [eval_eq_zero_of]; funext l; rw [constantCoeff_map]; rfl
    rw [h0, hedef] at key
    have hinj := fun l => automorphism_norm_ge hτ hgbD (g_mem_domain g hg (fun l => (hκ1 l).2)) le_rfl
      (fun m => by rw [← key, sub_self, norm_zero]) l
    intro m
    have := hinj m
    rw [norm_le_zero_iff, sub_eq_zero] at this
    exact g.injective this
  obtain ⟨D, hD1, hDmap, hDc, hDdeck⟩ :=
    exists_descent i hi hN hP.onto hβ hJ hc.1 hc.2 hκ1 hκc hκdeck
  have hDdisp : ∀ m, supNorm (D m - X m) ≤ ρ := fun m =>
    supNorm_le hρ0.le fun I => by
      have h1 : MvPowerSeries.map i (D m - X m) = κ m - X m := by rw [map_sub, hDmap, map_X]
      have := (norm_coeff_le_supNorm (hasBoundedCoeffs_sub (hκ1.isBounded m) (hasBoundedCoeffs_X m)) I).trans (hκdisp m)
      rw [← h1, coeff_map, hi] at this
      exact this
  exact ⟨D, isAutomorphism_of_norm_sub_lt hD1 hρ1 hDdisp, hDdisp, hDdeck, hDc⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations

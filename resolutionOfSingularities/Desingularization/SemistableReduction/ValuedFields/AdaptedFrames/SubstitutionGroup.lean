import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VariableDependence
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {p n : ℕ}

lemma norm_of_mem_group {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (z : P) : ‖g z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
  · have h := hg z hz
    have e : g z = z + (g z - z) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

noncomputable def mapAlgHom (g : P ≃ₐ[k] P) : MvPowerSeries (Fin n) P →ₐ[k] MvPowerSeries (Fin n) P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, map_C]
      congr 1
      exact g.commutes c }

lemma mapAlg_apply (g : P ≃ₐ[k] P) (f : MvPowerSeries (Fin n) P) :
    mapAlgHom g f = MvPowerSeries.map (g : P →+* P) f := rfl

lemma constantCoeff_map {L : Type u} [Field L] [Algebra k L] {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}
    (hΦ : IsValuationCompatible p η Φ) {g : P ≃ₐ[k] P} (hg : ∀ z, ‖g z‖ = ‖z‖) :
    IsValuationCompatible p ((g : P →ₐ[k] P).comp η) ((mapAlgHom g).comp Φ) where
  const h := by
    simp only [AlgHom.comp_apply, mapAlg_apply, MvPowerSeries.constantCoeff_map, hΦ.const]; rfl
  contr h I := by
    simp only [AlgHom.comp_apply, mapAlg_apply, coeff_map]
    have e1 : ((g : P →+* P) (coeff I (Φ h))) = g (coeff I (Φ h)) := rfl
    have e2 : (g : P →ₐ[k] P) (η h) = g (η h) := rfl
    rw [e1, hg, e2, hg]
    exact hΦ.contr h I
  gen N m c hc := by
    obtain ⟨r, h, a, hb, hbox⟩ := hΦ.gen N m c hc
    refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI => ?_⟩
    · have e : (g : P →ₐ[k] P) (η (h s)) = g (η (h s)) := rfl
      simp only [AlgHom.comp_apply, e, hg]; exact hb s
    · have hsum : (∑ s, g (a s) • (mapAlgHom g).comp Φ (h s)) =
          MvPowerSeries.map (g : P →+* P) (∑ s, a s • Φ (h s)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext J
        simp only [AlgHom.comp_apply, mapAlg_apply, coeff_smul, coeff_map, map_mul]
        rfl
      rw [hsum, coeff_map, hbox I hI, ← coeff_map, map_X]

end

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem inverse_subst_unique (hVC : HullDynamics.valuationCompatibleFiber k p) (hFV : HullDynamics.fiberVolume k p) (hFH : HullDynamics.fiberHom k) [Algebra.EssFiniteType k K]
    (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (hP : LargeAction k P) (ht : IsSeparatingBasis k t)
    (S : ChartPredatum p η t j) (a : Fin n → P) (ha : IsInDomain a) :
    ∃ (Q : K →ₐ[k] P) (S' : ChartPredatum p Q t j), S'.M = S.M ∧
    (∀ g, ‖Q g‖ = ‖η g‖) ∧ (∀ h : S.M, Q h = evalAt a (S.Φ h)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = comparison (fun l => C (a l) + X l) (S.Φ h) := by
  obtain ⟨x, hx, -⟩ := exists_separatingTranscendenceBasis (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hfib : HullDynamics.IsFibration ⊥ x (η.comp S.M.val) S.Φ := (hVC S.M P n _ S.Φ S.vc).1 x hx
  obtain ⟨-, hFH2⟩ := hFH S.M P n ⊥ x (η.comp S.M.val) S.Φ hP (relativeSeparableClosure_eq_bot hx) hfib
  obtain ⟨g, -, Ψa, hg, hgη, -, -, -, hΨa, hfibA⟩ := hFH2 a ha
  have hgi : ∀ z, ‖g z‖ = ‖z‖ := norm_of_mem_group hg
  have hvcA : IsValuationCompatible p ((g : P →ₐ[k] P).comp (η.comp S.M.val)) Ψa :=
    (hFV S.M P n ⊥ x _ Ψa hP (relativeSeparableClosure_eq_bot hx) hfibA).2.2.2 rfl _ (constantCoeff_map S.vc hgi)
  let S' : ChartPredatum p ((g : P →ₐ[k] P).comp η) t j :=
    { M := S.M, a := S.a, pow_mem := S.pow_mem, base_mem := S.base_mem, Φ := Ψa, vc := hvcA,
      base := fun m => by rw [hΨa]; exact dependsOnly_comp_trans a (S.base m) }
  refine ⟨(g : P →ₐ[k] P).comp η, S', rfl, fun z => hgi (η z), fun h => hgη h, fun h h' hh => ?_⟩
  have e : h' = h := Subtype.ext hh
  subst e
  exact hΨa h'

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison

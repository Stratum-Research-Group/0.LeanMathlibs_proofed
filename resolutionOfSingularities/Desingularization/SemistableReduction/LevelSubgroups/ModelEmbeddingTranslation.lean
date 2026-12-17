import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.VariableSupport
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TangentSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {p n : ℕ}

lemma norm_apply_eq_of_inG {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (z : P) : ‖g z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
  · have h := hg z hz
    have : g z = z + (g z - z) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

noncomputable def mapAlgHom (g : P ≃ₐ[k] P) : MvPowerSeries (Fin n) P →ₐ[k] MvPowerSeries (Fin n) P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, map_C]
      congr 1
      exact g.commutes c }

lemma mapAlgHom_apply (g : P ≃ₐ[k] P) (f : MvPowerSeries (Fin n) P) :
    mapAlgHom g f = MvPowerSeries.map (g : P →+* P) f := rfl

lemma isVC_map_of_norm_apply_eq {L : Type u} [Field L] [Algebra k L] {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) {g : P ≃ₐ[k] P} (hg : ∀ z, ‖g z‖ = ‖z‖) :
    Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ((g : P →ₐ[k] P).comp η) ((mapAlgHom g).comp Φ) where
  const h := by
    simp only [AlgHom.comp_apply, mapAlgHom_apply, constantCoeff_map, hΦ.const]; rfl
  contr h I := by
    simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    have : ((g : P →+* P) (coeff I (Φ h))) = g (coeff I (Φ h)) := rfl
    have e : (g : P →ₐ[k] P) (η h) = g (η h) := rfl
    rw [this, hg, e, hg]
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
        simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_smul, coeff_map, map_mul]
        rfl
      rw [hsum, coeff_map, hbox I hI, ← coeff_map, map_X]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_model_embedding_eq_cmp_translate (hVC : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) [Algebra.EssFiniteType k K]
    (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (ht : IsSeparatingTranscendenceBasis k t)
    (S : PowerSeriesModel p η t j) (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ (Q : K →ₐ[k] P) (S' : PowerSeriesModel p Q t j), S'.M = S.M ∧
    (∀ g, ‖Q g‖ = ‖η g‖) ∧ (∀ h : S.M, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (S.Φ h) := by
  obtain ⟨x, hx, -⟩ := exists_isSeparatingTranscendenceBasis_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hfib : UniversalPolydiscs.IsUniversalPolydiscFiber ⊥ x (η.comp S.M.val) S.Φ := (hVC S.M P n _ S.Φ S.vc).1 x hx
  obtain ⟨-, hFH2⟩ := hFH S.M P n ⊥ x (η.comp S.M.val) S.Φ hP (isSeparatingTranscendenceBasisOver_bot hx) hfib
  obtain ⟨g, -, Ψa, hg, hgη, -, -, -, hΨa, hfibA⟩ := hFH2 a ha
  have hgi : ∀ z, ‖g z‖ = ‖z‖ := norm_apply_eq_of_inG hg
  have hvcA : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ((g : P →ₐ[k] P).comp (η.comp S.M.val)) Ψa :=
    (hFV S.M P n ⊥ x _ Ψa hP (isSeparatingTranscendenceBasisOver_bot hx) hfibA).2.2.2 rfl _ (isVC_map_of_norm_apply_eq S.vc hgi)
  let S' : PowerSeriesModel p ((g : P →ₐ[k] P).comp η) t j :=
    { M := S.M, a := S.a, pow_mem := S.pow_mem, base_mem := S.base_mem, Φ := Ψa, vc := hvcA,
      base := fun m => by rw [hΨa]; exact onlyIn_cmp_C_add_X a (S.base m) }
  refine ⟨(g : P →ₐ[k] P).comp η, S', rfl, fun z => hgi (η z), fun h => hgη h, fun h h' hh => ?_⟩
  have : h' = h := Subtype.ext hh
  subst this
  exact hΨa h'

end

end Desingularization.SemistableReduction.AnalyticFrames.TangentSubstitution

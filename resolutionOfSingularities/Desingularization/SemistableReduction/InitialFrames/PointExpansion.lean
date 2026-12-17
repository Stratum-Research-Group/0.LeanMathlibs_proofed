import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.SemistableReduction.LevelSubgroups.BoundedHasseDerivatives
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma point_mem_subtowerCompletedField (Y : TaylorData L) (h : Y.S.M) : L.η h ∈ L.KKj := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  have hx := L.ξ_L ⟨h, hm⟩ ⟨S₀.Φ ⟨h, hm⟩, (L.O_eq _).2 ⟨_, S₀.vc.contr ⟨h, hm⟩⟩⟩ rfl
  rw [← hx]
  exact L.O_le _

theorem coordTaylor_point [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) : Y.tayj ⟨L.η h, point_mem_subtowerCompletedField Y h⟩ = Y.S.Φ h := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  let h₀ : S₀.M := ⟨h, hm⟩
  let f : L.O := ⟨S₀.Φ h₀, (L.O_eq _).2 ⟨_, S₀.vc.contr h₀⟩⟩
  have hf : L.ξ f = L.η h := L.ξ_L h₀ f rfl
  let ξ' : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hxf : (⟨L.η h, point_mem_subtowerCompletedField Y h⟩ : L.KKj) = ξ' f :=
    Subtype.ext (by show L.η h = L.ξ f; exact hf.symm)
  ext I
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := isBdd_hasseDeriv I ((L.O_eq _).1 f.2)
  have hT := coeff_taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξ')
    (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
    (fun m hm => by
      have hξ : ξ' ⟨X m, hm⟩ = L.εj m := Subtype.ext ((L.εj_eq m ⟨X m, hm⟩ rfl).symm)
      rw [RingHom.comp_apply, hξ, Y.tayj_ε, ← (L.εj_eq m ⟨X m, hm⟩ rfl)])
    hroot f I ((L.O_eq _).2 hb)
  rw [hxf, ← RingHom.comp_apply, hT]
  exact (Y.Φ_eq h₀ h I ⟨_, (L.O_eq _).2 hb⟩ rfl rfl).symm

theorem subst_inl_pointExpansion [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) :
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Y.Φ h) = subst Y.c (Y.S.Φ h) := by
  rw [← Y.taylor_point, ← coordTaylor_point hroot Y h]
  exact Y.taylor_eq_subst_coordSeries ⟨L.η h, point_mem_subtowerCompletedField Y h⟩ (Y.L_le h)

end Desingularization.SemistableReduction.AffinoidFrames.ModelCoordinates

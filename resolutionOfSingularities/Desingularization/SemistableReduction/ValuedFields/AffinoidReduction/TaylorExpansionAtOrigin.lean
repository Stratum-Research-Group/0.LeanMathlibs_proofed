import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HasseDerivative
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FiberCoefficients

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

lemma eta_mem_subfield (Y : TowerLayer L) (h : Y.S.M) : L.η h ∈ L.KKj := by
  have hm : (h : K) ∈ S₀.M := by rw [← Y.M_eq]; exact h.2
  have := L.ξ_L ⟨h, hm⟩ ⟨S₀.Φ ⟨h, hm⟩, (L.O_eq _).2 ⟨_, S₀.vc.contr ⟨h, hm⟩⟩⟩ rfl
  rw [← this]
  exact L.O_le _

theorem taylor_apply_eta [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TowerLayer L) (h : Y.S.M) : Y.tayj ⟨L.η h, eta_mem_subfield Y h⟩ = Y.S.Φ h := by
  have hm : (h : K) ∈ S₀.M := by rw [← Y.M_eq]; exact h.2
  let h₀ : S₀.M := ⟨h, hm⟩
  let f : L.O := ⟨S₀.Φ h₀, (L.O_eq _).2 ⟨_, S₀.vc.contr h₀⟩⟩
  have hf : L.ξ f = L.η h := L.ξ_L h₀ f rfl
  let ξ' : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hxf : (⟨L.η h, eta_mem_subfield Y h⟩ : L.KKj) = ξ' f :=
    Subtype.ext (by show L.η h = L.ξ f; exact hf.symm)
  ext I
  have hb : IsBounded (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.hasseDeriv I (f : series n P)) := isBounded_hasseDeriv I ((L.O_eq _).1 f.2)
  have hT := taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξ')
    (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
    (fun m hm => by
      have : ξ' ⟨X m, hm⟩ = L.εj m := Subtype.ext ((L.εj_eq m ⟨X m, hm⟩ rfl).symm)
      rw [RingHom.comp_apply, this, Y.tayj_ε, ← (L.εj_eq m ⟨X m, hm⟩ rfl)])
    hroot f I ((L.O_eq _).2 hb)
  rw [hxf, ← RingHom.comp_apply, hT]
  exact (Y.Φ_eq h₀ h I ⟨_, (L.O_eq _).2 hb⟩ rfl rfl).symm

theorem phi_mem_image [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TowerLayer L) (h : Y.S.M) :
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Y.Φ h) = subst Y.c (Y.S.Φ h) := by
  rw [← Y.expansion_mem_field, ← taylor_apply_eta hroot Y h]
  exact Y.coeff_eq_expansion ⟨L.η h, eta_mem_subfield Y h⟩ (Y.L_le h)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution

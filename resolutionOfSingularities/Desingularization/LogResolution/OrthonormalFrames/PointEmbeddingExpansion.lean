import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
import Desingularization.LogResolution.AdditivePolynomials.TaylorProperties
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma pointEmbedding_mem_completedFirstVarsField (Y : TaylorData L) (h : Y.S.M) : L.η h ∈ L.KKj := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  have hx := L.ξ_L ⟨h, hm⟩ ⟨S₀.Φ ⟨h, hm⟩, (L.O_eq _).2 ⟨_, S₀.vc.contr ⟨h, hm⟩⟩⟩ rfl
  rw [← hx]
  exact L.O_le _

theorem flagTaylor_pointEmbedding [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) : Y.tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ = Y.S.Φ h := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  let h₀ : S₀.M := ⟨h, hm⟩
  let f : L.O := ⟨S₀.Φ h₀, (L.O_eq _).2 ⟨_, S₀.vc.contr h₀⟩⟩
  have hf : L.ξ f = L.η h := L.ξ_L h₀ f rfl
  let ξ' : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hxf : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ : L.KKj) = ξ' f :=
    Subtype.ext (by show L.η h = L.ξ f; exact hf.symm)
  ext I
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.LogResolution.DeckTransformations.hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := hasBoundedCoeffs_hasseDeriv I ((L.O_eq _).1 f.2)
  have hT := coeff_taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξ')
    (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
    (fun m hm => by
      have hξ : ξ' ⟨X m, hm⟩ = L.εj m := Subtype.ext ((L.εj_eq m ⟨X m, hm⟩ rfl).symm)
      rw [RingHom.comp_apply, hξ, Y.tayj_ε, ← (L.εj_eq m ⟨X m, hm⟩ rfl)])
    hroot f I ((L.O_eq _).2 hb)
  rw [hxf, ← RingHom.comp_apply, hT]
  exact (Y.Φ_eq h₀ h I ⟨_, (L.O_eq _).2 hb⟩ rfl rfl).symm

theorem subst_inl_expansion_eq_subst_coordChange [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) :
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Y.Φ h) = subst Y.c (Y.S.Φ h) := by
  rw [← Y.taylor_pointEmbedding, ← flagTaylor_pointEmbedding hroot Y h]
  exact Y.taylor_eq_subst_coordChange ⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ (Y.L_le h)

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

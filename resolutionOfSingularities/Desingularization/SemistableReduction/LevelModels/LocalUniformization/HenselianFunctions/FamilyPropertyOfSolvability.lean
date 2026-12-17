import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPreservesGenericPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isCentredPoint_comp_isometry {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S x (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp π) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, hj]
    exact h.1 f
  · rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, hj]
    exact h.2 i f hf

theorem isConjugateOfIdentity_familyPoint (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (Z : LaterGaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtension Z t g)
    (P : BallDynamics.ChartPoint Z) (hP : BallDynamics.IsConjugateOfIdentity Z P) (hl : P.1 ∈ X.Lev 6) :
    BallDynamics.IsConjugateOfIdentity Z (familyPoint Z true t P) ∧ BallDynamics.IsConjugateOfIdentity Z (familyPoint Z false t P) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := aut_apply_variables_eq Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_valuationChart_ring X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_subalgebra_eq_henselization_productChartRing (X := X) hP1 hLF hGK
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hP
  have hl1 := mem_level_one_of_mem_level_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).map_param]
  have hπ := isCentredPoint_comp_isometry hpt j hj
  have hPe : (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) →
      (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → (∀ i, h (BallDynamics.allVars Z i) = BallDynamics.allVars Z i) → BallDynamics.IsConjugateOfIdentity Z (familyPoint Z bb t P) := by
    intro bb h hhi hh ha hv
    have eq : X.mφ bb t P.1 = (((h.trans j : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (productChartRing X.C₁ a).val := by
      refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
      · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
          rw [← SetLike.mem_coe, hS₂']
          cases bb
          · exact (X.g_mem t f hf).2
          · exact (X.g_mem t f hf).1
        have := X.mφ_eq S₂ hRa2 hS₂' _ hπ bb t f ⟨_, hm⟩ rfl
        rw [hPe] at this
        rw [this, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply,
          AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, hh f hf]
      · rw [(X.map_apply_eq_of_eq_param _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
          AlgEquiv.trans_apply, hj1 f, hf, ha]
    refine ⟨h.trans j, fun z => by rw [AlgEquiv.trans_apply, hj, hhi], fun i => by
      rw [AlgEquiv.trans_apply, ha, hja], fun f => ?_, fun i => ?_⟩
    · show X.mφ bb t P.1 f = _
      rw [eq, AlgHom.comp_apply, Subalgebra.val_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
    · show P.2 i = _
      rw [hj2 i, AlgEquiv.trans_apply, hv i]
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  exact ⟨key true g hi (fun f hf => hg f ((le_sup_left : K ≤ adjoinParams K a) (hK f hf))) ga fixv,
    key false g.symm hi' (fun f hf => symm_eq_parameterFamily_aut_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)⟩

theorem familyProperty_of_familySolvesProperty (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hS : FamilySolvesProperty (X := X) (Y := Y))
    (hE : FamilyPreservesGenericPoints (X := X) (Y := Y)) : FamilyProperty (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨hLev, hΘ, -, hCl, hE0, hE1, -, hb1, hsm, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hs1, hs2⟩ := hS Z D J R₀ A₀ hH t ht g hG
  obtain ⟨he1, hgs⟩ := hE Z D J R₀ A₀ hH t ht g hG
  let F : CompatibleFamily D :=
    { φ := familyPoint Z true t
      φi := familyPoint Z false t
      φ_lev := ?_
      φi_φ := ?_
      Psi := fun Q s s' => X.Psi t Q.1 s s'
      close := ?_
      φ_E0 := ?_
      φ_E1 := ?_
      gsφ := ?_
      solve := hs1
      solve_inv := hs2 }
  refine ⟨F, rfl, rfl⟩
  · intro l hl Q hQ
    rw [hLev] at hQ ⊢
    exact ⟨⟨(X.m_lev l hl Q.1 hQ.1).2.1 true t, hQ.2⟩, ⟨(X.m_lev l hl Q.1 hQ.1).2.1 false t, hQ.2⟩⟩
  · intro Q hQ
    rw [hLev] at hQ
    exact ⟨Prod.ext ((X.m_inv Q.1 hQ.1 true).2 t) rfl, Prod.ext ((X.m_inv Q.1 hQ.1 false).2 t) rfl⟩
  · intro Q hQ s hs s' hs' hψ
    rw [hLev] at hQ
    rw [hCl, hΘ]
    exact ⟨X.close_φ Q.1 hQ.1 t s s' ((hsm s).mp hs) ((hsm s').mp hs') hψ, rfl⟩
  · intro P hP
    have hl : P ∈ D.Lev 6 := D.E0_lev P hP
    rw [hLev] at hl
    rw [hE0] at hP ⊢
    exact isConjugateOfIdentity_familyPoint hP1 hLF Z hGa t g hG P hP hl.1
  · intro Q hQ
    rw [hE1] at hQ ⊢
    exact he1 Q hQ
  · intro Q Q' hQ hQQ
    rw [hE1] at hQ
    rw [hb1] at hQQ ⊢
    exact hgs Q Q' hQ hQQ

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

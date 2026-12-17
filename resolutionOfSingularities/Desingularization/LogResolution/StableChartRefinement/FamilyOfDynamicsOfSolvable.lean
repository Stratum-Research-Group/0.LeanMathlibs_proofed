import Desingularization.LogResolution.StableChartRefinement.FamilyPreservingPointsAndBalls
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem isCentredPoint_comp_isometry {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S x ((j : Ω →ₐ[k] Ω).comp π) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]
    exact h.1 f
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]
    exact h.2 i f hf

theorem isConjugateOfIdentity_mapByFamily (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtensionOfFamily Z t g)
    (P : ChartDynamics.Point Z) (hP : ChartDynamics.IsConjugateOfIdentity Z P) (hl : P.1 ∈ X.Lev 6) :
    ChartDynamics.IsConjugateOfIdentity Z (mapByFamily Z true t P) ∧ ChartDynamics.IsConjugateOfIdentity Z (mapByFamily Z false t P) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := apply_variables_eq_of_fixes_gaussVars Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hP
  have hl1 := mem_pointLevel_one_of_mem_pointLevel_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param_eq]
  have hπ := isCentredPoint_comp_isometry hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgEquiv.coe_toAlgHom]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) →
      (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → (∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) → ChartDynamics.IsConjugateOfIdentity Z (mapByFamily Z bb t P) := by
    intro bb h hhi hh ha hv
    have eq : X.mφ bb t P.1 = ((h.trans j : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin X.C₁ a).val := by
      refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
      · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
          rw [← SetLike.mem_coe, hS₂']
          cases bb
          · exact (X.g_mem t f hf).2
          · exact (X.g_mem t f hf).1
        have := X.mφ_eq S₂ hRa2 hS₂' _ hπ bb t f ⟨_, hm⟩ rfl
        rw [hPe] at this
        rw [this, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, hh f hf]
      · rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom,
          AlgEquiv.trans_apply, hj1 f, hf, ha]
    refine ⟨h.trans j, fun z => by rw [AlgEquiv.trans_apply, hj, hhi], fun i => by
      rw [AlgEquiv.trans_apply, ha, hja], fun f => ?_, fun i => ?_⟩
    · show X.mφ bb t P.1 f = _
      rw [eq, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom]
    · show P.2 i = _
      rw [hj2 i, AlgEquiv.trans_apply, hv i]
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  exact ⟨key true g hi (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) ga fixv,
    key false g.symm hi' (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)⟩

theorem existsFamilyOfDynamics_of_familySolvable (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hS : FamilySolvable (X := X) (Y := Y))
    (hE : FamilyPreservesPointsAndBalls (X := X) (Y := Y)) : ExistsFamilyOfDynamics (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨hLev, hΘ, -, hCl, hE0, hE1, -, hb1, hsm, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hs1, hs2⟩ := hS Z D J R₀ A₀ hH t ht g hG
  obtain ⟨he1, hgs⟩ := hE Z D J R₀ A₀ hH t ht g hG
  let F : Desingularization.HenselianFunctions.CompatibleBijection D :=
    { φ := mapByFamily Z true t
      φi := mapByFamily Z false t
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
    exact isConjugateOfIdentity_mapByFamily hP1 hLF Z hGa t g hG P hP hl.1
  · intro Q hQ
    rw [hE1] at hQ ⊢
    exact he1 Q hQ
  · intro Q Q' hQ hQQ
    rw [hE1] at hQ
    rw [hb1] at hQQ ⊢
    exact hgs Q Q' hQ hQQ

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

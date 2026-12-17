import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.EvalPointHom
import Desingularization.LogResolution.StableChartRefinement.ThetaMapConjugacy
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem liesOver_compAutomorphism_thetaMap (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : IsCompatibleAutomorphism Z g) (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ)
    (hσ' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ)) (P : Point Z) (hP : LiesOver Z (E.restrictToAdjoin σ) P) (s : Fin X.e → Ω)
    (hs : ∀ i, σ (E.parameter i) = s i * P.2 0) (hsm : ∀ i, ‖s i‖₊ ≤ X.ρ) :
    LiesOver Z (E.restrictToAdjoin (E.compAutomorphism g E.gS σ)) (thetaMap Z true s P) := by
  have hgu : g Y.u = Y.u := by rw [hg.2.1 _ (gaussVariable_mem_adjoinTuple_embedding_fieldRange Y)]; exact Y.pushedFamilies_apply_gaussVariable_eq.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hg.2.1 _ (tuple_mem_adjoinTuple_embedding_fieldRange Y i)]; exact theta_toAlgEquiv_apply_tuple Y i
  have hgv : ∀ i, g (allGaussVars Z i) = allGaussVars Z i := by
    intro i; rcases variables_eq_gaussVariable_or_gaussVars Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hg.2.2.1 l
  have hL : P.1 ∈ X.Lev 1 := pointLevel_subset_of_le X (by omega) (underPointMemLevelSix hB Z hGaussTupleAdjoin hGQ _ P.1 hσ' hP.1)
  have hσu : σ ⟨Y.u, E.adjoin_le (variables_mem_centerSubalgebraAdjoin Z 0)⟩ = P.2 0 := hP.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl
  have hun : ‖P.2 0‖ = ‖Y.u‖ := by
    rw [← hP.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl,
      norm_map_eq_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) (E.restrictToAdjoin σ) (fun f => (hσ'.1 f).1) hσ'.2 _ (variables_isMonomial Z 0)]
    simp [variables_zero]
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := nnnorm_gaussVariable Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hP0 : P.2 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hun; exact hu0 (norm_eq_zero.1 hun.symm)
  have ht : ∀ i, σ (scaledParameter E i) = ((σ : E.S →+* Ω).comp (pointCodRestrict E)) X.ν₂ * s i := by
    intro i
    have e : scaledParameter E i * ⟨Y.u, E.adjoin_le (variables_mem_centerSubalgebraAdjoin Z 0)⟩ = pointCodRestrict E X.ν₂ * E.parameter i := by
      apply Subtype.ext
      show secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
      field_simp
    have e2 := congrArg σ e
    rw [map_mul, map_mul, hσu, hs i] at e2
    have e3 : σ (scaledParameter E i) * P.2 0 = (σ (pointCodRestrict E X.ν₂) * s i) * P.2 0 := by rw [e2]; ring
    exact mul_right_cancel₀ hP0 e3
  have hρ : restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ (E.restrictToAdjoin σ)) = (σ : E.S →+* Ω).comp (pointCodRestrict E) :=
    RingHom.ext fun r => restrictToCenterSubring_extendedSecondChartPoint_eq hB hGaussTupleAdjoin hGQ E σ r
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
    let b : centerSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true s P.1 f₀ = E.restrictToAdjoin (E.compAutomorphism g E.gS σ) f₁
    rw [e₀, letterMove_eq_secondPointMap hB Z hGaussTupleAdjoin hGQ (E.restrictToAdjoin σ) hσ' P.1 hP.1 s hsm b]
    let f' : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hg.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (secondChartRingHom Y) (fun b' f'' hf'' => by
      rw [secondChartRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    have hgf : g (f₁ : Ω) = X.T₂ true ((E.S.val : E.S →+* Ω).comp (evalPointHom E)) b := by
      rw [hQb, hgQ, hΘ, val_comp_evalPointHom_eq_evalPoint]
    have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
    obtain ⟨hmem, hσF⟩ := exists_mem_map_presentedFunction_eq E.C E.G E.full E.S (by rw [E.hS, E.hC]) σ hσ
      ((X.h₂ true).hf b ⟨b.1, h12 b.2⟩ rfl) (evalPointHom E) (by rw [val_comp_evalPointHom_eq_evalPoint]; exact isAdmissible_evalPoint_secondChartRingHom Z _ (norm_secondChartRingHom_secondScale_mul_div_le_one Y))
      (fun _ => exists_surjective_groundPolynomial_near ((E.S.val : E.S →+* Ω).comp (evalPointHom E))
        (fun r hr => by
          rw [val_comp_evalPointHom_eq_evalPoint]; simp only [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rw [secondChartRingHom_apply]
          exact ⟨_, by simpa [X.grΘ.1] using hr, rfl⟩)
        (by
          rintro _ ⟨c, hc, rfl⟩
          refine ⟨⟨⟨c, X.mem_of_mem_ground _ hc⟩, mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType _ hc⟩, by simpa [X.grΘ.1] using hc, ?_⟩
          rw [val_comp_evalPointHom_eq_evalPoint]; simp only [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rw [secondChartRingHom_apply]; rfl))
    rw [InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.compAutomorphism_apply]
    have e1 : (⟨g ((⟨(f₁ : Ω), E.adjoin_le f₁.2⟩ : E.S) : Ω), E.gS _ (E.adjoin_le f₁.2)⟩ : E.S) = ⟨_, hmem⟩ :=
      Subtype.ext hgf
    rw [e1, hσF, comp_evalPointHom_eq_evalPoint, hρ]
    have eT : (fun i => σ (scaledParameter E i)) = fun i => ((σ : E.S →+* Ω).comp (pointCodRestrict E)) X.ν₂ * s i := funext ht
    rw [eT]
  · intro i f₀ f₁ hf₀ hf₁
    show X.mΘ true s P.1 f₀ = E.restrictToAdjoin (E.compAutomorphism g E.gS σ) f₁
    rw [(X.moves_apply_eq_of_mem_pointLevel_one P.1 hL i f₀ hf₀).1 true s hsm, hP.1.2 i f₀ f₁ hf₀ hf₁, InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.restrictToAdjoin_apply,
      InvariantHenselization.compAutomorphism_apply]
    congr 1
    apply Subtype.ext
    show (f₁ : Ω) = g (f₁ : Ω)
    rw [hf₁, hga]
  · intro i f hf
    show E.restrictToAdjoin (E.compAutomorphism g E.gS σ) f = P.2 i
    rw [InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.compAutomorphism_apply, ← hP.2 i f hf, InvariantHenselization.restrictToAdjoin_apply]
    congr 1
    apply Subtype.ext
    show g (f : Ω) = f
    rw [hf, hgv]

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall

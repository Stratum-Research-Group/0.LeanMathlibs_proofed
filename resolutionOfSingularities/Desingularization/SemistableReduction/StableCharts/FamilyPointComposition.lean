import Desingularization.SemistableReduction.StableCharts.CompatibleFirstExtension
import Desingularization.SemistableReduction.StableCharts.FamilyExistenceConditions
import Desingularization.SemistableReduction.StableCharts.AutomorphismPoints
import Desingularization.SemistableReduction.StableCharts.EqualizerSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem productChartRing_le_append (Z : LaterGaussExtension Y) : productChartRing Z.R₁ a ≤ productChartRing Z.R₁ (Fin.append a Y.c) := by
  rintro f ⟨p, hp, q, hq, h1, e⟩
  have hsub : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  exact ⟨p, hsub hp, q, hsub hq, h1, e⟩

theorem liesOver_compAut_familyPoint (Z : LaterGaussExtension Y) (t : Fin n) (bb : Bool) {g : Ω ≃ₐ[k] Ω} (E : TowerExtensions.CompatibleAutomorphisms.StableHenselization Z g)
    (h₁ : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h₁ f ∈ E.S)
    (hQh : ∀ f' : adjoinTuple K ![Y.u], h₁ (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f'))
    (ha : ∀ i, h₁ (a i) = a i) (hv : ∀ i, h₁ (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i)
    (S₂ : Subalgebra k Ω) (hS₂ : (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (hRa2 : productChartRing X.C₁ a ≤ S₂)
    (ρ : S₂ →ₐ[k] Ω) (hρ : IsCentredPoint S₂ X.C₂.x ρ)
    (hρQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : S₂), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → ρ f' = Y.Q f)
    (hρa : ∀ i (f' : S₂), (f' : Ω) = a i → ρ f' = a i) (hρv : ∀ f, ρ f ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a))
    (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (hσ' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ))
    (P : TowerExtensions.Point Z) (hP : TowerExtensions.LiesOver Z (E.restrictBase σ) P) (hl : P.1 ∈ X.Lev 1) :
    TowerExtensions.LiesOver Z (E.restrictBase (E.compAut h₁ hh σ)) (familyPoint Z bb t P) := by
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  have hC23 : ∀ f ∈ X.C₂.R, f ∈ X.C₃.R := fun f hf => (X.h₃ true).le.1.1 hf
  have hρS : ∀ f : S₂, ρ f ∈ E.S := fun f => by
    rw [← SetLike.mem_coe, E.hS]; exact localHenselization_mono _ (productChartRing_le_append Z) (hρv f)
  let τ : S₂ →ₐ[k] Ω := σ.comp (AlgHom.codRestrict ρ E.S hρS)
  have hτv : ∀ f, τ f = σ ⟨ρ f, hρS f⟩ := fun f => rfl
  let eu : ∀ f₀ : Ω, f₀ ∈ X.C₂.R → adjoinTuple K ![Y.u] := fun f₀ hf =>
    ⟨f₀, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_localRing X.C₂ f₀ hf)⟩
  let eb : ∀ f₀ : Ω, f₀ ∈ X.C₂.R → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun f₀ hf =>
    ⟨f₀, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (eu f₀ hf).2⟩
  have hQb : ∀ f₀ (hf : f₀ ∈ X.C₂.R), Z.Qb (eb f₀ hf) = Y.Q (eu f₀ hf) := fun f₀ hf => Z.Qb_Q _ _ rfl
  have hR1 : ∀ f₀ (hf : f₀ ∈ X.C₂.R), Y.Q (eu f₀ hf) ∈ productChartRing Z.R₁ a := fun f₀ hf => by
    rw [← hQb f₀ hf]; exact le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ _) (Z.above (eb f₀ hf) (hC23 _ hf)).1)
  have hτQ : ∀ (f : S₂) (hf : (f : Ω) ∈ X.C₂.R), τ f = E.restrictBase σ ⟨_, hR1 _ hf⟩ := fun f hf => by
    rw [hτv, TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply]; exact congrArg σ (Subtype.ext (hρQ (eu _ hf) f hf rfl))
  have hinv : ∀ e ∈ Z.R₁.R, normValuation Ω e = 1 → e⁻¹ ∈ productChartRing Z.R₁ a := fun e he we =>
    ⟨1, one_mem _, e, le_sup_left (a := Z.R₁.R) he, we, by rw [one_div]⟩
  have hτ : IsCentredPoint S₂ X.C₂.x τ := by
    refine ⟨fun f => ⟨(hσ.1 _).1, fun hf => (hσ.1 _).2 ((hρ.1 f).2 hf)⟩, fun i f hf => ?_⟩
    have hfx : (f : Ω) ∈ X.C₂.R := hf ▸ (X.C₂.x_mem i).1
    rw [hτQ f hfx]
    have hmono : Z.R₁.IsMonomial (Y.Q (eu _ hfx)) := by
      rw [← hQb (f : Ω) hfx]; exact (Z.above _ (hC23 _ hfx)).2.2 (by show X.C₃.IsMonomial (f : Ω); rw [hf]; exact (X.h₃ true).le.2 i)
    rw [AutomorphismPoints.norm_apply_monomial_eq Z.R₁ (productChartRing Z.R₁ a) (TowerExtensions.GenericShiftDynamics.chart_le_productChartRing Z) hinv (E.restrictBase σ) hσ' ⟨_, hR1 _ hfx⟩ hmono]
    have := hρ.2 i f hf
    rw [hρQ (eu _ hfx) f hfx rfl] at this
    exact this
  have hQeq : P.1 = τ.comp (Subalgebra.inclusion hRa2) := by
    refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hf2 := hC12 _ hf
      rw [hP.1.1 (eb _ hf2) f ⟨_, hR1 _ hf2⟩ hf rfl (hQb _ hf2).symm]
      show _ = τ (Subalgebra.inclusion hRa2 f)
      rw [hτQ _ hf2]
      rfl
    · rw [hP.1.2 i f ⟨a i, TowerExtensions.GenericShiftDynamics.tuple_mem_productChartRing Z.R₁ i⟩ hf rfl]
      show _ = σ ⟨ρ (Subalgebra.inclusion hRa2 f), hρS _⟩
      rw [TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply]
      exact congrArg σ (Subtype.ext (hρa i _ (by rw [Subalgebra.coe_inclusion]; exact hf)).symm)
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ hf₀ hf₁ => ?_⟩, fun i f hf => ?_⟩
  · have hf' : (f₀ : Ω) ∈ X.C₁.R := hf₀ ▸ hf
    have hm : (if bb then (FF t).g else (FF t).g.symm) f₀ ∈ S₂ := by
      rw [← SetLike.mem_coe, hS₂]
      cases bb
      · exact (X.g_mem t f₀ hf').2
      · exact (X.g_mem t f₀ hf').1
    have e3 := X.mφ_eq S₂ hRa2 hS₂ τ hτ bb t f₀ ⟨_, hm⟩ rfl
    rw [← hQeq] at e3
    let fu : adjoinTuple K ![Y.u] := ⟨f₀, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_localRing X.C₁ f₀ hf')⟩
    have hind := Y.ind S₂ hS₂ ρ hρ hρQ hρa t fu hf' ⟨_, hm⟩
    have e4 : (f₁ : Ω) = Y.Q fu := by rw [hf₁]; exact Z.Qb_Q fu f hf₀.symm
    show X.mφ bb t P.1 f₀ = E.restrictBase (E.compAut h₁ hh σ) f₁
    rw [e3, TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply, TowerExtensions.CompatibleAutomorphisms.StableHenselization.compAut_apply, hτv]
    congr 1; apply Subtype.ext
    show ρ ⟨_, hm⟩ = h₁ (f₁ : Ω)
    rw [e4, hQh]
    cases bb
    · exact (hind.2 rfl).symm
    · exact (hind.1 rfl).symm
  · show X.mφ bb t P.1 f₀ = E.restrictBase (E.compAut h₁ hh σ) f₁
    rw [(X.moves_apply_coordinate_eq _ hl i f₀ hf₀).2.1 bb t, hP.1.2 i f₀ f₁ hf₀ hf₁, TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply, TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply,
      TowerExtensions.CompatibleAutomorphisms.StableHenselization.compAut_apply]
    congr 1; apply Subtype.ext
    show (f₁ : Ω) = h₁ (f₁ : Ω)
    rw [hf₁, ha]
  · show E.restrictBase (E.compAut h₁ hh σ) f = P.2 i
    rw [← hP.2 i f hf, TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply, TowerExtensions.CompatibleAutomorphisms.StableHenselization.restrictBase_apply, TowerExtensions.CompatibleAutomorphisms.StableHenselization.compAut_apply]
    congr 1; apply Subtype.ext
    show h₁ (f : Ω) = f
    rw [hf, hv]

end
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows

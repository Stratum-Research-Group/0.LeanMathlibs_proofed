import Desingularization.SemistableReduction.StableCharts.FiberAndUnitBallPreservation
import Desingularization.SemistableReduction.StableCharts.FamilyExistenceOfSolutions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem familyPreservesFiber_of_existsSecondChartPoint (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hQP : ExistsSecondChartPoint (X := X) (Y := Y)) :
    FamilyPreservesFiber (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht _g _hg Q hQ
  have hKle : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hsec := hQP Z D J R₀ A₀ hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, hJ, -⟩ := hH
  obtain ⟨S₂, hS₂, hRa2, -, -, -⟩ :=
    exists_localHenselization_secondChart_subalgebra (X := X) hP1 hLF (isGaussTuple_mono hKle hGa)
  obtain ⟨ρ, hρc, hρQ, hρa, -⟩ := hsec S₂ hS₂
  obtain ⟨j, hj, hja, ⟨hPU1, hPU2⟩, hP2⟩ := hQ
  have hπc : IsCentredPoint S₂ X.C₂.x ((j : Ω →ₐ[k] Ω).comp ρ) := isCentredPoint_comp_isometry hρc j hj
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h23 : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1
  have hQeq : Q.1 = ((j : Ω →ₐ[k] Ω).comp ρ).comp (Subalgebra.inclusion hRa2) := by
    apply productChartRing_algHom_ext X.C₁ a
    · intro f hf
      have hxK : (f : Ω) ∈ K := mem_of_mem_localRing X.C₁ _ hf
      let fu : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hxK⟩
      let fb : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, hKle hxK⟩
      have hR1 : Z.Qb fb ∈ productChartRing Z.R₁ a :=
        le_centerSubalgebra (normValuation Ω) _
          ((le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) (Z.above fb (h23 (h12 hf))).1)
      rw [hPU1 fb f ⟨Z.Qb fb, hR1⟩ hf rfl rfl]
      show j (Z.Qb fb) = j (ρ (Subalgebra.inclusion hRa2 f))
      rw [hρQ fu (Subalgebra.inclusion hRa2 f) (h12 hf) rfl, Z.Qb_Q fu fb rfl]
    · intro i f hf
      have ha1 : a i ∈ productChartRing Z.R₁ a :=
        le_centerSubalgebra (normValuation Ω) _
          ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a))
            (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hPU2 i f ⟨a i, ha1⟩ hf rfl]
      show j (a i) = j (ρ (Subalgebra.inclusion hRa2 f))
      rw [hρa i _ hf]
  have key : ∀ (bb : Bool) (h : Ω ≃ₐ[k] Ω), (∀ z, ‖h z‖ = ‖z‖) → (∀ i, h (a i) = a i) →
      (∀ i, h (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i) →
      (∀ (fu : adjoinTuple K ![Y.u]) (f' : S₂), (fu : Ω) ∈ X.C₁.R →
        (f' : Ω) = (if bb then (FF t).g else (FF t).g.symm) fu → h (Y.Q fu) = ρ f') →
      TowerExtensions.IsConjugateOfLaterIdentity Z (familyPoint Z bb t Q) := by
    intro bb h hi ha hpg hmain
    have hmem : ∀ x ∈ X.C₁.R, (if bb then (FF t).g else (FF t).g.symm) x ∈ S₂ := by
      intro x hx
      have hx' := X.g_mem t x hx
      have hS : (if bb then (FF t).g else (FF t).g.symm) x ∈ (S₂ : Set Ω) := by
        rw [hS₂]
        cases bb
        · simpa using hx'.2
        · simpa using hx'.1
      exact hS
    have hfa : ∀ i, (if bb then (FF t).g else (FF t).g.symm) (a i) = a i := by
      intro i
      cases bb
      · simpa using ((FF t).g.symm_apply_eq).mpr ((FF t).apply_param i).symm
      · simpa using (FF t).apply_param i
    refine ⟨h.trans j, fun z => by simp [hi, hj], fun i => by simp [ha, hja], ⟨?_, ?_⟩, ?_⟩
    · intro fb f₀ f₁ hf hf₀ hf₁
      have hx : (f₀ : Ω) ∈ X.C₁.R := hf₀ ▸ hf
      have hxK : (f₀ : Ω) ∈ K := mem_of_mem_localRing X.C₁ _ hx
      let fu : adjoinTuple K ![Y.u] := ⟨f₀, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hxK⟩
      show X.mφ bb t Q.1 f₀ = j (h (f₁ : Ω))
      rw [hQeq, X.mφ_eq S₂ hRa2 hS₂ _ hπc bb t f₀ ⟨_, hmem _ hx⟩ rfl, hf₁, Z.Qb_Q fu fb hf₀.symm,
        hmain fu ⟨_, hmem _ hx⟩ hx rfl]
      rfl
    · intro i f₀ f₁ hf₀ hf₁
      have hS : (if bb then (FF t).g else (FF t).g.symm) (f₀ : Ω) ∈ S₂ := by
        rw [hf₀, hfa i, ← hf₀]
        exact hRa2 f₀.2
      show X.mφ bb t Q.1 f₀ = j (h (f₁ : Ω))
      rw [hQeq, X.mφ_eq S₂ hRa2 hS₂ _ hπc bb t f₀ ⟨_, hS⟩ rfl, hf₁, ha i]
      show j (ρ ⟨_, hS⟩) = j (a i)
      rw [hρa i ⟨_, hS⟩ (by show (if bb then (FF t).g else (FF t).g.symm) (f₀ : Ω) = a i; rw [hf₀, hfa i])]
    · intro i f hf
      have h2 := hP2 i f hf
      show _ = Q.2 i
      rw [← h2]
      show j (h (f : Ω)) = j (f : Ω)
      rw [hf, hpg i]
  obtain ⟨g₁, hg₁i, hg₁F, hg₁b, -⟩ := hJ t ht
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
  have hQmem : ∀ fu : adjoinTuple K ![Y.u], Y.Q fu ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
    fun fu => (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ((AlgHom.mem_fieldRange).mpr ⟨fu, rfl⟩)
  have hg₁u : g₁ Y.u = Y.u := by
    have huQ : Y.u ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := by
      have := hQmem ⟨Y.u, hu⟩
      rwa [Y.Q_u ⟨Y.u, hu⟩ rfl] at this
    rw [hg₁F _ huQ]
    exact Y.families_apply_generator_eq.1 t
  have hg₁a : ∀ i, g₁ (a i) = a i := by
    intro i
    have hm : a i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
      (le_sup_right : adjoin k (Set.range (Fin.append a Y.c)) ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩)
    rw [hg₁F _ hm, ← Fin.append_left a Y.c i]
    exact (Y.FF₁ t).apply_param _
  have hg₁pg := map_variables_eq_of_map_parameter_eq_of_map_gaussVariables_eq Z g₁ hg₁u hg₁b
  have hsymm : ∀ v, g₁ v = v → g₁.symm v = v := fun v hv => (g₁.symm_apply_eq).mpr hv.symm
  have hind := Y.ind S₂ hS₂ ρ hρc hρQ hρa t
  refine ⟨key true g₁ hg₁i hg₁a hg₁pg ?_,
    key false g₁.symm ?_ (fun i => hsymm _ (hg₁a i)) (fun i => hsymm _ (hg₁pg i)) ?_⟩
  · intro fu f' hfu hf'
    rw [hg₁F _ (hQmem fu)]
    exact (hind fu hfu f').1 (by simpa using hf')
  · intro z
    have := hg₁i (g₁.symm z)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · intro fu f' hfu hf'
    rw [symm_eq_isometricFamily_symm (Y.FF₁ t) g₁ hg₁i hg₁F _ ((AlgHom.mem_fieldRange).mpr ⟨fu, rfl⟩)]
    exact (hind fu hfu f').2 (by simpa using hf')

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows

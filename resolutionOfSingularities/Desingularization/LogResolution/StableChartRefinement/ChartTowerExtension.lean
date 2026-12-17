import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CenterRingNormBounds
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartTower
open Desingularization.LogResolution.PushedBall.DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

theorem exists_chartTower_extending_chartPointTower [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hHE : LeadingTermTrivialLetterExtends k Ω) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hO : LocalMonomializationOneModelDirected k Ω (normValuation Ω))
    (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K) (hG₁ : C₁.IsCenterOfFiniteType κg)
    (hgA : ∀ l, (ℓA l).gr = groundComapSubfield κg K)
    (hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < ‖r‖₊ ∧ ‖r‖₊ < y)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (hT : ShiftLetterData k Ω p K a FF Θ Θi)
    (G : ∀ t, GroupLawData (FF t)) (X₀ : ChartPointTower k Ω p K a FF ℓA Θ Θi C₁) (hθX : X₀.θ < C₁.infLogJacobianNorm ^ 4)
    (hcR : ∀ t i, (((G t).c i : K) : Ω) ∈ C₁.R)
    (ϖ : K) (hϖ0 : (ϖ : Ω) ≠ 0) (hϖ : ∀ t, max (G t).θ 0 ≤ ‖(ϖ : Ω)‖) (hϖX : ‖(ϖ : Ω)‖₊ ≤ X₀.θ)
    (ρA : ℝ≥0) (νA : K) (hνA0 : (νA : Ω) ≠ 0) (hνA1 : ‖(νA : Ω)‖₊ < 1) (hρAX : ρA ≤ X₀.ρ)
    (hρAν : ρA * ‖(νA : Ω)‖₊ ≤ 1)
    (hEvA : ∀ l, EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K =>
      D.IsAdaptedMonomial (νA : Ω) → ∃ (hν : νA ∈ centerSubring D) (T : _), IsHenselianLetterExtension (ℓA l) C₁ D ⟨νA, hν⟩ T))
    (Fx : ∀ {e' : ℕ}, ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → Prop)
    (hfix : Fx Θ Θi)
    (S₂ : Finset Ω) (hS₂ : ∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ ((X.νA : K) : Ω) = (νA : Ω) ∧ 1 ≤ X.e ∧ (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ GroupLawCompatible X ∧
      Fx X.Θ X.Θi := by
  classical
  have hgK : ∀ t, ∀ f ∈ K, (FF t).g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun t f hf => by
    rw [← (FF t).hens_eq]; exact ⟨f, mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hf), rfl⟩
  have hiso : ∀ t z, ‖(FF t).g z‖ = ‖z‖ := fun t => (FF t).iso
  obtain ⟨C, ⟨hC1, hC8⟩, -⟩ := exists_of_eventuallyOnCharts_adapted hE (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C₁ hG₁)
    (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_apply_mem_localHenselization hHenselizationInProductCharts hO hV hE ha (FF t).g (hiso t) (FF t).isUniformlyNearId_toAlgEquiv (hgK t) C₁ hG₁)) ∅ (by simp)
  have hCG : C.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₁ hC1
  have hTG : X₀.Ctop.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₁ X₀.top_le
  let τ : C₁.CoordinateIndex → K := fun i => ⟨C₁.coords i, C₁.mem_of_mem_centerRing (C₁.coords_mem i)⟩
  let z : Fin n → C₁.CoordinateIndex → Ω := fun t i => ((G t).Q₂ (τ i) - (G t).Q₃ (τ i)) / ((ϖ : Ω) * C₁.logNormalizer i)
  have hz : ∀ t i, z t i ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append (G t).a' (G t).a'')) ∧ ‖z t i‖ ≤ 1 :=
    fun t i => (G t).embedding_sub_div_mem_henselizationOver C₁ i (τ i) rfl ϖ (hϖ t) hϖ0
  let CA := (X₀.mA_eq νA hνA1).choose
  let Fc : ValuationChart (normValuation Ω) K → Prop := fun D => X₀.Ctop.IsDominatedBy D ∧ C.IsDominatedBy D ∧ CA.IsDominatedBy D ∧
      (∀ l, D.IsAdaptedMonomial (νA : Ω) → ∃ (hν : νA ∈ centerSubring D) (T : _), IsHenselianLetterExtension (ℓA l) C₁ D ⟨νA, hν⟩ T) ∧
      (∀ t, ∀ f ∈ C.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a)) ∧
      (∀ t i, (FF t).g (C.x i) / C.x i ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D a)) ∧
      ∀ t i, z t i ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin D (Fin.append (G t).a' (G t).a''))
  have hFx : EventuallyOnCharts κg Fc :=
    eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy _ hTG) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isDominatedBy C hCG) (eventuallyOnCharts_and hO hE
      (eventuallyOnCharts_isDominatedBy CA (isCenterOfFiniteType_of_isDominatedBy hTG (X₀.mA_eq νA hνA1).choose_spec.1)) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C₁ hG₁ hEvA)
      (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_apply_mem_localHenselization hHenselizationInProductCharts hO hV hE ha (FF t).g (hiso t) (FF t).isUniformlyNearId_toAlgEquiv (hgK t) C hCG)
      (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_forall hO hE C₁ hG₁ fun i =>
          eventuallyOnCharts_mem_localHenselization hHenselizationInProductCharts hV hE C₁ hG₁ ha (toAlgEquiv_monomialCoords_div_mem_henselizationOver (FF t) C i).1 (toAlgEquiv_monomialCoords_div_mem_henselizationOver (FF t) C i).2)
        (eventuallyOnCharts_forall hO hE C₁ hG₁ fun t => eventuallyOnCharts_forall hO hE C₁ hG₁ fun i =>
          eventuallyOnCharts_mem_localHenselization hHenselizationInProductCharts hV hE C₁ hG₁ (G t).gauss (hz t i).1 (hz t i).2))))))
  obtain ⟨ν₂, C₂, hν₂, T₂, -, hν₂1, hC₁₂, ⟨hFx₂, hM₂⟩, hSΨ, hSν₂, h₂⟩ :=
    exists_dominating_chart_isHenselianLetterExtension hB hHE hO hV hE hF hdense Θ Θi hT.gr hT.grΘ C₁ hG₁ 0 one_pos
      (fun ν D => Fc D ∧ ∀ h : ‖(ν : Ω)‖₊ < 1, (X₀.mΘ_eq ν h).choose.IsDominatedBy D)
      (fun ν h => eventuallyOnCharts_and hO hE hFx ⟨(X₀.mΘ_eq ν h).choose, isCenterOfFiniteType_of_isDominatedBy hTG (X₀.mΘ_eq ν h).choose_spec.1, fun D hD _ => hD⟩)
      (fun _ => insert (νA : Ω) (insert (ϖ : Ω) S₂)) (by
        intro ν _ ψ hψ
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact ⟨νA.2, hνA0⟩
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact ⟨ϖ.2, hϖ0⟩
        exact hS₂ ψ hψ)
  obtain ⟨hCtop, hCC₂, hCA, hEA, h8, h9, h10⟩ := hFx₂
  have hG₂ : C₂.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₁ hC₁₂
  have hν₂0 : (ν₂ : Ω) ≠ 0 := (hSν₂.1).ne_zero
  obtain ⟨ν₃, C₃, hν₃, T₃, hlo3, hν₃1, hC₂₃, -, hS3, hSν₃, h₃⟩ :=
    exists_dominating_chart_isHenselianLetterExtension hB hHE hO hV hE hF hdense Θ Θi hT.gr hT.grΘ C₂ hG₂ ‖(ν₂ : Ω)‖₊ hν₂1 (fun _ _ => True)
      (fun _ _ => ⟨C₂, hG₂, fun _ _ => trivial⟩) (fun ν => {(ν₂ : Ω) / ν}) (by
        intro ν hν ψ hψ
        rw [Finset.mem_singleton] at hψ; subst hψ
        exact ⟨K.div_mem ν₂.2 ν.2, div_ne_zero hν₂0 hν⟩)
  have hG₃ : C₃.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₂ hC₂₃
  have hν₃0 : (ν₃ : Ω) ≠ 0 := (hSν₃.1).ne_zero
  obtain ⟨ν₄, C₄, hν₄, T₄, hlo4, hν₄1, hC₃₄, -, hS4, hSν₄, h₄⟩ :=
    exists_dominating_chart_isHenselianLetterExtension hB hHE hO hV hE hF hdense Θ Θi hT.gr hT.grΘ C₃ hG₃ ‖(ν₃ : Ω)‖₊ hν₃1 (fun _ _ => True)
      (fun _ _ => ⟨C₃, hG₃, fun _ _ => trivial⟩) (fun ν => {(ν₃ : Ω) / ν}) (by
        intro ν hν ψ hψ
        rw [Finset.mem_singleton] at hψ; subst hψ
        exact ⟨K.div_mem ν₃.2 ν.2, div_ne_zero hν₃0 hν⟩)
  have hν₄0 : (ν₄ : Ω) ≠ 0 := (hSν₄.1).ne_zero
  have hn2 : ‖(ν₂ : Ω)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hν₂0
  have hn3 : ‖(ν₃ : Ω)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hν₃0
  have hn4 : ‖(ν₄ : Ω)‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hν₄0
  set ρ : ℝ≥0 := min X₀.ρ (min (‖(ν₂ : Ω)‖₊⁻¹) (min ‖(ν₃ : Ω)‖₊⁻¹ ‖(ν₄ : Ω)‖₊⁻¹)) with hρdef
  have hρ : 1 < ρ :=
    lt_min X₀.ρ_gt (lt_min (one_lt_inv_of_lt_one hn2 hν₂1) (lt_min (one_lt_inv_of_lt_one hn3 hν₃1) (one_lt_inv_of_lt_one hn4 hν₄1)))
  have hρX : ρ ≤ X₀.ρ := min_le_left _ _
  have hρ2 : ρ ≤ ‖(ν₂ : Ω)‖₊⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ‖(ν₃ : Ω)‖₊⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ ‖(ν₄ : Ω)‖₊⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSA : C₂.IsAdaptedMonomial (νA : Ω) := hSΨ _ (Finset.mem_insert_self _ _)
  have hSϖ : C₂.IsAdaptedMonomial (ϖ : Ω) := hSΨ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hνAR : νA ∈ centerSubring C₂ := mem_centerSubring_of_mem_centerRing (mem_centerRing_of_isAdaptedMonomial hSA hνA1.le)
  have hEA' := fun l => hEA l hSA
  choose hνAl TA hTA using hEA'
  have hratio : ((ν₂ : Ω) / (ν₃ : Ω) ∈ C₃.R) ∧ ((ν₃ : Ω) / (ν₄ : Ω) ∈ C₄.R) :=
    ⟨mem_centerRing_of_isAdaptedMonomial (hS3 _ (Finset.mem_singleton_self _)) (nnnorm_div_le_one_of_lt hlo3),
      mem_centerRing_of_isAdaptedMonomial (hS4 _ (Finset.mem_singleton_self _)) (nnnorm_div_le_one_of_lt hlo4)⟩
  have HΘ := (X₀.mΘ_eq ν₂ hν₂1).choose_spec.2 C₂ (hM₂ hν₂1) hν₂ T₂ h₂
  have HA := (X₀.mA_eq νA hνA1).choose_spec.2 C₂ hCA hνAR TA hTA
  refine ⟨towerOfChartPointTower X₀ hT hθX hV hF hG₁ hgA C₂ C₃ C₄ hCtop ρ ρA hρ hρX hρAX ⟨νA, hνAR⟩ ⟨ν₂, hν₂⟩ ⟨ν₃, hν₃⟩ ⟨ν₄, hν₄⟩ hρAν
    ⟨mul_le_one_of_le_inv hn2 hρ2, mul_le_one_of_le_inv hn3 hρ3, mul_le_one_of_le_inv hn4 hρ4⟩ T₂ T₃ (T₄ true) TA h₂ h₃ (h₄ true) hTA hratio
    (fun h h₁ h₂' π hπ => ⟨fun b s hs => HΘ h h₁ h₂' π hπ b s (fun i => (hs i).trans hρX)
        (fun i => (mul_le_mul_of_nonneg_right (hs i) zero_le).trans (mul_le_one_of_le_inv hn2 hρ2)),
      fun l c hc => HA h h₁ h₂' π hπ l c (hc.trans hρAX)
        ((mul_le_mul_of_nonneg_right hc zero_le).trans hρAν)⟩),
    rfl, rfl, rfl, hT.e_pos, fun ψ hψ => hSΨ ψ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hψ)), ?_,
    hfix⟩
  intro t
  refine ⟨(G t).c, (G t).a', (G t).a'', (G t).Q₁, (G t).Q₂, (G t).Q₃, C, (G t).j', (G t).j'', (G t).jm, ϖ,
    hcR t, (G t).gauss, hC1, hCC₂, (G t).iso, (G t).apply_eq_self_of_mem, (G t).j''K, (G t).onA, (G t).Qdef, hC8 t, h8 t, h9 t,
    hSϖ.1, hϖX, (G t).exists_lt_one_norm_sub_le_of_mem_centerRing C₁, fun i f hf => ?_⟩
  have : f = τ i := Subtype.ext hf
  subst this
  exact h10 t i

end ChartTower
end Desingularization.LogResolution.PushedBall

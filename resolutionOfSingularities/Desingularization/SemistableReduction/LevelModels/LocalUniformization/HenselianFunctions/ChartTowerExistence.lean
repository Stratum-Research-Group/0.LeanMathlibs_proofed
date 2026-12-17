import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace ChartTower
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

theorem exists_chartTower_of_pushTowerOverChart (hB : IsLargeExtension k Ω) (hHE : ExistsGradedTrivialExtension k Ω) (hMemLocalHenselizationEventually : MemLocalHenselizationEventually k Ω) (hO : LocalUniformizationOneRingDirected k Ω (normValuation Ω))
    (hL : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hP1 : ExistsProductChart k Ω) (hHenselizationIsImmediate : HenselianValuations.HenselizationIsImmediateField k Ω (normValuation Ω))
    (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    (hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r ∈ K, x < ‖r‖₊ ∧ ‖r‖₊ < y)
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (hT : ThetaPushProperties k Ω p K a FF Θ Θi)
    (G : ∀ t, GroupLawData (FF t)) (X₀ : PushTowerOverChart k Ω p K a FF ℓA Θ Θi C₁) (hθX : X₀.θ < C₁.expNegEps ^ 4)
    (hcR : ∀ t i, (((G t).c i : K) : Ω) ∈ C₁.R)
    (ϖ : K) (hϖ0 : (ϖ : Ω) ≠ 0) (hϖ : ∀ t, max (G t).θ 0 ≤ ‖(ϖ : Ω)‖) (hϖX : ‖(ϖ : Ω)‖₊ ≤ X₀.θ)
    (ρA : ℝ≥0) (νA : K) (hνA0 : (νA : Ω) ≠ 0) (hνA1 : ‖(νA : Ω)‖₊ < 1) (hρAX : ρA ≤ X₀.ρ)
    (hρAν : ρA * ‖(νA : Ω)‖₊ ≤ 1)
    (hEvA : ∀ l, EventuallyOnCharts (fun D : ValuationChart (normValuation Ω) K =>
      D.IsAdaptedMonomial (νA : Ω) → ∃ (hν : νA ∈ chartSubring D) (T : _), HenselianLetterExtension (ℓA l) C₁ D ⟨νA, hν⟩ T))
    (Fx : ∀ {e' : ℕ}, EntireLetter k (restrictValuation (normValuation Ω) K) Ω e' → EntireLetter k (restrictValuation (normValuation Ω) K) Ω e' → Prop)
    (hfix : Fx Θ Θi)
    (S₂ : Finset Ω) (hS₂ : ∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) :
    ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧ ((X.νA : K) : Ω) = (νA : Ω) ∧ 1 ≤ X.e ∧ (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ HasGroupLawApproximation X ∧
      Fx X.Θ X.Θi := by
  classical
  have hgK : ∀ t, ∀ f ∈ K, (FF t).g f ∈ henselization (normValuation Ω) (adjoinParams K a) := fun t f hf => by
    rw [← (FF t).hens_eq]; exact ⟨f, (hHenselizationIsImmediate _).2.1 ((le_sup_left : K ≤ adjoinParams K a) hf), rfl⟩
  have hiso : ∀ t z, ‖(FF t).g z‖ = ‖z‖ := fun t => (FF t).iso
  obtain ⟨C, ⟨hC1, hC8⟩, -⟩ := exists_isAdaptedMonomial_of_eventuallyOnCharts hE (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isRefinedBy C₁)
    (eventuallyOnCharts_forall_fintype hO hE C₁ fun t => eventuallyOnCharts_map_mem_localHenselization hMemLocalHenselizationEventually hL hP1 hO hV hE ha (FF t).g (hiso t) (hgK t) C₁)) ∅ (by simp)
  let τ : C₁.CoordinateIndex → K := fun i => ⟨C₁.coord i, C₁.mem_field_of_mem_ring (C₁.coord_mem i)⟩
  let z : Fin n → C₁.CoordinateIndex → Ω := fun t i => ((G t).Q₂ (τ i) - (G t).Q₃ (τ i)) / ((ϖ : Ω) * C₁.logScale i)
  have hz : ∀ t i, z t i ∈ henselization (normValuation Ω) (adjoinParams K (Fin.append (G t).a' (G t).a'')) ∧ ‖z t i‖ ≤ 1 :=
    fun t i => (G t).secondMap_sub_productMap_div_mem_henselization hHenselizationIsImmediate C₁ i (τ i) rfl ϖ (hϖ t) hϖ0
  let CA := (X₀.mA_eq νA hνA1).choose
  let Fc : ValuationChart (normValuation Ω) K → Prop := fun D => X₀.Ctop.IsRefinedBy D ∧ C.IsRefinedBy D ∧ CA.IsRefinedBy D ∧
      (∀ l, D.IsAdaptedMonomial (νA : Ω) → ∃ (hν : νA ∈ chartSubring D) (T : _), HenselianLetterExtension (ℓA l) C₁ D ⟨νA, hν⟩ T) ∧
      (∀ t, ∀ f ∈ C.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing D a)) ∧
      (∀ t i, (FF t).g (C.x i) / C.x i ∈ localHenselization (normValuation Ω) (productChartRing D a)) ∧
      ∀ t i, z t i ∈ localHenselization (normValuation Ω) (productChartRing D (Fin.append (G t).a' (G t).a''))
  have hFx : EventuallyOnCharts Fc :=
    eventuallyOnCharts_and hO hE (eventuallyOnCharts_isRefinedBy _) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isRefinedBy C) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_isRefinedBy CA) (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall_fintype hO hE C₁ hEvA)
      (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall_fintype hO hE C₁ fun t => eventuallyOnCharts_map_mem_localHenselization hMemLocalHenselizationEventually hL hP1 hO hV hE ha (FF t).g (hiso t) (hgK t) C)
      (eventuallyOnCharts_and hO hE (eventuallyOnCharts_forall_fintype hO hE C₁ fun t => eventuallyOnCharts_forall_fintype hO hE C₁ fun i =>
          eventuallyOnCharts_mem_localHenselization hMemLocalHenselizationEventually hV hE C₁ ha (aut_boundaryCoord_div_mem_henselization hHenselizationIsImmediate (FF t) C i).1 (aut_boundaryCoord_div_mem_henselization hHenselizationIsImmediate (FF t) C i).2)
        (eventuallyOnCharts_forall_fintype hO hE C₁ fun t => eventuallyOnCharts_forall_fintype hO hE C₁ fun i =>
          eventuallyOnCharts_mem_localHenselization hMemLocalHenselizationEventually hV hE C₁ (G t).gauss (hz t i).1 (hz t i).2))))))
  obtain ⟨ν₂, C₂, hν₂, T₂, -, hν₂1, hC₁₂, ⟨hFx₂, hM₂⟩, hSΨ, hSν₂, h₂⟩ :=
    exists_chart_henselianLetterExtension hB hHE hO hV hE hdense Θ Θi hT.gr C₁ 0 one_pos
      (fun ν D => Fc D ∧ ∀ h : ‖(ν : Ω)‖₊ < 1, (X₀.mΘ_eq ν h).choose.IsRefinedBy D)
      (fun ν h => eventuallyOnCharts_and hO hE hFx ⟨(X₀.mΘ_eq ν h).choose, fun D hD _ => hD⟩)
      (fun _ => insert (νA : Ω) (insert (ϖ : Ω) S₂)) (by
        intro ν _ ψ hψ
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact ⟨νA.2, hνA0⟩
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · exact ⟨ϖ.2, hϖ0⟩
        exact hS₂ ψ hψ)
  obtain ⟨hCtop, hCC₂, hCA, hEA, h8, h9, h10⟩ := hFx₂
  have hν₂0 : (ν₂ : Ω) ≠ 0 := (hSν₂.1).ne_zero
  obtain ⟨ν₃, C₃, hν₃, T₃, hlo3, hν₃1, hC₂₃, -, hS3, hSν₃, h₃⟩ :=
    exists_chart_henselianLetterExtension hB hHE hO hV hE hdense Θ Θi hT.gr C₂ ‖(ν₂ : Ω)‖₊ hν₂1 (fun _ _ => True)
      (fun _ _ => ⟨C₂, fun _ _ => trivial⟩) (fun ν => {(ν₂ : Ω) / ν}) (by
        intro ν hν ψ hψ
        rw [Finset.mem_singleton] at hψ; subst hψ
        exact ⟨K.div_mem ν₂.2 ν.2, div_ne_zero hν₂0 hν⟩)
  have hν₃0 : (ν₃ : Ω) ≠ 0 := (hSν₃.1).ne_zero
  obtain ⟨ν₄, C₄, hν₄, T₄, hlo4, hν₄1, hC₃₄, -, hS4, hSν₄, h₄⟩ :=
    exists_chart_henselianLetterExtension hB hHE hO hV hE hdense Θ Θi hT.gr C₃ ‖(ν₃ : Ω)‖₊ hν₃1 (fun _ _ => True)
      (fun _ _ => ⟨C₃, fun _ _ => trivial⟩) (fun ν => {(ν₃ : Ω) / ν}) (by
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
  have hνAR : νA ∈ chartSubring C₂ := mem_chartSubring (mem_ring_of_isAdaptedMonomial hSA hνA1.le)
  have hEA' := fun l => hEA l hSA
  choose hνAl TA hTA using hEA'
  have hratio : ((ν₂ : Ω) / (ν₃ : Ω) ∈ C₃.R) ∧ ((ν₃ : Ω) / (ν₄ : Ω) ∈ C₄.R) :=
    ⟨mem_ring_of_isAdaptedMonomial (hS3 _ (Finset.mem_singleton_self _)) (nnnorm_div_le_one_of_lt hlo3),
      mem_ring_of_isAdaptedMonomial (hS4 _ (Finset.mem_singleton_self _)) (nnnorm_div_le_one_of_lt hlo4)⟩
  have HΘ := (X₀.mΘ_eq ν₂ hν₂1).choose_spec.2 C₂ (hM₂ hν₂1) hν₂ T₂ h₂
  have HA := (X₀.mA_eq νA hνA1).choose_spec.2 C₂ hCA hνAR TA hTA
  refine ⟨towerOfChartExtensions X₀ hT hθX C₂ C₃ C₄ hCtop ρ ρA hρ hρX hρAX ⟨νA, hνAR⟩ ⟨ν₂, hν₂⟩ ⟨ν₃, hν₃⟩ ⟨ν₄, hν₄⟩ hρAν
    ⟨mul_le_one_of_le_inv hn2 hρ2, mul_le_one_of_le_inv hn3 hρ3, mul_le_one_of_le_inv hn4 hρ4⟩ T₂ T₃ (T₄ true) TA h₂ h₃ (h₄ true) hTA hratio
    (fun h h₁ h₂' π hπ => ⟨fun b s hs => HΘ h h₁ h₂' π hπ b s (fun i => (hs i).trans hρX)
        (fun i => (mul_le_mul_of_nonneg_right (hs i) zero_le).trans (mul_le_one_of_le_inv hn2 hρ2)),
      fun l c hc => HA h h₁ h₂' π hπ l c (hc.trans hρAX)
        ((mul_le_mul_of_nonneg_right hc zero_le).trans hρAν)⟩),
    rfl, rfl, rfl, hT.e_pos, fun ψ hψ => hSΨ ψ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hψ)), ?_,
    hfix⟩
  intro t
  refine ⟨(G t).c, (G t).a', (G t).a'', (G t).Q₁, (G t).Q₂, (G t).Q₃, C, (G t).j', (G t).j'', (G t).jm, ϖ,
    hcR t, (G t).gauss, hC1, hCC₂, (G t).iso, (G t).firstAut_productAut_apply_base_eq, (G t).j''K, (G t).onA, (G t).Qdef, hC8 t, h8 t, h9 t,
    hSϖ.1, hϖX, fun f hf => (G t).norm_secondMap_sub_productMap_lt_one f (norm_le_one_of_mem_ring C₁ hf), fun i f hf => ?_⟩
  have : f = τ i := Subtype.ext hf
  subst this
  exact h10 t i

end ChartTower
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

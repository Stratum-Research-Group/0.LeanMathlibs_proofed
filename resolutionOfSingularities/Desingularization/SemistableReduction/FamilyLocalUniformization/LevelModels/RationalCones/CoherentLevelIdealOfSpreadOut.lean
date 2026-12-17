import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.ChartGeneratingLevelIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.ChartStrataGeneralization
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem existsChartGeneratingLevelIdeal_of_spreadOutExistsAtLevel (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) (hSN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartStrataGeneralize.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartGeneratingLevelIdeal.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s R hRV hRv
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  have hP := s.lev R hRV hRv
  obtain ⟨C, he₂, hy₂, hW₂, ht₂⟩ := (hS.2.1 i).2 R hRV hRv
  obtain ⟨τ₂, hτ₂⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow (L₂ i).toDiscretelyValuedSubfield C.t ht₂
  have he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl := fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (he₂ a)
  have hy : ∀ a, C.y a ∈ Set.range (L i).incl := fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (hy₂ a)
  have hW : ∀ a, C.W a ∈ Set.range (L i).incl := fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (hW₂ a)
  choose ys hys using hy
  choose Ws hWs using hW
  have hϖ : (L i).ϖ ^ c = (L₂ i).ϖ := by
    have := hRam.2.2.1; rw [← hRam.2.1 i, ← hL2 i] at this; exact this
  have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
    rw [hτ₂ s a]
    show g.vE (L₂ i).ϖ ^ τ₂ s a = _
    rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p (L i) R (hF i) hRv hP C he ys hys Ws hWs _ hτ
  obtain ⟨E, hcc⟩ := hCC p kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  obtain ⟨F, hFsub, hFgen⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_finset_sub_mem_dualConeMonoid_of_mem_idealExponents E (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_single_last_mem_idealExponents E hcc.1 (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
  obtain ⟨f₀, hf₀F, hf₀⟩ := hFgen _ hN
  have hQ : ∀ a, a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.dualConeMonoid E c (Vc (cellAt i R)) ↔ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a) :=
    fun a => (hcc.2.2 (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a)).symm.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c a).symm
  have hGLi : ∀ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel (L i) R' := fun R' hR' hv => by
    obtain ⟨C₁, h1, h2, h3, h4⟩ := (hS.2.1 i).2 R' hR' hv
    exact ⟨C₁, fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (h1 a), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (h2 a),
      fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le (hRam.1 i) (h3 a),
      fun s a => (show ((L₂ i).E, (L₂ i).incl.fieldRange) ≤ ((L i).E, (L i).incl.fieldRange) from hRam.1 i).1 (h4 s a)⟩
  obtain ⟨A₀, hA₀, hRA₀, hA₀X, hstr⟩ := hSN p kk g (K i) (L i) (V i) s R (hF i) (hV i) (hG i)
    (fun R' hR' hv => ⟨hGLi R' hR' hv, (hS.2.2.1 i R' hR' hv).2.1⟩) hRV hRv
  have hpA₀ : (L i).formUniformizer ∈ A₀ := hB.mem_local.2 fun S hS' => s.pin S (hA₀X hS')
  obtain ⟨s₀, hs₀A, hs₀U, a₀, hLC⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p (L i).formField (L i).uniformizerIdeal A₀ ((L i).comapSubalgebra R) hA₀ hRA₀
    ⟨{(L i).formUniformizer}, Set.finite_singleton _, Set.singleton_subset_iff.2 hpA₀, fun _ _ => rfl⟩ C'
  obtain ⟨hA, hspec⟩ := hB.away_chart hA₀ hs₀A hs₀U.2.1
  have hLC' : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (L i).uniformizerIdeal (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ s₀) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a)) ys Ws a₀ := hLC
  refine ⟨_, {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f}, hA, by rw [hspec]; exact ⟨hRA₀, hs₀U⟩,
    ⟨?_, fun S' hS' => ?_⟩, _, ⟨f₀, hf₀F, rfl⟩, Units.ne_zero _⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.laurentMonomial_mem hLC' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_of_mem_idealExponents hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf))
  · have hS'A₀ : S' ∈ Desingularization.LogRegularModels.spec A₀ := by rw [hspec] at hS'; exact hS'.1
    by_cases hv : (L i).formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S'
    · obtain ⟨R₁, hR₁V, hR₁v, rfl⟩ := s.vert S' (hA₀X hS'A₀) hv
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_comapSubalgebra_of_isVertical (L i) _ s.lev hR₁V hR₁v]
      have hP₁ := s.lev R₁ hR₁V hR₁v
      have hGL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel (L i) R₁ := hGLi R₁ hR₁V hR₁v
      obtain ⟨η, -, -, hunη, -, hdn, -⟩ := hSD p kk g (K i) (L i) R₁ (hF i) hR₁v hP₁ hGL fun L' hL' =>
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem (hSp kk g (K i) L' (V i) (hV i)
          (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono (hRam.1 i) (hS.2.1 i).1))).some.var
          ((hSp kk g (K i) L' (V i) (hV i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono (hRam.1 i) (hS.2.1 i).1))).some.sub R₁ hR₁V)
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSet_monomialWeightIdeal_eq_spanIn_of_isVertical p hS hO hk i hϖ hRV hRv hR₁V hR₁v hP₁ (hstr R₁ hR₁V hR₁v hS'A₀) C he₂ he τ₂ hτ₂ E hcc hLC' hS'
        (fun m hm hu => (hunη m hm).1 (hdn ▸ hu)) F hFsub hFgen
    · have hne : ¬ ∃ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧ S' = (L i).comapSubalgebra R' := by
        rintro ⟨R', -, hRv', rfl⟩; exact hv (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_of_isVertical (L i) hRv')
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_eq_self_of_not_exists (L i) _ hne]
      have hpS : (L i).formUniformizer ∈ S' := s.pin S' (hA₀X hS'A₀)
      have hUS : Desingularization.LogRegularModels.IsUnitIn S' (L i).formUniformizer := by by_contra hn; exact hv ⟨hpS, hn⟩
      have hmem : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) b ∈ S' :=
        fun b hb => Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals.laurentMonomial_mem_of_mem hLC' hS' hb
      have hd := (hQ _).1 hf₀
      have hf₀Q := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_of_mem_idealExponents hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf₀F)
      have hprod : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f₀ *
          Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) (N • (Pi.single (Fin.last C.r) (1 : ℤ)) - f₀) = (L i).formUniformizer ^ N := by
        rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add, add_sub_cancel]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last (L i) C.e he N
      have hU0 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_left_of_mul (hmem _ hf₀Q) (hmem _ hd) (hprod ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_pow_of_isUnitIn_of_field hUS N)
      have hXS : {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates (L i) C.e he) f} ⊆ (S' : Set (L i).formField) := by
        rintro _ ⟨f, hf, rfl⟩
        exact hmem f (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_of_mem_idealExponents hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf))
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_eq_of_isUnitIn_mem S' hXS ⟨f₀, hf₀F, rfl⟩ hU0).symm

theorem existsCoherentLevelIdeal_of_existsChartStrataGeneralize (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) (hSN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartStrataGeneralize.{u}) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentLevelIdeal.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCoherentLevelIdeal_of_existsChartGeneratingLevelIdeal hCC (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsChartGeneratingLevelIdeal_of_spreadOutExistsAtLevel hSp hCC hSD hSN)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

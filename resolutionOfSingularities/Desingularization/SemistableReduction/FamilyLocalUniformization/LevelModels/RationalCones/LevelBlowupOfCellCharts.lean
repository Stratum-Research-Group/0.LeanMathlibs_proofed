import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupSemistable
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.FullDimensionalCells
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogChartProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FaithfullyFlatOverForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk]

def ExistsCellChartAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev →
      ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∀ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i) R))
        (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (τ₂ : Fin C.m → Fin C.r → ℤ),
        (∀ a, C.y a ∈ Set.range (L₂ i).incl) → (∀ a, C.W a ∈ Set.range (L₂ i).incl) →
        (∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a) →
        ∃ E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ),
          Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E

theorem isTriangulationIdeal_unique {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
    {n : ℕ} {r : Fin n → ℕ} {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {c k : ℕ} {cellAt : Subalgebra g.vE.integer K → Fin n} {ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)}
    {𝔨 𝔨' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal V L₂ L T ω c k cellAt ev 𝔨) (h' : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal V L₂ L T ω c k cellAt ev 𝔨') :
    ∀ R ∈ V, 𝔨 R = 𝔨' R := by
  intro R hR
  by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
  · rw [(h R hR).2 hv, (h' R hR).2 hv]
  · rw [(h R hR).1 hv, (h' R hR).1 hv]
end

def ExistsCellChart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChartAt g

theorem levelBlowupSemistable_of_monomialIdealCoherent (hIC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialIdealCoherent.{u}) (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelBlowupSemistable.{u} := by
  intro p _ kk _ _ _ g hR h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  classical
  have huniq := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isTriangulationIdeal_unique (hI i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isTriangulationIdeal_monomialWeightIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i))
  refine ⟨?_, fun s 𝔍 h𝔍 hD S' hS' hv => ?_⟩
  · intro A hA hAL hAV
    obtain ⟨S, hSf, hSA, hgen⟩ := (hIC p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i).2
      A hA hAL hAV
    exact ⟨S, hSf, hSA, fun R hRA => by rw [huniq R (hAV hRA)]; exact hgen R hRA⟩
  · have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
    have hN := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizedBlowupBasicProperties kk p
    have hS'pt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S' := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem (hN.var s.var h𝔍).1 hS'
    refine ⟨hS'pt, ?_⟩
    have hS'' := hS'
    obtain ⟨S, hS𝒳, j, -, -, A, -, -, hdom⟩ := hS''
    have hpS : (L i).formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S :=
      ⟨s.pin S hS𝒳, fun hu => hv.2 ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩⟩
    obtain ⟨R, hRV, hRv, rfl⟩ := s.vert S hS𝒳 hpS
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
    have hT := hO.2.1 (cellAt i R)
    have hω := hO.2.2.1 (cellAt i R)
    have hFull := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.isFullDimensional_of_isStrataComplex hS (cellAt i R)
    have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ((L i).comapSubalgebra R) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem s.var hS𝒳
    have hdn := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSet_eq_spanIn_idealExponents (Desingularization.SemistableReduction.LevelSubrings.faithfullyFlatOverForm_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm) (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ
      (fun f₀ hf₀ => Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p (L i).formField (L i).uniformizerIdeal ((L i).comapSubalgebra R) hpt C' f₀ hf₀)
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      (fun m hm m' hm' => ((hS.2.2.2.2.2.1 i R hRV hRv).1 m hm m' hm').2) (𝔨 i R) ((hI i R hRV).2 hRv)
    have hJR : 𝔍 ((L i).comapSubalgebra R) = Desingularization.LogRegularModels.spanIn ((L i).comapSubalgebra R)
        {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a} := ((hD.1 R hRV).2).trans hdn
    have hQeq : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.dualConeMonoid E c (Vc (cellAt i R)) = C'.Q := by
      ext a
      exact ((hcc.2.2 (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a)).symm.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c a).symm)
    have hone : (L i).formUniformizer = 1 * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (Pi.single (Fin.last C.r) 1) := by
      have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last (L i) C.e he 1
      rw [one_smul, pow_one] at h1
      rw [one_mul]; exact h1.symm
    exact Desingularization.SemistableReduction.LevelSubrings.isSemistableAt_normalizedBlowup_of_logCoordinates hB hN (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p) (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p) (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartSaturatedExtension kk p)
      (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.unitMonomialExponentMemUnitFaceGroup kk p) s.var h𝔍 (L i).formUniformizer hS𝒳 hpt C' (Pi.single (Fin.last C.r) 1) 1
      ⟨((L i).comapSubalgebra R).one_mem, one_ne_zero, by rw [inv_one]; exact ((L i).comapSubalgebra R).one_mem⟩ hone
      (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k) (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exponentsAttainingOnMaximalCone E c (T (cellAt i R)) (ω (cellAt i R)) k) (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exponentsAttainingOnMaximalCone_subset_idealExponents _ _ _ _ _) hJR
      (hQeq ▸ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_nsmul_sub_mem_dualConeMonoid_of_mem_idealExponents E hcc.1 hT hFull hO.1 hω k) (hQeq ▸ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_addEquiv_nonneg_of_mem_exponentsAttaining E hcc.1 hT hFull hO.1 hω k) S' hS' hS'pt hdom.1

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

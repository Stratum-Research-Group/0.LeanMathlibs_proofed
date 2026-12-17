import Desingularization.SemistableReduction.StableCharts.ProductChartRingComparison
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem mem_productChartRing_of_mem_sup_adjoin (X : ChartTowerData p K a FF ℓA) {z : Ω} (hz : z ∈ X.C₂.R ⊔ Algebra.adjoin k (range a)) : z ∈ productChartRing X.C₂ a :=
  ⟨z, hz, 1, Subalgebra.one_mem _, by simp, by simp⟩

theorem eq_on_productChartRing_of_isPointOfHenselization (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = restrictQ Y f) (hQa_a : ∀ i, Qa ⟨a i, mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleInto le_sup_left mem_adjoinTuple q) = eval₂ (restrictQ Y : K →+* Ω) a q)
    (S : Subalgebra k Ω) (hRS : ∀ z ∈ productChartRing X.C₂ a, z ∈ S) (π' : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π') :
    ∀ z (hz : z ∈ productChartRing X.C₂ a), π' ⟨z, hRS z hz⟩ = Qa ⟨z, productChartRing_le_adjoinTuple X hz⟩ := by
  let E' : Subalgebra k Ω :=
    { carrier := {z | ∃ (h1 : z ∈ S) (h2 : z ∈ adjoinTuple K a), π' ⟨z, h1⟩ = Qa ⟨z, h2⟩}
      mul_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.mul_mem h1 h1', (adjoinTuple K a).mul_mem h2 h2', ?_⟩
        show π' (⟨x, h1⟩ * ⟨y, h1'⟩) = Qa (⟨x, h2⟩ * ⟨y, h2'⟩)
        rw [map_mul, map_mul, e, e']
      add_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.add_mem h1 h1', (adjoinTuple K a).add_mem h2 h2', ?_⟩
        show π' (⟨x, h1⟩ + ⟨y, h1'⟩) = Qa (⟨x, h2⟩ + ⟨y, h2'⟩)
        rw [map_add, map_add, e, e']
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, (adjoinTuple K a).algebraMap_mem c, ?_⟩
        show π' (algebraMap k S c) = Qa (algebraMap k (adjoinTuple K a) c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have hC2 : X.C₂.R ≤ E' := fun z hz => by
    have zK := mem_of_mem_localRing X.C₂ hz
    have hzB : z ∈ X.C₂.R ⊔ Algebra.adjoin k (range a) := (le_sup_left : X.C₂.R ≤ _) hz
    refine ⟨hRS z (mem_productChartRing_of_mem_sup_adjoin X hzB), secondChart_sup_adjoin_le_adjoinTuple X hzB, ?_⟩
    rw [hπ.2.1 (IntermediateField.inclusion le_sup_left ⟨z, zK⟩) _ hz rfl]
    have : (⟨z, secondChart_sup_adjoin_le_adjoinTuple X hzB⟩ : adjoinTuple K a) = IntermediateField.inclusion le_sup_left ⟨z, zK⟩ := rfl
    rw [this, hQK]; rfl
  have hA : Algebra.adjoin k (range a) ≤ E' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hzB : a i ∈ X.C₂.R ⊔ Algebra.adjoin k (range a) :=
      (le_sup_right : Algebra.adjoin k (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
    refine ⟨hRS _ (mem_productChartRing_of_mem_sup_adjoin X hzB), mem_adjoinTuple i, ?_⟩
    rw [hπ.2.2 i _ rfl, hQa_a]
  have hB : X.C₂.R ⊔ Algebra.adjoin k (range a) ≤ E' := sup_le hC2 hA
  intro z hz
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz
  obtain ⟨hgS, hgA, eg⟩ := hB hg
  obtain ⟨hhS, hhA, eh⟩ := hB hh
  have hQh : Qa ⟨h, hhA⟩ ≠ 0 := by
    intro h0
    have := (norm_extension_restrictQ_of_mem_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh).2.2 (norm_eq_one_of_normValuation_eq_one h1)
    rw [h0, norm_zero] at this; exact zero_ne_one this
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have e1 : (⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ :=
    Subtype.ext (by simp [div_mul_cancel₀ _ hh0])
  have e2 : (⟨g / h, productChartRing_le_adjoinTuple X ⟨g, hg, h, hh, h1, rfl⟩⟩ : adjoinTuple K a) = ⟨g, hgA⟩ / ⟨h, hhA⟩ := Subtype.ext (by simp)
  have e3 := congrArg π' e1
  rw [map_mul, eg, eh] at e3
  rw [e2, map_div₀, ← e3, mul_div_cancel_right₀ _ hQh]

theorem existsUniquePoint_of_isGaussTuple (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : ExistsUniquePoint Y := by
  intro S hS
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ N a hga
  have hRS : ∀ z ∈ productChartRing X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem hz
  have hS' : (S : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH (adjoinTuple K a) C' S hle hS'
  obtain ⟨Qa, hQK, hQa_a, hQa⟩ := exists_extension_restrictQ_to_adjoinTuple Y hg1 hga
  have hC'Ra : C'.R ≤ productChartRing X.C₂ a := hC'R.le
  let π₀ : C'.R →ₐ[k] Ω := (Qa.comp (Subalgebra.inclusion (productChartRing_le_adjoinTuple X))).comp (Subalgebra.inclusion hC'Ra)
  have hpt0 : IsCentredPoint C'.R ![] π₀ :=
    ⟨fun f => (isCentredPoint_extension_restrictQ_productChartRing Y hY hg1 hga Qa hQa).1 (Subalgebra.inclusion hC'Ra f), fun i => Fin.elim0 i⟩
  obtain ⟨π, ⟨hπpt, hπc⟩, huniq⟩ := hex π₀ hpt0
  have hval : ∀ (f' : S) (hf : (f' : Ω) ∈ productChartRing X.C₂ a), π f' = Qa ⟨f', productChartRing_le_adjoinTuple X hf⟩ := by
    intro f' hf
    have hf' : (f' : Ω) ∈ C'.R := by rw [hC'R]; exact hf
    have h2 : π (Subalgebra.inclusion hle ⟨f', hf'⟩) = π₀ ⟨f', hf'⟩ := by rw [← AlgHom.comp_apply, hπc]
    rw [show Subalgebra.inclusion hle ⟨f', hf'⟩ = f' from Subtype.ext rfl] at h2
    rw [h2]; rfl
  have hC2Ra : ∀ z ∈ X.C₂.R, z ∈ productChartRing X.C₂ a := fun z hz => mem_productChartRing_of_mem_sup_adjoin X ((le_sup_left : X.C₂.R ≤ _) hz)
  have hK : ∀ z (hz : z ∈ X.C₂.R) (f' : S) (e : (f' : Ω) = z),
      π f' = restrictQ Y ⟨z, mem_of_mem_localRing X.C₂ hz⟩ := by
    intro z hz f' e
    rw [hval f' (e ▸ hC2Ra z hz), ← hQK]
    congr 1; exact Subtype.ext e
  have hptq : IsPointOfHenselization Y S π := by
    refine ⟨⟨hπpt.1, fun i f hf => ?_⟩, fun f f' hf hff' => ?_, fun i f' hf' => ?_⟩
    · have hxR := (X.C₂.x_mem i).1
      rw [hK _ hxR f hf, norm_restrictQ_monomialCoordinates Y hY i _ rfl]
    · rw [hK _ hf f' hff'.symm]
      show Y.Q _ = Y.Q f
      congr 1
    · have ha : (f' : Ω) ∈ productChartRing X.C₂ a := by
        rw [hf']; exact mem_productChartRing_of_mem_sup_adjoin X ((le_sup_right : Algebra.adjoin k (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hval f' ha, ← hQa_a i]
      congr 1; exact Subtype.ext hf'
  refine ⟨⟨π, hptq⟩, fun π₁ π₂ h₁ h₂ => ?_⟩
  have hc : ∀ π', IsPointOfHenselization Y S π' → π'.comp (Subalgebra.inclusion hle) = π₀ := fun π' h' => by
    ext f
    have hf : (f : Ω) ∈ productChartRing X.C₂ a := by rw [← hC'R]; exact f.2
    exact eq_on_productChartRing_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π' h' f hf
  have p1 := huniq π₁ ⟨⟨h₁.1.1, fun i => Fin.elim0 i⟩, hc π₁ h₁⟩
  have p2 := huniq π₂ ⟨⟨h₂.1.1, fun i => Fin.elim0 i⟩, hc π₂ h₂⟩
  rw [p1, p2]

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward

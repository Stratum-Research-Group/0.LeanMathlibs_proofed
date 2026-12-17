import Desingularization.SemistableReduction.StableCharts.MapMemSupAdjoin
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem exists_isometric_algEquiv_extending_pointComposeFamily (hBig : LargeField k Ω) (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω) (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (hKfin : Algebra.trdeg k K < Cardinal.aleph0) (hIso : IsIsometricOnAdjoin Y) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = restrictQ Y f) (hQa_a : ∀ i, Qa ⟨a i, mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleInto le_sup_left mem_adjoinTuple q) = eval₂ (restrictQ Y : K →+* Ω) a q)
    (hG2 : IsGaussTuple (normValuation Ω) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru])) :
    ∃ (σ₁ : adjoinTuple K a →ₐ[k] Ω) (g₁ : Ω ≃ₐ[k] Ω), (∀ z : chartAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_chartAdjoin X z z.2⟩ = pointComposeFamily X t S hS π z) ∧
      (∀ z, ‖g₁ z‖ = ‖z‖) ∧ (∀ x, g₁ (Qa x) = σ₁ x) ∧ (∀ i, g₁ (Y.c i) = Y.c i) ∧ g₁ Y.u = Y.u := by
  obtain ⟨σ₁, hσR, hσn⟩ := exists_algHom_extending_pointComposeFamily Y hIso t S hS π hπ Qa hQa
  let g0 : adjoinTuple K a →ₐ[k] Qa.fieldRange :=
    { toFun := fun x => ⟨Qa x, x, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      commutes' := fun c => by ext; simp }
  have hg0 : Function.Bijective g0 := by
    refine ⟨fun x y h => (Qa : adjoinTuple K a →+* Ω).injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let e : adjoinTuple K a ≃ₐ[k] Qa.fieldRange := AlgEquiv.ofBijective g0 hg0
  have he : ∀ x, ((e x : Qa.fieldRange) : Ω) = Qa x := fun _ => rfl
  let φ₁ : Qa.fieldRange →ₐ[k] Ω := σ₁.comp e.symm.toAlgHom
  have hφv : ∀ x, φ₁ (e x) = σ₁ x := fun x => by
    show σ₁ (e.symm (e x)) = σ₁ x; rw [e.symm_apply_apply]
  have hφ : ∀ y, ‖φ₁ y‖ = ‖(y : Ω)‖ := fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hφv, hσn, he]
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ N a hga
  have hRS : ∀ z ∈ productChartRing X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem hz
  have hS' : (S : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨Qa', hQK', hQa_a', hQa'⟩ := exists_extension_restrictQ_to_adjoinTuple Y hg1 hga
  let E := Qa.fieldRange.toSubfield.topologicalClosure
  have hEc : IsClosed (E : Set Ω) := Subfield.isClosed_topologicalClosure _
  have hπE : ∀ z, π z ∈ E := by
    refine isCentredPoint_apply_mem_of_isClosed hLH C' S hle hS' π ⟨hπ.1.1, fun i => Fin.elim0 i⟩ E hEc fun f => ?_
    have hf : (f : Ω) ∈ productChartRing X.C₂ a := by rw [← hC'R]; exact f.2
    have h1 := eq_on_productChartRing_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f hf
    have e1 : Subalgebra.inclusion hle f = ⟨f, hRS f hf⟩ := rfl
    rw [e1, h1]
    exact Subfield.le_topologicalClosure _ ⟨_, rfl⟩
  have hσE : ∀ x, σ₁ x ∈ E := by
    intro x
    obtain ⟨y, hy, z, hz, -, hx⟩ := exists_eq_div_of_mem_adjoinTuple X x x.2
    have ex : x = (⟨y, mem_adjoinTuple_of_mem_chartAdjoin X y hy⟩ : adjoinTuple K a) / ⟨z, mem_adjoinTuple_of_mem_chartAdjoin X z hz⟩ := Subtype.ext (by rw [hx]; rfl)
    rw [ex, map_div₀, hσR ⟨y, hy⟩, hσR ⟨z, hz⟩, pointComposeFamily_apply, pointComposeFamily_apply]
    exact E.div_mem (hπE _) (hπE _)
  have hG2' : IsGaussTuple (normValuation Ω) φ₁ (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    have hd := isGaussTuple_of_dense (E := φ₁.fieldRange) hG2 fun z hz ε hε => by
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hφv]
      obtain ⟨c, hc, hdc⟩ := Metric.mem_closure_iff.1 (hσE x) ε hε
      exact ⟨c, hc, by rwa [dist_eq_norm] at hdc⟩
    exact isGaussTuple_of_map_mem (fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩) hd
  let b₂ : Fin (X.e + 1) → Ω := Fin.append Y.c ![Y.u]
  have hb₂ : ∀ i, b₂ i ∈ Qa.fieldRange ⊔ adjoin k (range b₂) := fun i =>
    (le_sup_right : adjoin k (range b₂) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hr : ∀ i, (0 : ℝ≥0) < Fin.append (1 : Fin X.e → ℝ≥0) ![Y.ru] i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp [Y.ru_pos]
  obtain ⟨ψ, hψL, hψb, hψn⟩ := exists_isometric_extension_of_isGaussTuple le_sup_left hb₂ le_rfl hr hG2 hφ hG2'
  have hfin : Algebra.trdeg k (Qa.fieldRange ⊔ adjoin k (range b₂) : IntermediateField k Ω) < Cardinal.aleph0 := by
    refine trdeg_sup_adjoin_range_finite _ ?_ b₂
    rw [JacobianBound.trdeg_fieldRange]; exact trdeg_sup_adjoin_range_finite K hKfin a
  obtain ⟨g₁, hg₁n, hg₁ψ⟩ := hBig.ext _ hfin ψ hψn
  refine ⟨σ₁, g₁, hσR, hg₁n, fun x => ?_, fun i => ?_, ?_⟩
  · have := hg₁ψ (IntermediateField.inclusion le_sup_left (e x))
    rw [hψL, hφv] at this
    exact this
  · have := hg₁ψ ⟨b₂ (Fin.castAdd 1 i), hb₂ _⟩
    rw [hψb] at this
    simpa [b₂] using this
  · have := hg₁ψ ⟨b₂ (Fin.natAdd X.e 0), hb₂ _⟩
    rw [hψb] at this
    simpa [b₂] using this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward

import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorSpectrumFiniteSeparable
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RelativeAlgebraicClosureTower
open Polynomial IntermediateField
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TypeTwoPoints
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension Desingularization.NonarchimedeanAnalysis.DiscSeminorms

variable {p : ℕ}

theorem isConnectedSpectrumTypeTwo (hO : RestrictionOpenOfSeparable.{u}) (h1 : UniquePointOverMax.{u} p) : ConnectedSpectrumSimpleExtension.IsConnectedSpectrumTypeTwo.{u} p := by
  intro C S _ _ _ _ _ T s hC hsph hTc hT1 hs
  classical
  have := hC.ac
  obtain ⟨S', _, _, _, _, g, hg⟩ := exists_ambient_algClosed_valuedField S
  letI : Algebra C S' := (g.comp (algebraMap C S)).toAlgebra
  have hns : ∀ (c : C) (x : S'), ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
    intro c x
    rw [Algebra.smul_def, norm_mul]
    exact le_of_eq (by rw [show algebraMap C S' c = g (algebraMap C S c) from rfl, hg,
      norm_algebraMap'])
  letI : NormedAlgebra C S' := { norm_smul_le := hns }
  let φ : S →ₐ[C] S' := { g with commutes' := fun c => rfl }
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := hg
  set T' := φ T with hT'
  set B₀ : IntermediateField C S' := adjoin C {T'} with hB₀
  set B : IntermediateField C S' := intermediateFieldClosure C B₀ with hB
  letI := normedAlgebraIntermediateField B
  set K : IntermediateField B S' := adjoin B (φ '' (s : Set S)) with hK
  letI := normedAlgebraOfIntermediateFieldTower B K
  haveI : CompleteSpace B := (isClosed_closure (s := (B₀ : Set S'))).completeSpace_coe
  have hmap : ∀ z ∈ adjoin C {T}, φ z ∈ B₀ := by
    intro z hz
    have : φ z ∈ (adjoin C {T}).map φ := ⟨z, hz, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at this
  have hsep : ∀ x ∈ φ '' (s : Set S), IsSeparable B x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨P, hP, hPy, hPc⟩ := hs y hy
    refine isSeparable_of_isRoot_separable_of_coeff_mem B (P.map g) hP.map ?_ fun i => ?_
    · show (P.map g).eval (g y) = 0
      rw [eval_map, eval₂_hom, hPy, map_zero]
    · rw [coeff_map]
      exact le_intermediateFieldClosure B₀ (hmap _ (hPc i))
  haveI : FiniteDimensional B K :=
    finiteDimensional_adjoin fun x hx => (hsep x hx).isIntegral
  haveI : Algebra.IsSeparable B K :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := B) (E := S')).2 hsep
  let ι : B₀ →ₐ[C] B := IntermediateField.inclusion (le_intermediateFieldClosure B₀)
  have hd : DenseRange ι := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hy : (y : S') ∈ closure (B₀ : Set S') := y.2
    obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.1 hy ε hε
    exact ⟨ι ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hdz⟩
  let a : B₀ := ⟨T', mem_adjoin_simple_self C T'⟩
  have hN : ∀ n : B₀, ∃ P Q : C[X], n = aeval a P / aeval a Q := by
    intro n
    obtain ⟨P, Q, h⟩ := (mem_adjoin_simple_iff C (n : S')).mp n.2
    refine ⟨P, Q, Subtype.ext ?_⟩
    have e1 : B₀.val (aeval a P / aeval a Q) = aeval T' P / aeval T' Q := by
      rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]; rfl
    exact h.trans e1.symm
  have hsubc : ∀ c : C, ‖a - algebraMap C B₀ c‖ = ‖T - algebraMap C S c‖ := by
    intro c
    rw [← hφ, map_sub, AlgHom.commutes]
    rfl
  have hρ : ∀ c : C, 1 ≤ ‖a - algebraMap C B₀ c‖ := fun c => (hsubc c).symm ▸ hTc c
  have ha1 : ‖a‖ = 1 := by
    show ‖φ T‖ = 1
    rw [hφ, hT1]
  have ha : Transcendental C a := by
    intro halg
    have h1' : IsAlgebraic C T' := halg.algHom B₀.val
    haveI : Algebra.IsAlgebraic C (adjoin C {T'}) := isAlgebraic_adjoin_simple h1'.isIntegral
    have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic (adjoin C {T'})
    have hmem : T' ∈ (⊥ : IntermediateField C S') := hbot ▸ mem_adjoin_simple_self C T'
    obtain ⟨c, hc⟩ := mem_bot.mp hmem
    have := hρ c
    have e : a - algebraMap C B₀ c = 0 := Subtype.ext (by
      show T' - algebraMap C S' c = 0
      rw [hc, sub_self])
    rw [e, norm_zero] at this
    norm_num at this
  have hconn : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C K N') := fun N' _ _ _ =>
    isConnected_tensorSpectrum_of_finite_separable hO h1 hC hsph ι (fun _ => rfl) hd a hN ha hρ ha1
  have hle : ∀ x ∈ (adjoin C (insert T (s : Set S))).map φ, x ∈ K := by
    intro x hx
    rw [adjoin_map, Set.image_insert_eq] at hx
    have hsub : adjoin C (insert T' (φ '' (s : Set S))) ≤ K.restrictScalars C := by
      rw [adjoin_le_iff]
      rintro _ (rfl | hy)
      · exact K.algebraMap_mem ⟨T', le_intermediateFieldClosure B₀ (mem_adjoin_simple_self C T')⟩
      · exact subset_adjoin B _ hy
    exact hsub hx
  let ψ := (inclusionOfMem B _ K hle).comp (equivMap (adjoin C (insert T (s : Set S))) φ).toAlgHom
  exact isConnected_tensorSpectrum_of_isometry amalgamationProperty ψ (fun x => hφ x) hconn

end Desingularization.SemistableReduction.AlgClosedValuedFields.TypeTwoPoints

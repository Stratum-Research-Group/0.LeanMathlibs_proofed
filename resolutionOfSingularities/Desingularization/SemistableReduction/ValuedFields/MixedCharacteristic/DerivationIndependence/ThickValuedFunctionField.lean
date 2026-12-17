import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ValuedFunctionFields
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDerivationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.PerfectFieldSeparable
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem trdeg_residueField_le_trdeg : ExistsValuedFunctionFieldOverGround.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H θ
  classical
  have hG := TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) (w := w) H.ground
  have e : (restrict (tiltFieldValuation p w) (extensionField k τb θ)).comap (algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (extensionField k τb θ)) =
      PositiveCharacteristic.restrictChart (tiltFieldValuation p w) (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) := Valuation.ext fun _ => rfl
  refine ⟨?_, e ▸ hG, ?_⟩
  · rw [IntermediateField.essFiniteType_iff]
    refine ⟨Finset.univ.image (transcendenceBasis τb) ∪ {θ}, ?_⟩
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_singleton, adjoin_union]
    rfl
  · obtain ⟨t, h0, h1⟩ := hG.2.1
    exact ⟨algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (extensionField k τb θ) t, h0, h1⟩

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

noncomputable def semistableReductionDatum {K K' : IntermediateField k Ω} (h : K ≤ K') (D : Derivation k K' K') : Derivation k K Ω :=
  Derivation.mk'
    { toFun := fun f => ((D (inclusion h f) : K') : Ω)
      map_add' := fun a b => by rw [map_add, map_add]; rfl
      map_smul' := fun c a => by rw [map_smul, D.map_smul]; rfl }
    (fun a b => by
      change ((D (inclusion h (a * b)) : K') : Ω) = _
      rw [map_mul, D.leibniz]; rfl)

theorem derivation_restrict_apply {K K' : IntermediateField k Ω} (h : K ≤ K') (D : Derivation k K' K') (f : K) :
    semistableReductionDatum h D f = ((D (inclusion h f) : K') : Ω) := rfl

theorem isSeparable_of_sup {F : IntermediateField k Ω} {θ : Ω} (hθ : IsSeparable F θ) : ∀ a ∈ F ⊔ k⟮θ⟯, IsSeparable F a := by
  intro a ha
  have hle : F ⊔ k⟮θ⟯ ≤ (separableClosure F Ω).restrictScalars k := by
    refine sup_le (fun x hx => ?_) (adjoin_le_iff.2 ?_)
    · exact (separableClosure F Ω).algebraMap_mem ⟨x, hx⟩
    · rintro _ rfl
      exact mem_separableClosure_iff.2 hθ
  exact mem_separableClosure_iff.1 (hle ha)

theorem isBroad_of_dual (v : Valuation Ω ℝ≥0) {K K' : IntermediateField k Ω} (h : K ≤ K') {n : ℕ} (t : Fin n → Ω)
    (htK : adjoin k (Set.range t) ≤ K) (hs : ∀ a ∈ K, IsSeparable (adjoin k (Set.range t)) a)
    (d : Fin n → Derivation k K' K') (hd : ∀ i j (f : K'), (f : Ω) = t j → ((d i f : K') : Ω) = if i = j then t j else 0)
    (E : ℝ≥0) (hb : ∀ i (g : K'), v ((d i g : K') : Ω) ≤ E * v (g : Ω)) : AdditiveCurves.IsBroad k (restrict v K) := by
  intro D
  have htm : ∀ j, t j ∈ K := fun j => htK (subset_adjoin k _ ⟨j, rfl⟩)
  let c : Fin n → Ω := fun i => ((D ⟨t i, htm i⟩ : K) : Ω) / t i
  let Δ : Derivation k K Ω := (Algebra.linearMap K Ω).compDer D - ∑ i, c i • semistableReductionDatum h (d i)
  have hΔ : ∀ f, Δ f = ((D f : K) : Ω) - ∑ i, c i * ((d i (inclusion h f) : K') : Ω) := by
    intro f
    have h1 : (∑ i, c i • semistableReductionDatum h (d i)) f = ∑ i, (c i • semistableReductionDatum h (d i)) f := by
      have h2 := map_sum (Derivation.coeFnAddMonoidHom : Derivation k K Ω →+ K → Ω) (fun i => c i • semistableReductionDatum h (d i)) Finset.univ
      have h3 := congrFun h2 f
      rw [Finset.sum_apply] at h3
      exact h3
    simp only [Δ, Derivation.sub_apply, h1]
    rfl
  have hz : Δ = 0 := by
    refine ValuationCharts.DerivationExtension.derivation_eq_zero_of_generator htK hs Δ fun j hj => ?_
    rw [hΔ, sub_eq_zero]
    simp only [hd _ j (inclusion h ⟨t j, hj⟩) rfl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h0 : t j = 0
    · have : (⟨t j, hj⟩ : K) = 0 := Subtype.ext h0
      rw [this, map_zero, h0, mul_zero]; rfl
    · exact (div_mul_cancel₀ _ h0).symm
  refine ⟨(Finset.univ.sup fun i => v (c i)) * E, fun g => ?_⟩
  have hg : ((D g : K) : Ω) = ∑ i, c i * ((d i (inclusion h g) : K') : Ω) := by
    have := hΔ g
    rw [hz, Derivation.zero_apply] at this
    exact (sub_eq_zero.1 this.symm)
  change v ((D g : K) : Ω) ≤ _ * v (g : Ω)
  rw [hg]
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, mul_assoc]
  exact mul_le_mul' (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ i)) (hb i _)

end

theorem isThick : ThickValuedFunctionField.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H θ hθ hsep
  obtain ⟨t, d, ht, hd, hb⟩ := H.derivationBasisL.der
  refine isBroad_of_dual (tiltFieldValuation p w) (level_le (k := k) H.iL.tau hθ) (transcendenceBasis τb) le_sup_left (isSeparable_of_sup hsep) d (fun i j f hf => ?_) E hb
  have : f = t j := Subtype.ext (hf.trans (ht j).symm)
  rw [this, hd i j]
  split_ifs
  · exact ht j
  · rfl

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

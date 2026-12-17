import Desingularization.SemistableReduction.ValuedFields.EndomorphismFiniteness.GoodEndomorphism
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AlgebraicTransfer
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ResidueLinearDependence
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

theorem isAlgebraic_mono {K : Type u} [Field K] {A B : Subfield K} (hAB : A ≤ B) {y : K}
    (h : IsAlgebraic A y) : IsAlgebraic B y := by
  obtain ⟨p, hp0, hp⟩ := h
  let f : A →+* B :=
    { toFun := fun e => ⟨e, hAB e.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map f, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (f := f)
      (fun a b h => Subtype.ext (by have h' := congrArg (fun x : B => (x : K)) h; exact h'))).2 hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp

theorem mem_integralClosure {K : Type u} [Field K] {E : Subfield K} {y : K} :
    IsAlgebraic E y ↔ y ∈ integralClosure E K := by
  rw [mem_integralClosure_iff, isAlgebraic_iff_isIntegral]

theorem base_mem {K : Type u} [Field K] {E : Subfield K} {y : K} (hy : y ∈ E) :
    y ∈ integralClosure E K :=
  (integralClosure E K).algebraMap_mem (⟨y, hy⟩ : E)

theorem linearIndependent {K : Type u} [Field K] {E : Subfield K} {n : ℕ} (c h : Fin n → K)
    (hc : ∀ l, c l ∈ E) (hh : ∀ l, IsAlgebraic E (h l)) : IsAlgebraic E (∑ l, c l * h l) := by
  rw [mem_integralClosure]
  exact Subalgebra.sum_mem _ fun l _ =>
    Subalgebra.mul_mem _ (base_mem (hc l)) (mem_integralClosure.1 (hh l))

theorem transfer_of_subalgebra {κ E : Type u} [Field κ] [Field E] [Algebra κ E] (A : Subfield E)
    (B : IntermediateField κ E) (C : IntermediateField κ B) (hAB : ∀ x ∈ A, x ∈ B)
    (hC : ∀ y : B, y ∈ C ↔ (y : E) ∈ A) {n : ℕ} (z : Fin n → B) (y : Fin n → E)
    (hy : ∀ l, (z l : E) = y l) (hind : AlgebraicIndependent C z) : AlgebraicIndependent A y := by
  let φ : A →+* C :=
    { toFun := fun u => ⟨⟨u, hAB _ u.2⟩, (hC _).2 u.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (congrArg (fun c : C => ((c : B) : E)) h)
  rw [algebraicIndependent_iff] at hind ⊢
  intro p hp
  have hq : MvPolynomial.aeval z (MvPolynomial.map φ p) = 0 := by
    apply Subtype.val_injective
    rw [ZeroMemClass.coe_zero]
    let k : B →+* E := (B.val : B →+* E)
    have hk : ∀ x : B, (x : E) = k x := fun _ => rfl
    rw [hk, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
    have e1 : (k.comp (algebraMap C B)).comp φ = algebraMap A E := RingHom.ext fun u => rfl
    have e2 : (k ∘ z) = y := funext fun l => (hk (z l)).symm.trans (hy l)
    rw [e1, e2, ← MvPolynomial.aeval_def]; exact hp
  have := hind _ hq
  exact MvPolynomial.map_injective _ hφ (by rw [this, map_zero])

theorem transfer {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (S : IntermediateFieldData K) (hPK1 : S.P ≤ S.invariantField) {n : ℕ} (z : Fin n → S.fieldIdeal) (y : Fin n → residue K)
    (hy : ∀ l, (z l : residue K) = y l) (hind : AlgebraicIndependent (S.residueField hPK1) z) :
    AlgebraicIndependent (residueSet S.invariantField) y :=
  transfer_of_subalgebra (residueSet S.invariantField) S.fieldIdeal (S.residueField hPK1) (fun _ hx => S.mem_of_linearIndependent.2 (subring_mono S.intermediate_le_ambient hx))
    (S.mem_residueField hPK1) z y hy hind

theorem isUnit {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : IntermediateFieldData K)
    (F : ReductionData S) (hPK1 : S.P ≤ S.invariantField) {N : ℕ} (W : Flag S N) {i : ℕ} (τ : Fin i → K)
    (halgL : ∀ y ∈ S.L, IsAlgebraic (S.compositum ⊔ Subfield.closure (Set.range τ) : Subfield K) y)
    (i0 : Fin N) (z : Fin (i + 1) → S.fieldIdeal) (hz : ∀ l, z l ∈ Set.range F.residuePoint ∪ {W.weightBound i0}) :
    ¬ AlgebraicIndependent (S.residueField hPK1) z := by
  classical
  set E : Subfield K := S.invariantField ⊔ Subfield.closure (Set.range τ) with hE
  have hKcE : (S.compositum ⊔ Subfield.closure (Set.range τ) : Subfield K) ≤ E :=
    sup_le_sup_right S.base_le_intermediate _
  have hK1E : S.invariantField ≤ E := le_sup_left
  have hL : ∀ y ∈ S.L, IsAlgebraic E y := fun y hy => isAlgebraic_mono hKcE (halgL y hy)
  have hlift : ∀ l, ∃ y : K, ‖y‖ ≤ 1 ∧ IsAlgebraic E y ∧ (z l : residue K) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction y := by
    intro l
    rcases hz l with ⟨a, ha⟩ | h
    · refine ⟨F.point a, F.x_one a, ?_, ?_⟩
      · exact linearIndependent _ _ (fun l => hK1E (F.hK1 a l)) (fun l => hL _ (F.hL l))
      · rw [← ha]; rfl
    · rw [Set.mem_singleton_iff] at h
      refine ⟨W.w i0, W.w_one i0, ?_, ?_⟩
      · rw [W.wdef]
        exact linearIndependent _ _ (fun l => hK1E (hPK1 (W.aP i0 l))) (fun l => hL _ (W.hL l))
      · rw [h]; rfl
  choose zK hzK1 hzKa hzKr using hlift
  have hdep := residues_linearDependent S.invariantField τ zK hzK1 hzKa
  intro hind
  exact hdep (transfer S hPK1 z _ hzKr hind)

theorem isAlgebraic_of_mem {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (S : IntermediateFieldData K) (F : ReductionData S) (hPK1 : S.P ≤ S.invariantField) {N : ℕ} (W : Flag S N) {i : ℕ}
    (τ : Fin i → K) (halgL : ∀ y ∈ S.L, IsAlgebraic (S.compositum ⊔ Subfield.closure (Set.range τ) : Subfield K) y)
    (K' : Subfield K) (hK1K' : S.invariantField ≤ K') (ybar : Fin i → residue K) (hV : AlgebraicIndependent (residueSet K') ybar)
    (hVmem : ∀ l, ybar l ∈ Algebra.adjoin (residueSet K') (Set.range fun a => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.point a))) (i0 : Fin N) :
    IsAlgebraic (IntermediateField.adjoin (S.residueField hPK1) (Set.range F.residuePoint)) (W.weightBound i0) := by
  have e : ((S.fieldIdeal.val : S.fieldIdeal →+* residue K) ∘ F.residuePoint) = fun a => Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.point a) := funext fun a => by
    simp only [Function.comp_apply, RingHom.coe_coe, IntermediateField.coe_val]
    exact S.coe_basis _ _ _
  refine isAlgebraic_of_trdeg (S.fieldIdeal.val : S.fieldIdeal →+* residue K) (S.residueField hPK1) (residueSet K') (fun c hc => ?_) F.residuePoint (W.weightBound i0)
    ybar (fun z hz => isUnit S F hPK1 W τ halgL i0 z hz) hV (fun l => by rw [e]; exact hVmem l)
  simp only [RingHom.coe_coe, IntermediateField.coe_val]
  exact subring_mono hK1K' ((S.mem_residueField hPK1 c).1 hc)

theorem isAlgebraic : restrictionOfResidue.{u} := by
  intro K _ _ _ S F hPK1 N W i τ halgL K' hK1K' ybar hV hVmem i0
  exact isAlgebraic_of_mem S F hPK1 W τ halgL K' hK1K' ybar hV hVmem i0

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismFiniteness

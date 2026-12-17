import Desingularization.SemistableReduction.FiniteResidueOrbits.FiniteOrbitsOfAlgebraicResidues
import Desingularization.SemistableReduction.WeightedGaussCompletion.AlgebraicityUnderMaps
import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueAlgebraicIndependence
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues
open Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem isAlgebraic_of_le {K : Type u} [Field K] {A B : Subfield K} (hAB : A ≤ B) {y : K}
    (h : IsAlgebraic A y) : IsAlgebraic B y := by
  obtain ⟨p, hp0, hp⟩ := h
  let f : A →+* B :=
    { toFun := fun e => ⟨e, hAB e.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map f, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (f := f)
      (fun a b h => Subtype.ext (by have h' := congrArg (fun x : B => (x : K)) h; exact h'))).2 hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp

theorem isAlgebraic_iff_mem_integralClosure {K : Type u} [Field K] {E : Subfield K} {y : K} :
    IsAlgebraic E y ↔ y ∈ integralClosure E K := by
  rw [mem_integralClosure_iff, isAlgebraic_iff_isIntegral]

theorem mem_integralClosure_of_mem {K : Type u} [Field K] {E : Subfield K} {y : K} (hy : y ∈ E) :
    y ∈ integralClosure E K :=
  (integralClosure E K).algebraMap_mem (⟨y, hy⟩ : E)

theorem isAlgebraic_sum_mul {K : Type u} [Field K] {E : Subfield K} {n : ℕ} (c h : Fin n → K)
    (hc : ∀ l, c l ∈ E) (hh : ∀ l, IsAlgebraic E (h l)) : IsAlgebraic E (∑ l, c l * h l) := by
  rw [isAlgebraic_iff_mem_integralClosure]
  exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (mem_integralClosure_of_mem (hc l)) (isAlgebraic_iff_mem_integralClosure.1 (hh l))

theorem algebraicIndependent_of_intermediateField {κ E : Type u} [Field κ] [Field E] [Algebra κ E] (A : Subfield E)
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

theorem algebraicIndependent_residueSubfield_of_intermediateResidueField {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (S : SimpleRootSetup K) (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) {n : ℕ} (z : Fin n → S.residueIntermediateField) (y : Fin n → Desingularization.NonarchimedeanAnalysis.NormResidueField K)
    (hy : ∀ l, (z l : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = y l) (hind : AlgebraicIndependent (S.intermediateResidueField hPK1) z) :
    AlgebraicIndependent (residueSubfield S.baseClosureAdjoinRoot) y :=
  algebraicIndependent_of_intermediateField (residueSubfield S.baseClosureAdjoinRoot) S.residueIntermediateField (S.intermediateResidueField hPK1) (fun _ hx => S.mem_residueIntermediateField.2 (residueSubfield_mono S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot hx))
    (S.mem_intermediateResidueField hPK1) z y hy hind

theorem not_algebraicIndependent_residueFrameVector_residueBasis {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : SimpleRootSetup K)
    (F : OrthogonalFrame S) (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) {N : ℕ} (W : OrthonormalFlagBasis S N) {i : ℕ} (τ : Fin i → K)
    (halgL : ∀ y ∈ S.L, IsAlgebraic (S.baseClosure ⊔ Subfield.closure (Set.range τ) : Subfield K) y)
    (i0 : Fin N) (z : Fin (i + 1) → S.residueIntermediateField) (hz : ∀ l, z l ∈ Set.range F.residueFrameVector ∪ {W.residueBasis i0}) :
    ¬ AlgebraicIndependent (S.intermediateResidueField hPK1) z := by
  classical
  set E : Subfield K := S.baseClosureAdjoinRoot ⊔ Subfield.closure (Set.range τ) with hE
  have hKcE : (S.baseClosure ⊔ Subfield.closure (Set.range τ) : Subfield K) ≤ E :=
    sup_le_sup_right S.baseClosure_le_baseClosureAdjoinRoot _
  have hK1E : S.baseClosureAdjoinRoot ≤ E := le_sup_left
  have hL : ∀ y ∈ S.L, IsAlgebraic E y := fun y hy => isAlgebraic_of_le hKcE (halgL y hy)
  have hlift : ∀ l, ∃ y : K, ‖y‖ ≤ 1 ∧ IsAlgebraic E y ∧ (z l : Desingularization.NonarchimedeanAnalysis.NormResidueField K) = residue y := by
    intro l
    rcases hz l with ⟨a, ha⟩ | h
    · refine ⟨F.frameVector a, F.norm_frameVector_le_one a, ?_, ?_⟩
      · exact isAlgebraic_sum_mul _ _ (fun l => hK1E (F.hK1 a l)) (fun l => hL _ (F.hL l))
      · rw [← ha]; rfl
    · rw [Set.mem_singleton_iff] at h
      refine ⟨W.w i0, W.norm_basis_le_one i0, ?_, ?_⟩
      · rw [W.wdef]
        exact isAlgebraic_sum_mul _ _ (fun l => hK1E (hPK1 (W.aP i0 l))) (fun l => hL _ (W.hL l))
      · rw [h]; rfl
  choose zK hzK1 hzKa hzKr using hlift
  have hdep := not_algebraicIndependent_residue_of_isAlgebraic S.baseClosureAdjoinRoot τ zK hzK1 hzKa
  intro hind
  exact hdep (algebraicIndependent_residueSubfield_of_intermediateResidueField S hPK1 z _ hzKr hind)

theorem isAlgebraic_residueBasis_adjoin_residueFrameVector {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (S : SimpleRootSetup K) (F : OrthogonalFrame S) (hPK1 : S.P ≤ S.baseClosureAdjoinRoot) {N : ℕ} (W : OrthonormalFlagBasis S N) {i : ℕ}
    (τ : Fin i → K) (halgL : ∀ y ∈ S.L, IsAlgebraic (S.baseClosure ⊔ Subfield.closure (Set.range τ) : Subfield K) y)
    (K' : Subfield K) (hK1K' : S.baseClosureAdjoinRoot ≤ K') (ybar : Fin i → Desingularization.NonarchimedeanAnalysis.NormResidueField K) (hV : AlgebraicIndependent (residueSubfield K') ybar)
    (hVmem : ∀ l, ybar l ∈ Algebra.adjoin (residueSubfield K') (Set.range fun a => residue (F.frameVector a))) (i0 : Fin N) :
    IsAlgebraic (IntermediateField.adjoin (S.intermediateResidueField hPK1) (Set.range F.residueFrameVector)) (W.residueBasis i0) := by
  have e : ((S.residueIntermediateField.val : S.residueIntermediateField →+* Desingularization.NonarchimedeanAnalysis.NormResidueField K) ∘ F.residueFrameVector) = fun a => residue (F.frameVector a) := funext fun a => by
    simp only [Function.comp_apply, RingHom.coe_coe, IntermediateField.coe_val]
    exact S.coe_residueOf _ _ _
  refine isAlgebraic_of_algebraicIndependent_image (S.residueIntermediateField.val : S.residueIntermediateField →+* Desingularization.NonarchimedeanAnalysis.NormResidueField K) (S.intermediateResidueField hPK1) (residueSubfield K') (fun c hc => ?_) F.residueFrameVector (W.residueBasis i0)
    ybar (fun z hz => not_algebraicIndependent_residueFrameVector_residueBasis S F hPK1 W τ halgL i0 z hz) hV (fun l => by rw [e]; exact hVmem l)
  simp only [RingHom.coe_coe, IntermediateField.coe_val]
  exact residueSubfield_mono hK1K' ((S.mem_intermediateResidueField hPK1 c).1 hc)

theorem flagResiduesAlgebraicOverAdjoinResidues : FlagResiduesAlgebraicOverAdjoinResidues.{u} := by
  intro K _ _ _ S F hPK1 N W i τ halgL K' hK1K' ybar hV hVmem i0
  exact isAlgebraic_residueBasis_adjoin_residueFrameVector S F hPK1 W τ halgL K' hK1K' ybar hV hVmem i0

end Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalFlagResidues

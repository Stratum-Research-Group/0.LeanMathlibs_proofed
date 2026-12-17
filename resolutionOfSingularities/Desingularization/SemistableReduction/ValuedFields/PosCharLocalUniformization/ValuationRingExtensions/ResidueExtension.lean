import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ResidueAlgebraicIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.ResidueFieldCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.MonomialSubfield
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PowCharLinearIndependence
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω)
  (θ : Ω)

noncomputable abbrev baseResidueField : IntermediateField (specialFiberResidueField (w := w) C) (residueField w) :=
  adjoin (specialFiberResidueField C) (Set.range (fun l => residueMap w (W l)) ∪ {residueMap w θ})

noncomputable def weightFunction (l : Fin s) : baseResidueField w C W θ := ⟨residueMap w (W l), subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)⟩

noncomputable def uniformizerImage : baseResidueField w C W θ := ⟨residueMap w θ, subset_adjoin _ _ (Or.inr rfl)⟩

noncomputable abbrev ResidueExtension : IntermediateField (specialFiberResidueField (w := w) C) (baseResidueField w C W θ) :=
  adjoin (specialFiberResidueField C) (Set.range (weightFunction w C W θ))

noncomputable def residueFieldHom : MvPolynomial (Fin s) (specialFiberResidueField (w := w) C) →ₐ[specialFiberResidueField (w := w) C] ResidueExtension w C W θ :=
  MvPolynomial.aeval fun l => ⟨weightFunction w C W θ l, subset_adjoin _ _ ⟨l, rfl⟩⟩

noncomputable def residueClass (q : MvPolynomial (Fin s) C) (hq : ∀ d, w ((q.coeff d : C) : Ω) ≤ 1) :
    MvPolynomial (Fin s) (specialFiberResidueField (w := w) C) :=
  ∑ d ∈ q.support, MvPolynomial.monomial d ⟨residueMap w ((q.coeff d : C) : Ω), residue_mem_residueSubfield (q.coeff d).2 (hq d)⟩

variable {w C W θ}

theorem residueGenerator_mem (l : Fin s) : residueMap w (W l) ∈ baseResidueField w C W θ := (weightFunction w C W θ l).2

theorem residuePrimitiveElement_mem : residueMap w θ ∈ baseResidueField w C W θ := (uniformizerImage w C W θ).2

theorem residueMap_comp (hW : ∀ l, w (W l) ≤ 1) (q : MvPolynomial (Fin s) C)
    (hq : ∀ d, w ((q.coeff d : C) : Ω) ≤ 1) :
    (((residueFieldHom w C W θ (residueClass w C q hq) : baseResidueField w C W θ) : residueField w)) = residueMap w (evalWeight C W q) := by
  have hcomp : ((baseResidueField w C W θ).val.comp (ResidueExtension w C W θ).val).comp (residueFieldHom w C W θ) =
      MvPolynomial.aeval (fun l => residueMap w (W l)) :=
    MvPolynomial.algHom_ext fun l => by simp [residueFieldHom, weightFunction]
  have h1 := DFunLike.congr_fun hcomp (residueClass w C q hq)
  refine h1.trans ?_
  rw [(residue_aeval_generators hW q hq).2, residueClass, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem residue_aeval_generators_mem (hW : ∀ l, w (W l) ≤ 1) (q : MvPolynomial (Fin s) C)
    (hq : ∀ d, w ((q.coeff d : C) : Ω) ≤ 1) : residueMap w (evalWeight C W q) ∈ baseResidueField w C W θ := by
  rw [(residue_aeval_generators hW q hq).2]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun l _ => pow_mem (residueGenerator_mem l) _)
  exact (baseResidueField w C W θ).algebraMap_mem ⟨_, residue_mem_residueSubfield (q.coeff d).2 (hq d)⟩

theorem eval_map_residue (hθ : w θ ≤ 1) (n : ℕ) (f : ℕ → ℕ) (a : ℕ → Ω) (b : ℕ → ResidueExtension w C W θ)
    (ha : ∀ i, w (a i) ≤ 1) (hb : ∀ i, (((b i : baseResidueField w C W θ) : residueField w)) = residueMap w (a i)) :
    (((Polynomial.aeval (uniformizerImage w C W θ) (∑ i ∈ Finset.range n, Polynomial.monomial (f i) (b i)) :
      baseResidueField w C W θ) : residueField w)) =
      residueMap w ((∑ i ∈ Finset.range n, Polynomial.monomial (f i) (a i)).eval θ) := by
  classical
  have hterm : ∀ i ∈ Finset.range n, w (a i * θ ^ f i) ≤ 1 := fun i _ => le_mul (ha i) (le_pow hθ _)
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [residue_sum _ _ hterm]
  show (baseResidueField w C W θ).val _ = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial, map_mul, map_pow, residue_mul (ha i) (le_pow hθ _), residue_pow hθ, ← hb i]
  rfl

theorem isSeparable_residuePrimitiveElement {r : ℕ} {x : Fin r → Ω} (hsh : IsSemistableShape w C x W θ) :
    IsSeparable (ResidueExtension w C W θ) (uniformizerImage w C W θ) := by
  have hW := fun l => (valuation_eq_one w hsh l).le
  obtain ⟨hθ1, P, hPc, -, hroot, hder⟩ := hsh.2.2.1
  have hwa : ∀ i, w (evalWeight C W (P.coeff i)) ≤ 1 := fun i => (residue_aeval_generators hW (P.coeff i) (hPc i)).1
  set N := P.natDegree + 1
  have hN : (P.map (evalWeight C W)).natDegree < N :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  have hPm : P.map (evalWeight C W) = ∑ i ∈ Finset.range N,
      Polynomial.monomial i (evalWeight C W (P.coeff i)) := by
    conv_lhs => rw [Polynomial.as_sum_range' (P.map (evalWeight C W)) N hN]
    simp only [Polynomial.coeff_map]
  set Pb : Polynomial (ResidueExtension w C W θ) := ∑ i ∈ Finset.range N,
    Polynomial.monomial i (residueFieldHom w C W θ (residueClass w C (P.coeff i) (hPc i))) with hPb
  refine Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.isSeparable_of_isRoot (ResidueExtension w C W θ) Pb _ ?_ ?_
  · have h := eval_map_residue hθ1 N (fun i => i) (fun i => evalWeight C W (P.coeff i))
      (fun i => residueFieldHom w C W θ (residueClass w C (P.coeff i) (hPc i))) hwa (fun i => residueMap_comp hW _ _)
    rw [← hPm, hroot, residue_zero] at h
    exact Subtype.ext h
  · intro hz
    have hd : Polynomial.derivative Pb = ∑ i ∈ Finset.range N, Polynomial.monomial (i - 1)
        (residueFieldHom w C W θ (residueClass w C (P.coeff i) (hPc i)) * (i : ResidueExtension w C W θ)) := by
      rw [hPb, map_sum]; simp only [Polynomial.derivative_monomial]
    have hd' : Polynomial.derivative (P.map (evalWeight C W)) = ∑ i ∈ Finset.range N,
        Polynomial.monomial (i - 1) (evalWeight C W (P.coeff i) * (i : Ω)) := by
      rw [hPm, map_sum]; simp only [Polynomial.derivative_monomial]
    have h := eval_map_residue hθ1 N (fun i => i - 1) (fun i => evalWeight C W (P.coeff i) * (i : Ω))
      (fun i => residueFieldHom w C W θ (residueClass w C (P.coeff i) (hPc i)) * (i : ResidueExtension w C W θ))
      (fun i => le_mul (hwa i) (le_natCast i)) (fun i => by
        rw [residue_mul (hwa i) (le_natCast i), residue_natCast, ← residueMap_comp hW _ _]; push_cast; rfl)
    rw [← hd, ← hd', hz] at h
    have h0 := (residue_eq_zero_iff (hder.le)).1 (by rw [← h]; rfl)
    rw [hder] at h0
    exact lt_irrefl _ h0

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction

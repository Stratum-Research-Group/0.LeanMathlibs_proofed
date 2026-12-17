import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuationResidueField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def residueSet (hw : IsAdmissibleBase k Ω w) (l : IntermediateField k Ω) : Set (ResidueField hw) :=
  {y | ∃ x : valuationSubalgebra hw, (x : Ω) ∈ l ∧ residue hw x = y}

theorem residue_isAlgebraic_adjoin_residueSet (hw : IsAdmissibleBase k Ω w) (l : IntermediateField k Ω) (c : valuationSubalgebra hw)
    (hc : IsIntegral l (c : Ω)) :
    IsAlgebraic (Algebra.adjoin (groundResidueField hw) (residueSet hw l)) (residue hw c) := by
  classical
  set q := minpoly l (c : Ω) with hq
  have hmon : q.Monic := minpoly.monic hc
  have hq0 : Polynomial.aeval (c : Ω) q = 0 := minpoly.aeval l (c : Ω)
  set d := q.natDegree
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (d+1))
    (fun j => w (q.coeff j : Ω)) ⟨d, Finset.self_mem_range_succ d⟩
  set lam : Ω := (q.coeff j0 : Ω)
  have hlam1 : 1 ≤ w lam := by
    have := hmax d (Finset.self_mem_range_succ d)
    have hd : q.coeff d = 1 := hmon.coeff_natDegree
    rw [hd] at this; simpa using this
  have hlam0 : lam ≠ 0 := fun h => by
    rw [h, map_zero] at hlam1; exact absurd hlam1 (by norm_num)
  have hle : ∀ j, w (q.coeff j : Ω) ≤ w lam := by
    intro j
    by_cases hj : j ≤ d
    · exact hmax j (Finset.mem_range_succ_iff.mpr hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let a : ℕ → valuationSubalgebra hw := fun j => ⟨(q.coeff j : Ω) / lam, by
    show w _ ≤ 1; rw [map_div₀]; exact div_le_one_of_le₀ (hle j) (by positivity)⟩
  have ha_mem : ∀ j, ((a j : valuationSubalgebra hw) : Ω) ∈ l := fun j => div_mem (q.coeff j).2 (q.coeff j0).2
  set A := Algebra.adjoin (groundResidueField hw) (residueSet hw l)
  let b : ℕ → A := fun j => ⟨residue hw (a j), Algebra.subset_adjoin ⟨a j, ha_mem j, rfl⟩⟩
  let p : A[X] := ∑ j ∈ Finset.range (d+1), Polynomial.C (b j) * Polynomial.X ^ j
  refine ⟨p, ?_, ?_⟩
  · intro hp
    have hco := congrArg (fun p => Polynomial.coeff p j0) hp
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hco
    have hb : b j0 = 0 := by simpa [hj0] using hco
    have h1 : residue hw (a j0) = 0 := congrArg Subtype.val hb
    rw [residue_eq_zero_iff] at h1
    have : ((a j0 : valuationSubalgebra hw) : Ω) = 1 := div_self hlam0
    rw [this, map_one] at h1; exact lt_irrefl _ h1
  · have hsum : (∑ j ∈ Finset.range (d+1), a j * c ^ j : valuationSubalgebra hw) = 0 := by
      apply Subtype.ext
      have e1 : ((∑ j ∈ Finset.range (d+1), a j * c ^ j : valuationSubalgebra hw) : Ω) =
          lam⁻¹ * Polynomial.aeval (c : Ω) q := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [a, Algebra.smul_def, IntermediateField.algebraMap_apply]
        ring
      rw [e1, hq0, mul_zero]; simp
    have : Polynomial.aeval (residue hw c) p = residue hw (∑ j ∈ Finset.range (d+1), a j * c ^ j) := by
      simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [this, hsum, map_zero]

theorem exists_mem_residuesAlgebraicIndependent_of_sub_lt_one (hw : IsAdmissibleBase k Ω w) (l : IntermediateField k Ω) {m : ℕ} (W : Fin m → Ω)
    (hW : ResiduesAlgebraicIndependent k w W) (happ : ∀ i, ∃ c, IsIntegral l c ∧ w (W i - c) < 1) :
    ∃ e : Fin m → Ω, (∀ i, e i ∈ l) ∧ ResiduesAlgebraicIndependent k w e := by
  choose c hci hc using happ
  have hW1 : ∀ i, w (W i) = 1 := fun i => by
    have := hW (MvPolynomial.X i) (fun d => by rw [MvPolynomial.coeff_X]; split_ifs <;> simp)
      ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
    simpa using this
  have hc1 : ∀ i, w (c i) = 1 := fun i => by
    rw [← hW1 i]; apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap, hW1 i]; exact hc i
  let W' : Fin m → valuationSubalgebra hw := fun i => ⟨W i, (hW1 i).le⟩
  let c' : Fin m → valuationSubalgebra hw := fun i => ⟨c i, (hc1 i).le⟩
  have hT : AlgebraicIndependent (groundResidueField hw) (fun i => residue hw (c' i)) := by
    have h := (residuesAlgebraicIndependent_iff hw W').mp hW
    have : (fun i => residue hw (W' i)) = (fun i => residue hw (c' i)) :=
      funext fun i => residue_eq_residue_of_sub_lt_one hw _ _ (hc i)
    rwa [this] at h
  obtain ⟨f, hfS, hf⟩ := exists_algebraicIndependent_of_isAlgebraic_adjoin (residueSet hw l) _ hT
    (fun i => residue_isAlgebraic_adjoin_residueSet hw l (c' i) (hci i))
  choose x hxl hxf using hfS
  refine ⟨fun i => (x i : Ω), hxl, ?_⟩
  rw [residuesAlgebraicIndependent_iff]
  have : (fun i => residue hw (x i)) = f := funext hxf
  rwa [this]

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ValuationResidueField

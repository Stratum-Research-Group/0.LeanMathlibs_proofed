import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussNormIntegralSubring
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

def swapGenerators (G : Subring (E₁ × E₂)) : Subring (E₂ × E₁) :=
  G.map (RingEquiv.prodComm : E₁ × E₂ ≃+* E₂ × E₁).toRingHom

lemma mem_swap {G : Subring (E₁ × E₂)} {z : E₂ × E₁} : z ∈ swapGenerators G ↔ z.swap ∈ G := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨z.swap, h, by simp⟩

lemma isMaximal_swap {G : Subring (E₁ × E₂)} (hG : Maximal (graded (⊤ : Subfield E₁)) G) :
    Maximal (graded (⊤ : Subfield E₂)) (swapGenerators G) := by
  have gd : ∀ {H : Subring (E₁ × E₂)}, graded (⊤ : Subfield E₁) H → graded (⊤ : Subfield E₂) (swapGenerators H) :=
    fun {H} hH z hz => ⟨((hH _ (mem_swap.1 hz)).1).symm, trivial⟩
  have gd' : ∀ {H : Subring (E₂ × E₁)}, graded (⊤ : Subfield E₂) H → graded (⊤ : Subfield E₁) (swapGenerators H) :=
    fun {H} hH z hz => ⟨((hH _ (mem_swap.1 hz)).1).symm, trivial⟩
  refine ⟨gd hG.prop, fun H hH hle z hz => ?_⟩
  have h1 : G ≤ swapGenerators H := fun w hw => mem_swap.2 (hle (mem_swap.2 (by simpa using hw)))
  have h2 := hG.le_of_ge (gd' hH) h1
  exact mem_swap.2 (h2 (mem_swap.2 (by simpa using hz)))

variable {P Q : Type*} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]

lemma formalSeries_surjective_of_isMaximallyComplete (hP : IsMaximallyComplete P) (hQ : IsMaximallyComplete Q) {G : Subring (P × Q)}
    (hG : Maximal (graded (⊤ : Subfield P)) G) {K₁ : Type*} [CommRing K₁] [Algebra K₁ (residue P)]
    [Algebra.IsAlgebraic K₁ (residue P)] (hinj : Function.Injective (algebraMap K₁ (residue P)))
    (hK : ∀ r : K₁, ∃ c : G, ‖formalSeries G c‖ ≤ 1 ∧ residuePolynomial (formalSeries G c) = algebraMap K₁ (residue P) r) :
    Function.Surjective (formalSeries G) := by
  letI : Field G := (isField hG).toField
  haveI := hP.ac
  haveI := hQ.ac
  haveI : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hP.sph
  haveI : CompleteSpace Q := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hQ.sph
  have hroot := exists_root_of_maximal (A := ⊤) (by simp) (fun x _ _ _ _ => trivial) hG
  intro b
  refine eq_top_of_maximal hG hQ.sph hroot (fun b _ _ => hQ.onto ‖b‖ (norm_nonneg _)) ?_ b trivial
  intro u _ hu
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K₁) (residuePolynomial u)
  set q := p.map (algebraMap K₁ (residue P))
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp0
  set q' := q * C q.leadingCoeff⁻¹
  have hq' : q'.Monic := monic_mul_leadingCoeff_inv hq0
  have hqu : q'.eval (residuePolynomial u) = 0 := by
    rw [eval_mul, eval_map, ← aeval_def, hp, zero_mul]
  have hdeg : 0 < q'.natDegree := by
    rcases Nat.eq_zero_or_pos q'.natDegree with h | h
    · exfalso
      have h1 : q' = 1 := by
        have hc := hq'.coeff_natDegree
        rw [h] at hc
        rw [eq_C_of_natDegree_eq_zero h, hc, C_1]
      rw [h1, eval_one] at hqu
      exact one_ne_zero hqu
    · exact h
  have hmem : ∀ r : K₁, algebraMap K₁ (residue P) r ∈ coefficientField (formalSeries G) := fun r => by
    obtain ⟨c, h1, h2⟩ := hK r
    exact ⟨c, h1, h2⟩
  have hqc : ∀ i, q'.coeff i ∈ coefficientField (formalSeries G) := fun i => by
    rw [coeff_mul_C]
    refine Subfield.mul_mem _ ?_ (Subfield.inv_mem _ ?_)
    · rw [coeff_map]; exact hmem _
    · rw [leadingCoeff, coeff_map]; exact hmem _
  exact residue_spec hG.prop hroot u hu.le q' hq' hdeg (fun i => hqc i) hqu

end Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

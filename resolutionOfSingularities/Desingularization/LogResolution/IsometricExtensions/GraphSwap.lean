import Desingularization.LogResolution.IsometricExtensions.AlgebraicallyIndependentResidues
open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂] [IsUltrametricDist E₁]
  [IsUltrametricDist E₂]

def swap (G : Subring (E₁ × E₂)) : Subring (E₂ × E₁) :=
  G.map (RingEquiv.prodComm : E₁ × E₂ ≃+* E₂ × E₁).toRingHom

lemma mem_swap {G : Subring (E₁ × E₂)} {z : E₂ × E₁} : z ∈ swap G ↔ z.swap ∈ G := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨z.swap, h, by simp⟩

lemma maximal_swap {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph (⊤ : Subfield E₁)) G) :
    Maximal (IsIsometricGraph (⊤ : Subfield E₂)) (swap G) := by
  have gd : ∀ {H : Subring (E₁ × E₂)}, IsIsometricGraph (⊤ : Subfield E₁) H → IsIsometricGraph (⊤ : Subfield E₂) (swap H) :=
    fun {H} hH z hz => ⟨((hH _ (mem_swap.1 hz)).1).symm, trivial⟩
  have gd' : ∀ {H : Subring (E₂ × E₁)}, IsIsometricGraph (⊤ : Subfield E₂) H → IsIsometricGraph (⊤ : Subfield E₁) (swap H) :=
    fun {H} hH z hz => ⟨((hH _ (mem_swap.1 hz)).1).symm, trivial⟩
  refine ⟨gd hG.prop, fun H hH hle z hz => ?_⟩
  have h1 : G ≤ swap H := fun w hw => mem_swap.2 (hle (mem_swap.2 (by simpa using hw)))
  have h2 := hG.le_of_ge (gd' hH) h1
  exact mem_swap.2 (h2 (mem_swap.2 (by simpa using hz)))

variable {P Q : Type*} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]

lemma surjective_fstHom_of_isMaximalValuedField (hP : IsMaximalValuedField P) (hQ : IsMaximalValuedField Q) {G : Subring (P × Q)}
    (hG : Maximal (IsIsometricGraph (⊤ : Subfield P)) G) {K₁ : Type*} [CommRing K₁] [Algebra K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)]
    [Algebra.IsAlgebraic K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)] (hinj : Function.Injective (algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P)))
    (hK : ∀ r : K₁, ∃ c : G, ‖fstHom G c‖ ≤ 1 ∧ residue (fstHom G c) = algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) r) :
    Function.Surjective (fstHom G) := by
  letI : Field G := (isField_of_maximal hG).toField
  haveI := hP.ac
  haveI := hQ.ac
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hP.sph
  haveI : CompleteSpace Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hQ.sph
  have hroot := exists_isRoot_of_maximal (A := ⊤) (by simp) (fun x _ _ _ _ => trivial) hG
  intro b
  refine exists_fstHom_eq_of_maximal hG hQ.sph hroot (fun b _ _ => hQ.onto ‖b‖ (norm_nonneg _)) ?_ b trivial
  intro u _ hu
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K₁) (residue u)
  set q := p.map (algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp0
  set q' := q * C q.leadingCoeff⁻¹
  have hq' : q'.Monic := monic_mul_leadingCoeff_inv hq0
  have hqu : q'.eval (residue u) = 0 := by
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
  have hmem : ∀ r : K₁, algebraMap K₁ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) r ∈ residueFieldOfImage (fstHom G) := fun r => by
    obtain ⟨c, h1, h2⟩ := hK r
    exact ⟨c, h1, h2⟩
  have hqc : ∀ i, q'.coeff i ∈ residueFieldOfImage (fstHom G) := fun i => by
    rw [coeff_mul_C]
    refine Subfield.mul_mem _ ?_ (Subfield.inv_mem _ ?_)
    · rw [coeff_map]; exact hmem _
    · rw [leadingCoeff, coeff_map]; exact hmem _
  exact exists_norm_sub_fstHom_lt_one_of_residue_isRoot hG.prop hroot u hu.le q' hq' hdeg (fun i => hqc i) hqu

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

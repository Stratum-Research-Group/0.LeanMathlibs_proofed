import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CharacterExistence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : ReductionSetting p η n n' j}

def algebraOverField (F : OrthogonalFrame T) : Matrix (Fin F.M) (Fin F.M) T.K' := fun a l => ⟨F.A a l, F.A_mem a l⟩

lemma exists_inverse (F : OrthogonalFrame T) : ∃ B : Matrix (Fin F.M) (Fin F.M) T.K', B * algebraOverField F = 1 := by
  classical
  have htri : (algebraOverField F).BlockTriangular OrderDual.toDual := fun i l hil => by
    have : i < l := hil
    exact Subtype.ext (F.tri i l this)
  have hdet : (algebraOverField F).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ htri]
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    intro h
    exact (F.diag a).2 (congrArg Subtype.val h)
  exact ⟨(algebraOverField F)⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)⟩

lemma inverse_apply {S : Type u} [CommRing S] (F : OrthogonalFrame T) (B : Matrix (Fin F.M) (Fin F.M) T.K')
    (hB : B * algebraOverField F = 1) (ψ : T.K' →+* S) (w : Fin F.M → S) (l : Fin F.M) :
    ∑ a, ψ (B l a) * ∑ m, ψ (algebraOverField F a m) * w m = w l := by
  have h := congrFun (congrArg (fun N : Matrix (Fin F.M) (Fin F.M) T.K' =>
    Matrix.mulVec (N.map ψ) w) hB) l
  simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec, Matrix.map_one _ ψ.map_zero ψ.map_one,
    Matrix.one_mulVec] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct]

lemma mem_closure_iff_polynomial (F : OrthogonalFrame T) {y : P}
    (hy : y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (F.h l))) :
    ∃ G : MvPolynomial (Fin F.M) T.K', y = MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h l)) G := by
  have hle : Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (F.h l)) ≤
      (MvPolynomial.eval₂Hom T.K'.subtype (fun l => η (F.h l))).range := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨l, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨y, hy⟩, by simp⟩
    · exact ⟨MvPolynomial.X l, by simp⟩
  obtain ⟨G, hG⟩ := hle hy
  exact ⟨G, hG.symm⟩

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.StalkNormalForm
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {κ : Type u} [Field κ] {M : ℕ}

lemma map_pair {R S : Type u} [CommRing R] [CommRing S] (φ : κ →+* R) (ψ : R →+* S)
    (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) R) :
    ψ (pairing φ l G) = pairing (ψ.comp φ) l (map ψ G) := by
  simp only [pairing, Finsupp.sum, map_sum, map_mul, coeff_map, RingHom.comp_apply]

lemma map_substitution {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (g : Matrix (Fin M) (Fin M) R)
    (G : MvPolynomial (Fin M) R) : map ψ (substitution g G) = substitution (g.map ψ) (map ψ G) := by
  have key : (map ψ).comp (substitution g).toRingHom = (substitution (g.map ψ)).toRingHom.comp (map ψ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [substitution]
    · intro i
      simp [substitution, map_sum, Matrix.map_apply]
  exact RingHom.congr_fun key G

lemma substitution_one {R : Type u} [CommRing R] (G : MvPolynomial (Fin M) R) :
    substitution (1 : Matrix (Fin M) (Fin M) R) G = G := by
  have key : substitution (1 : Matrix (Fin M) (Fin M) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [substitution, Matrix.one_apply]
  rw [key]
  rfl

lemma substitution_C {R : Type u} [CommRing R] (g : Matrix (Fin M) (Fin M) R) (r : R) :
    substitution g (C r) = C r := by simp [substitution]

lemma linearApproximation_unique {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : CoordinateFrame I Cb) (c : Fin F.m → κ) (h : ∑ i, C (c i) * F.y i ∈ I) : c = 0 := by
  have hl := LowWeightComposition.linearIndependent F
  rw [Fintype.linearIndependent_iff] at hl
  funext i
  apply hl c _ i
  simp_rw [← map_smul, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.restrictScalars_mem]
  simpa [smul_eq_C_mul] using h

lemma span_map_eq_top {R : Type u} [CommRing R] (φ : κ →+* R) (Q : MvPolynomial (Fin M) R) :
    Q ∈ Submodule.span R (map φ '' ((⊤ : Subalgebra κ (MvPolynomial (Fin M) κ)) : Set _)) := by
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  have key : monomial β (coeff β Q) = coeff β Q • map φ (monomial β 1) := by
    rw [map_monomial, φ.map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Algebra.mem_top, rfl⟩)

lemma map_ideal_le_self {R : Type u} [CommRing R] (φ : κ →+* R) {I : Ideal (MvPolynomial (Fin M) κ)}
    {J : Set (MvPolynomial (Fin M) κ)} (hJ : Ideal.span J = I) {γ : Matrix (Fin M) (Fin M) R}
    (hγ : Stabilizer φ J γ) : ∀ G ∈ I, substitution γ (map φ G) ∈ I.map (map φ) := by
  intro G hG
  rw [← hJ] at hG
  let Φ : MvPolynomial (Fin M) κ →+* MvPolynomial (Fin M) R := (substitution γ).toRingHom.comp (map φ)
  have hle : Ideal.span J ≤ (I.map (map φ)).comap Φ := by
    rw [Ideal.span_le]
    intro G' hG'
    have h1 : substitution γ (map φ G') ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension φ J :=
      hγ.2 _ (Submodule.subset_span ⟨G', hG', rfl⟩)
    have h2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension φ J ≤ (I.map (map φ)).restrictScalars R := by
      rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension, Submodule.span_le]
      rintro _ ⟨G'', hG'', rfl⟩
      exact Ideal.mem_map_of_mem _ (hJ ▸ Ideal.subset_span hG'')
    exact h2 h1
  exact hle hG

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk

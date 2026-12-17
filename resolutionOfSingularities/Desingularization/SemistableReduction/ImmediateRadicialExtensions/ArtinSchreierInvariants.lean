import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PivotCoordinates
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsSmallPeriodicSubstitution.norm_det_linearPart_eq_one (H : IsSmallPeriodicSubstitution p τ a₀) :
    ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (H.coordinates a)).det‖ = 1 :=
  norm_det_eq_one_of_near_shearMatrix _ a₀ (fun m => constantCoeff (H.decompSequence m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (norm_nonneg _) H.lt
    (fun a b => H.isInt_coordinates a _)
    (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (H.isInt_decompSequence m 1 hp.out.one_lt))
    (fun a b => H.norm_linearCoeff_coordinates_sub_shearMatrix_le a b)

lemma IsSmallPeriodicSubstitution.norm_constantCoeff_jacobian_eq_one (H : IsSmallPeriodicSubstitution p τ a₀) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian H.coordinates)‖ = 1 := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  convert H.norm_det_linearPart_eq_one using 3
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma IsSmallPeriodicSubstitution.isAutFixingOrigin_coordinates (H : IsSmallPeriodicSubstitution p τ a₀) : Desingularization.SemistableReduction.UniversalPolydiscs.IsAutFixingOrigin H.coordinates :=
  ⟨⟨fun m => ⟨H.isInt_coordinates m, by rw [H.constantCoeff_coordinates]; simp⟩, H.norm_constantCoeff_jacobian_eq_one⟩, H.constantCoeff_coordinates⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsSmallPeriodicSubstitution.isAdmissible_coordinates (H : IsSmallPeriodicSubstitution p τ a₀) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖constantCoeff (τ a₀)‖ H.coordinates := fun m =>
  ⟨H.isInt_coordinates m, by rw [H.constantCoeff_coordinates, norm_zero]; exact norm_nonneg _⟩

lemma IsSmallPeriodicSubstitution.comp_comp_coordinates_eq_comp_translation (H : IsSmallPeriodicSubstitution p τ a₀) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a₀ (constantCoeff (τ a₀))) F) := by
  have h0 := norm_nonneg (constantCoeff (τ a₀))
  have hT := isAdmissible_translation a₀ (constantCoeff (τ a₀)) H.lt.le
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissible H.isAdmissible_coordinates h0 H.lt hF, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissible_coordinates hT h0 H.lt hF]
  congr 1; funext m
  rw [H.comp_coordinates_eq_add m]
  unfold translation
  split_ifs
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add H.isAdmissible_coordinates h0 H.lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
  · rw [add_zero, add_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma constantCoeff_comp_eq_zero {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : ∀ m, constantCoeff (v m) = 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : constantCoeff g = 0) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp v g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, tsum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff_apply, hg, zero_mul]
  · intro I hI
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst hv I 0 (by
      rw [map_zero]; exact Nat.pos_of_ne_zero (fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h))), mul_zero]

theorem IsSmallPeriodicSubstitution.invariantsGeneratedBy_artinSchreierSubst (H : IsSmallPeriodicSubstitution p τ a₀) :
    Desingularization.SemistableReduction.UniversalPolydiscs.InvariantsGeneratedBy {τ} fun m => (subst H.coordinates (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ (constantCoeff (τ a₀)) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  set π := constantCoeff (τ a₀)
  have h0 := norm_nonneg π
  obtain ⟨G, hG, hvG, hGv⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero H.isInt_coordinates H.constantCoeff_coordinates H.norm_det_linearPart_eq_one
  have hG' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hG h0
  have hAS := admissible_zero_artinSchreierSubst (P := P) (p := p) a₀ hp.out.one_lt.le H.lt.le
  have hAS' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ π) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hAS h0
  have hGv' : ∀ {Y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Y → Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates Y) = Y := fun hY => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hG' H.isAdmissible_coordinates h0 H.lt hY]
    have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (H.coordinates m)) = fun m => X m := funext hGv
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  have hw : ∀ m, subst H.coordinates (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ π m) :=
    fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst H.constantCoeff_coordinates _).symm
  have hw0 : ∀ m, constantCoeff (subst H.coordinates (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 0 := fun m => by
    rw [hw]; exact constantCoeff_comp_eq_zero H.constantCoeff_coordinates (constantCoeff_artinSchreierSubst a₀ π m)
  have hwA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (fun m => subst H.coordinates (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => by
    refine ⟨?_, by rw [hw0, norm_zero]; exact h0⟩
    show Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst H.coordinates (Desingularization.SemistableReduction.UniversalPolydiscs.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    rw [hw]
    exact fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp H.isAdmissible_coordinates h0 H.lt.le ⟨1, (hAS m).1⟩) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le H.isAdmissible_coordinates h0 H.lt.le ⟨1, (hAS m).1⟩).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hAS m).1))
  intro f hf
  constructor
  · intro hinv
    have hτf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f = f := hinv τ rfl
    set F := Desingularization.NonarchimedeanAnalysis.Polydisc.comp G f
    have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hG' h0 H.lt.le hf
    have hfF : f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates F := by
      show f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G f)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissible_coordinates hG' h0 H.lt hf]
      have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (G m)) = fun m => X m := funext hvG
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    have hFt : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a₀ π) F = F := by
      have e1 := H.comp_comp_coordinates_eq_comp_translation hFb
      rw [← hfF, hτf] at e1
      have := congrArg (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G) e1
      rw [hGv' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissible_translation a₀ π H.lt.le) h0 H.lt.le hFb)] at this
      exact this.symm
    obtain ⟨g, hg, hFg⟩ := (comp_translation_eq_self_iff a₀ π H.ne H.lt hFb).1 hFt
    refine ⟨g, hg, ?_⟩
    rw [hfF, hFg, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_artinSchreierSubst a₀ π), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissible_coordinates hAS' h0 H.lt hg,
      ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0]
    congr 1; funext m; exact (hw m).symm
  · rintro ⟨g, hg, rfl⟩ δ hδ
    rw [Set.mem_singleton_iff] at hδ; subst hδ
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissible hwA h0 H.lt hg]
    congr 1; funext m
    rw [hw, H.comp_comp_coordinates_eq_comp_translation ⟨1, (hAS m).1⟩, comp_translation_artinSchreierSubst a₀ π H.lt m]

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

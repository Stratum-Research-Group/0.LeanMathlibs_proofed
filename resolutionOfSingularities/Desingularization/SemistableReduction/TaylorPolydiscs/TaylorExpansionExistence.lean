import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorSubstitutionRingHom
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev boundedInclusion (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val.toRingHom

noncomputable def liftToBounded (F : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hF : ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K F)) :
    MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  fun K => ⟨coeff K F, hF K⟩

lemma map_boundedInclusion_liftToBounded (F : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hF : ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K F)) :
    map (boundedInclusion j P) (liftToBounded F hF) = F := by
  ext K; rfl

lemma coeff_liftToBounded (F : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hF : ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K F))
    (K : Fin j →₀ ℕ) : ((coeff K (liftToBounded F hF) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeff K F := rfl

theorem exists_isTaylorExpansionInCoords (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    ∃ T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsTaylorExpansionInCoords β T ∧
      ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := by
  classical
  have hEb : ∀ m K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorRingHom (β m) - C (β m))) := by
    intro m K
    rw [map_sub, coeff_C]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBdd_coeff_taylorRingHom (hb m) K) ?_
    split_ifs
    · exact hb m
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  set EO : Fin j → MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := fun m => liftToBounded _ (hEb m) with hEO
  have hE0 : ∀ m, constantCoeff (EO m) = 0 := by
    intro m; apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, hEO, coeff_liftToBounded, coeff_zero_eq_constantCoeff_apply,
      map_sub, constantCoeff_taylorRingHom, constantCoeff_C, sub_self]; rfl
  set AO : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun m l => coeff (Finsupp.single l 1) (EO m) with hAO
  have hAv : ∀ m l, boundedInclusion j P (AO m l) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m) := by
    intro m l
    show ((coeff (Finsupp.single l 1) (EO m) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [hEO, coeff_liftToBounded, map_sub, coeff_single_one_taylorRingHom, coeff_C, if_neg, sub_zero]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hdetv : boundedInclusion j P AO.det = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
    rw [RingHom.map_det]
    congr 1
    ext m l; rw [RingHom.mapMatrix_apply, Matrix.map_apply, hAv]; rfl
  have hdet : IsUnit AO.det := by
    have hbj : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := ⟨_, hJ.2⟩
    have : AO.det = ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β, hbj⟩ := Subtype.ext hdetv
    rw [this]; exact isUnit_bounded hJ hbj
  have hAB : AO * AO⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  obtain ⟨hε1, -, hε3⟩ := UniversalPolydiscFibers.formalInverse_spec (A := AO) hE0 (fun m l => rfl) hAB
  set εO := UniversalPolydiscFibers.formalInverse EO AO AO⁻¹
  have hεO0 : ∀ m, constantCoeff (εO m) = 0 := fun m => UniversalPolydiscFibers.isOrderAtLeast_one_iff.1 (hε1 m)
  have hsO : HasSubst εO := hasSubst_of_constantCoeff_zero hεO0
  set ε : Fin j → MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => map (boundedInclusion j P) (εO m) with hεdef
  have hε0 : ∀ m, constantCoeff (ε m) = 0 := fun m => by
    rw [hεdef]; simp only [constantCoeff_map, hεO0 m, map_zero]
  have hs : HasSubst ε := hasSubst_of_constantCoeff_zero hε0
  have hsE : ∀ m, subst ε (taylorRingHom (β m) - C (β m)) = X m := by
    intro m
    have := congrArg (map (boundedInclusion j P)) (hε3 m)
    rw [map_subst hsO, map_X] at this
    rw [← this, hEO, map_boundedInclusion_liftToBounded]
  refine ⟨{ toRingHom := (substRingHom hs).comp taylorRingHom, commutes' := fun c => ?_ }, ⟨?_, ?_⟩, ?_⟩
  · show (substRingHom hs) (taylorRingHom (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c)) = _
    rw [substRingHom_apply]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, taylorRingHom_C, subst_C_eq_C hs]
    ext K I
    simp [MvPowerSeries.algebraMap_apply, coeff_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  · intro f
    show constantCoeff ((substRingHom hs) (taylorRingHom f)) = f
    rw [substRingHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero hs hε0, constantCoeff_taylorRingHom]
  · intro m
    show (substRingHom hs) (taylorRingHom (β m)) = _
    have e : taylorRingHom (β m) = C (β m) + (taylorRingHom (β m) - C (β m)) := by ring
    rw [e, map_add, substRingHom_apply, substRingHom_apply, subst_C_eq_C hs, hsE]
  · intro f hf K
    show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K ((substRingHom hs) (taylorRingHom f)))
    rw [substRingHom_apply, coeff_subst hs]
    have hfin : (Function.support fun d : Fin j →₀ ℕ => coeff d (taylorRingHom f) •
        coeff K (d.prod fun s e => ε s ^ e)).Finite := coeff_subst_finite hs _ K
    rw [finsum_eq_sum _ hfin]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun d _ => ?_
    rw [smul_eq_mul]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_coeff_taylorRingHom hf d) ?_
    have : (d.prod fun s e => ε s ^ e) = map (boundedInclusion j P) (d.prod fun s e => εO s ^ e) := by
      simp only [Finsupp.prod, map_prod, map_pow, hεdef]
    rw [this, coeff_map]
    exact (coeff K (d.prod fun s e => εO s ^ e)).2

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition

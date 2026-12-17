import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorSubstitution
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev ringValuation (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    bounded (Fin j) P →+* GlobalFrames.series j P := (bounded (Fin j) P).val.toRingHom

noncomputable def liftRing (F : MvPowerSeries (Fin j) (GlobalFrames.series j P)) (hF : ∀ K, IsBounded (coeff K F)) :
    MvPowerSeries (Fin j) (bounded (Fin j) P) :=
  fun K => ⟨coeff K F, hF K⟩

lemma map_liftValuationRing (F : MvPowerSeries (Fin j) (GlobalFrames.series j P)) (hF : ∀ K, IsBounded (coeff K F)) :
    map (ringValuation j P) (liftRing F hF) = F := by
  ext K; rfl

lemma coeff_liftValuationRing (F : MvPowerSeries (Fin j) (GlobalFrames.series j P)) (hF : ∀ K, IsBounded (coeff K F))
    (K : Fin j →₀ ℕ) : ((coeff K (liftRing F hF) : bounded (Fin j) P) : GlobalFrames.series j P) = coeff K F := rfl

theorem exists_taylor (β : Fin j → GlobalFrames.series j P) (hb : ∀ m, IsBounded (β m)) (hJ : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β)) :
    ∃ T : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j) (GlobalFrames.series j P), IsBoundedTaylorSeries β T ∧
      ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f)) := by
  classical
  have hEb : ∀ m K, IsBounded (coeff K (taylor (β m) - C (β m))) := by
    intro m K
    rw [map_sub, coeff_C]
    refine hasBoundedCoeffs_sub (isBounded_coeff_taylor (hb m) K) ?_
    split_ifs
    · exact hb m
    · exact hasBoundedCoeffs_zero
  set EO : Fin j → MvPowerSeries (Fin j) (bounded (Fin j) P) := fun m => liftRing _ (hEb m) with hEO
  have hE0 : ∀ m, constantCoeff (EO m) = 0 := by
    intro m; apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, hEO, coeff_liftValuationRing, coeff_zero_eq_constantCoeff_apply,
      map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]; rfl
  set AO : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun m l => coeff (Finsupp.single l 1) (EO m) with hAO
  have hAv : ∀ m l, ringValuation j P (AO m l) = pairing l (β m) := by
    intro m l
    show ((coeff (Finsupp.single l 1) (EO m) : bounded (Fin j) P) : GlobalFrames.series j P) = _
    rw [hEO, coeff_liftValuationRing, map_sub, coeff_single_taylor, coeff_C, if_neg, sub_zero]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hdetv : ringValuation j P AO.det = GlobalFrames.jacobian β := by
    rw [RingHom.map_det]
    congr 1
    ext m l; rw [RingHom.mapMatrix_apply, Matrix.map_apply, hAv]; rfl
  have hdet : IsUnit AO.det := by
    have hbj : IsBounded (GlobalFrames.jacobian β) := ⟨_, hJ.2⟩
    have : AO.det = ⟨GlobalFrames.jacobian β, hbj⟩ := Subtype.ext hdetv
    rw [this]; exact isUnit_of_isBounded hJ hbj
  have hAB : AO * AO⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  obtain ⟨hε1, -, hε3⟩ := FiberBaseChange.subst_substInverse (A := AO) hE0 (fun m l => rfl) hAB
  set εO := FiberBaseChange.inverse EO AO AO⁻¹
  have hεO0 : ∀ m, constantCoeff (εO m) = 0 := fun m => FiberBaseChange.order_eq_one_iff.1 (hε1 m)
  have hsO : HasSubst εO := hasSubst_of_constantCoeff_zero hεO0
  set ε : Fin j → MvPowerSeries (Fin j) (GlobalFrames.series j P) := fun m => map (ringValuation j P) (εO m) with hεdef
  have hε0 : ∀ m, constantCoeff (ε m) = 0 := fun m => by
    rw [hεdef]; simp only [constantCoeff_map, hεO0 m, map_zero]
  have hs : HasSubst ε := hasSubst_of_constantCoeff_zero hε0
  have hsE : ∀ m, subst ε (taylor (β m) - C (β m)) = X m := by
    intro m
    have := congrArg (map (ringValuation j P)) (hε3 m)
    rw [map_subst hsO, map_X] at this
    rw [← this, hEO, map_liftValuationRing]
  refine ⟨{ toRingHom := (substitution hs).comp taylor, commutes' := fun c => ?_ }, ⟨?_, ?_⟩, ?_⟩
  · show (substitution hs) (taylor (algebraMap P (GlobalFrames.series j P) c)) = _
    rw [substHom_apply]
    rw [algebraMap_powerSeries, taylor_C, subst_C hs]
    ext K I
    simp [MvPowerSeries.algebraMap_apply, coeff_C, algebraMap_powerSeries]
  · intro f
    show constantCoeff ((substitution hs) (taylor f)) = f
    rw [substHom_apply, constantCoeff_subst_zero hs hε0, constantCoeff_taylor]
  · intro m
    show (substitution hs) (taylor (β m)) = _
    have e : taylor (β m) = C (β m) + (taylor (β m) - C (β m)) := by ring
    rw [e, map_add, substHom_apply, substHom_apply, subst_C hs, hsE]
  · intro f hf K
    show IsBounded (coeff K ((substitution hs) (taylor f)))
    rw [substHom_apply, coeff_subst hs]
    have hfin : (Function.support fun d : Fin j →₀ ℕ => coeff d (taylor f) •
        coeff K (d.prod fun s e => ε s ^ e)).Finite := coeff_subst_finite hs _ K
    rw [finsum_eq_sum _ hfin]
    refine hasBoundedCoeffs_sum _ _ fun d _ => ?_
    rw [smul_eq_mul]
    refine hasBoundedCoeffs_mul (isBounded_coeff_taylor hf d) ?_
    have : (d.prod fun s e => ε s ^ e) = map (ringValuation j P) (d.prod fun s e => εO s ^ e) := by
      simp only [Finsupp.prod, map_prod, map_pow, hεdef]
    rw [this, coeff_map]
    exact (coeff K (d.prod fun s e => εO s ^ e)).2

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.ResidueAlgebraicIndependence
open scoped NNReal Topology
open MvPowerSeries Filter

universe u

namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem supNorm_le_supNorm_sum_mul_prod_taylor_pow (hp : 0 < p) (hTP : TaylorPointsDetermined k p) (hRF : RestrictionIsometricRingHom k p)
    (T : SettingWithHull p η n n' j m) (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hyS : ∀ l, y l ∈ Submodule.span T.K' (Set.range T.H.ex)) (hyI : ∀ l, CoeffNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (Y : Fin m → T.KK) (hY : ∀ l, T.restrictTaylor (Y l) = y l) (E : BigIsometricExtension k P)
    (s : Finset (Fin m →₀ ℕ)) (c : (Fin m →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I))
    (I₀ : Fin m →₀ ℕ) (hI₀ : I₀ ∈ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c I₀) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ J ∈ s, subst (fun i => map (E.i : P →+* E.Q) (T.st i)) (c J) *
      ∏ l, map (E.i : P →+* E.Q) (T.taylor (Y l)) ^ J l) := by
  classical
  letI := sumLinearOrder n n'
  have hbig := E.big
  haveI : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  haveI : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E.Q)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hon := hbig.onto
  set ι : P →+* E.Q := (E.i : P →+* E.Q) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := E.iso
  obtain ⟨hRadd, hRbdd, hRK', -, -⟩ := hRF K P η n n' j m T
  have hTPT := hTP K P η n n' j T.toUltrametricSetting T.big E
  set st' : Fin j → MvPowerSeries (Fin n ⊕ Fin n') E.Q := fun i => map ι (T.st i) with hst'
  have htayI : ∀ (x : T.KK) I, ‖coeff I (map ι (T.taylor x))‖ ≤ ‖(x : P)‖ := fun x I => by
    rw [coeff_map, hι]; exact T.norm_coeff_taylor_le x I
  have htayB : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (T.taylor x)) := fun x => ⟨_, htayI x⟩
  have htayC : ∀ x : T.KK, constantCoeff (map ι (T.taylor x)) = ι x := fun x => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor]
  have hstE : ∀ i, st' i = map ι (T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩) - C (ι (T.u i)) := fun i => by
    simp only [hst', T.st_eq, map_sub, map_C]
  have hst0 : ∀ i, constantCoeff (st' i) = 0 := fun i => by
    rw [hstE, map_sub, htayC, constantCoeff_C, sub_self]
  have hst1 : ∀ i, IsIntegralSeries (st' i) := fun i I => by
    rw [hstE, map_sub, coeff_C]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, htayC, sub_self, norm_zero]; exact zero_le_one
    · rw [sub_zero]
      exact (htayI _ I).trans ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ J ∈ s, subst st' (c J) * ∏ l, map ι (T.taylor (Y l)) ^ J l) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _)
  refine le_of_forall_lt fun ρ hρ => ?_
  obtain ⟨z, hz, hzρ⟩ := exists_lt_norm_evalTsum_of_lt_supNorm hon (hc I₀) hρ
  obtain ⟨a, ha, haz⟩ := T.st_surj E z hz
  obtain ⟨g, hg, hga⟩ := hTPT.1 a ha
  have hgn := norm_map_of_trivialOnGraded hg
  have hgsn : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hgn, AlgEquiv.apply_symm_apply]
  set d : (Fin m →₀ ℕ) → E.Q := fun J => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (c J)) with hd
  set yQ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun l => map ι (y l) with hyQ
  have hyQI : ∀ l, IsIntegralSeries (yQ l) := fun l I => by rw [hyQ, coeff_map, hι]; exact hyI l I
  set Gd : MvPolynomial (Fin m) E.Q := ∑ J ∈ s, MvPolynomial.monomial J (d J) with hGd
  have hGd0 : MvPolynomial.coeff I₀ Gd = d I₀ := by
    simp only [hGd, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      if_pos hI₀]
  have hind' := norm_coeff_le_supNorm_aeval_map ι hι y (fun l => isRestricted_of_mem_span_expansion T (hyS l)) hyI hind Gd I₀
  rw [hGd0, hd, hgsn] at hind'
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval yQ Gd) := hasBoundedCoeffs_aeval (fun l => hasBoundedCoeffs_of_isIntegralSeries (hyQI l)) Gd
  obtain ⟨ζ, hζ, hζρ⟩ := exists_lt_norm_evalTsum_of_lt_supNorm hon hGb (lt_of_lt_of_le hzρ hind')
  obtain ⟨r, hr0, hr1, hrζ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hζ
  obtain ⟨ra, hra0, hra1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hresI : ∀ (x : T.KK) I, ‖coeff I (map ι (T.restrictTaylor x))‖ ≤ ‖(x : P)‖ := fun x I => by
    rw [coeff_map, hι]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hRbdd x).1 I).trans (le_of_eq (hRbdd x).2.2)
  have hresB : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (T.restrictTaylor x)) := fun x => ⟨_, hresI x⟩
  have hresK : ∀ x : T.KK, x.1 ∈ T.K' → Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) = ι x := fun x hx => by
    rw [hRK' x hx, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  let ψ : T.KK →+* E.Q :=
    { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x))
      map_one' := by
        have := hresK 1 T.K'.one_mem
        simpa using this
      map_mul' := fun x x' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor (x * x'))) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) * Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x'))
        rw [(hRadd x x').2, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hζ (hresB x) (hresB x')]
      map_zero' := by
        have := hresK 0 T.K'.zero_mem
        simpa using this
      map_add' := fun x x' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor (x + x'))) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) + Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x'))
        rw [(hRadd x x').1, map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hζ (hresB x) (hresB x')] }
  have hψ : ∀ x : T.KK, ψ x = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restrictTaylor x)) := fun x => rfl
  have hψb : ∀ x : T.KK, ‖ψ x - ι x‖ ≤ ‖(x : P)‖ * r := fun x => by
    have := norm_evalTsum_sub_constantCoeff_le hr0 hr1 hrζ (norm_nonneg _) (hresI x)
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      (hRbdd x).2.1] at this
  have hgab : ∀ x : T.KK, ‖g (ι x) - ι x‖ ≤ ‖(x : P)‖ * ra := fun x => by
    have := norm_evalTsum_sub_constantCoeff_le hra0 hra1 hra (norm_nonneg _) (htayI x)
    rw [htayC] at this
    have e : g (ι x) = Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (T.taylor x)) := hga x
    rw [e]; exact this
  set φ : T.KK →+* E.Q := (g : E.Q →+* E.Q).comp ψ with hφdef
  set cc := max r ra
  have hcc : cc < 1 := max_lt hr1 hra1
  have hφb : ∀ x : T.KK, ‖φ x - E.i x‖ ≤ cc * ‖(x : P)‖ := fun x => by
    have e : φ x - E.i x = g (ψ x - ι x) + (g (ι x) - ι x) := by
      rw [map_sub]
      show g (ψ x) - ι x = g (ψ x) - g (ι x) + (g (ι x) - ι x)
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hgn]
      refine (hψb x).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · refine (hgab x).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hφt := hTPT.2 φ cc hcc hφb
  set b : Fin n ⊕ Fin n' → E.Q := fun i => φ (T.ε i) - E.i (T.ε i) with hbdef
  have hb : ∀ i, ‖b i‖ < 1 := fun i => by
    refine lt_of_le_of_lt (hφb (T.ε i)) ?_
    calc cc * ‖((T.ε i : T.KK) : P)‖ ≤ cc * 1 :=
          mul_le_mul_of_nonneg_left (norm_ambientCoords_le_one hp T.toUltrametricSetting i) (le_trans hr0 (le_max_left _ _))
      _ < 1 := by rw [mul_one]; exact hcc
  have hbt : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι (T.taylor x)) = g (ψ x) := fun x => (hφt x).symm
  have e_st : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum b (st' i) = z i := fun i => by
    have e1 : g (ι ((⟨T.u i, T.le₂ (T.u i).2⟩ : T.KK) : P)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (T.taylor ⟨T.u i, T.le₂ (T.u i).2⟩)) := hga ⟨T.u i, T.le₂ (T.u i).2⟩
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum a (st' i) = z i := haz i
    rw [← e2, hstE, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (htayB _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hbt, hψ, hresK _ (T.u i).2,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha (htayB _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← e1]
  have e_Y : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι (T.taylor (Y l))) = g (Desingularization.NonarchimedeanAnalysis.evalTsum ζ (yQ l)) := fun l => by
    rw [hbt, hψ, hY l]
  have e_c : ∀ J, Desingularization.NonarchimedeanAnalysis.evalTsum b (subst st' (c J)) = g (d J) := fun J => by
    rw [evalTsum_subst hst0 hst1 hb (hc J)]
    simp only [e_st, hd, AlgEquiv.apply_symm_apply]
  have e_F : Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ J ∈ s, subst st' (c J) * ∏ l, map ι (T.taylor (Y l)) ^ J l) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum ζ (MvPolynomial.aeval yQ Gd)) := by
    rw [evalTsum_sum hb _ _ fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _)]
    rw [(hasBoundedCoeffs_aeval_and_evalTsum_aeval hζ (fun l => hasBoundedCoeffs_of_isIntegralSeries (hyQI l)) Gd).2]
    simp only [hGd, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hasBoundedCoeffs_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _), e_c,
      evalTsum_prod hb _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hb (htayB _), e_Y, map_mul, map_prod, map_pow, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hfin := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun i => (hb i).le) _ hFb
  rw [e_F, hgn] at hfin
  exact lt_of_lt_of_le hζρ hfin

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma exists_restrictTaylor_eq_of_mem_span (hRF : RestrictionIsometricRingHom k p) (T : SettingWithHull p η n n' j m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) :
    ∃ x : T.KK, (x : P) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) ∧ T.restrictTaylor x = f := by
  obtain ⟨hRadd, -, hRK', -, -⟩ := hRF K P η n n' j m T
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨h', rfl⟩ := hg
    refine ⟨⟨η h'.1, T.L_le h'.1⟩, Subring.subset_closure (Or.inr ⟨h'.1, rfl⟩), ?_⟩
    exact T.lift_L h'.1
  | zero =>
    refine ⟨0, Subring.zero_mem _, ?_⟩
    rw [hRK' 0 T.K'.zero_mem]; simp
  | add g g' _ _ hg hg' =>
    obtain ⟨x, hx, rfl⟩ := hg
    obtain ⟨x', hx', rfl⟩ := hg'
    exact ⟨x + x', Subring.add_mem _ hx hx', (hRadd x x').1⟩
  | smul c g _ hg =>
    obtain ⟨x, hx, rfl⟩ := hg
    refine ⟨⟨(c : P), T.le₂ c.2⟩ * x, Subring.mul_mem _ (Subring.subset_closure (Or.inl c.2)) hx, ?_⟩
    rw [(hRadd _ _).2, hRK' _ c.2, Subfield.smul_def, MvPowerSeries.smul_eq_C_mul]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} [LinearOrder (Fin n ⊕ Fin n')]

set_option maxHeartbeats 1000000 in
theorem eq_zero_of_aeval_residue_eq_zero (hp : 0 < p) (hTP : TaylorPointsDetermined k p) (hRF : RestrictionIsometricRingHom k p)
    (T : SettingWithHull p η n n' j m) (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hyS : ∀ l, y l ∈ Submodule.span T.K' (Set.range T.H.ex)) (hyI : ∀ l, CoeffNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (Y : Fin m → T.KK) (hY : ∀ l, T.restrictTaylor (Y l) = y l) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1) (E : BigIsometricExtension k P)
    (pB : MvPolynomial (Fin m) (substResidueClosure T.toUltrametricSetting E hp))
    (h0 : MvPolynomial.aeval (fun l => residue T.toUltrametricSetting E (Y l)) pB = 0) : pB = 0 := by
  classical
  set s := pB.support
  obtain ⟨d, hdS, hd0, hd⟩ := exists_mul_mem_of_mem_subfieldClosure (substResidueSubring T.toUltrametricSetting E hp) s
    (fun I => ((MvPolynomial.coeff I pB : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q))
    (fun I _ => (MvPolynomial.coeff I pB).2)
  have hch : ∀ I, ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, IsIntegralSeries f ∧ (I ∈ s → ∃ hf : IsIntegralSeries f,
      reduction _ _ ⟨subst (extendedSubstSeries T.toUltrametricSetting E) f, isIntegralSeries_subst_extendedSubstSeries _ _ hp hf⟩ = d * ((MvPolynomial.coeff I pB : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q)) := by
    intro I
    by_cases hI : I ∈ s
    · obtain ⟨f, hf, he⟩ := hd I hI
      exact ⟨f, hf, fun _ => ⟨hf, he⟩⟩
    · exact ⟨0, fun J => by simp, fun h => absurd h hI⟩
  choose c hcI hce using hch
  have hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I) := fun I => ⟨1, hcI I⟩
  have hYint : ∀ l, IsIntegralSeries (taylorOverExtension T.toUltrametricSetting E (Y l)) := fun l => isIntegralSeries_taylorOverExtension _ _ (hYn l)
  have hsqI : ∀ I, IsIntegralSeries (subst (extendedSubstSeries T.toUltrametricSetting E) (c I)) := fun I => isIntegralSeries_subst_extendedSubstSeries _ _ hp (hcI I)
  set G : MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    ∑ I ∈ s, subst (extendedSubstSeries T.toUltrametricSetting E) (c I) * ∏ l, taylorOverExtension T.toUltrametricSetting E (Y l) ^ I l with hG
  set Gi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q :=
    ∑ I ∈ s, (⟨_, hsqI I⟩ : integralSeriesSubring _ _) * ∏ l, (⟨_, hYint l⟩ : integralSeriesSubring _ _) ^ I l with hGi
  have hGG : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = G := by
    rw [hGi, hG, ← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
  have key : reduction _ _ Gi = d * MvPolynomial.aeval (fun l => residue T.toUltrametricSetting E (Y l)) pB := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, hGi, map_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [map_mul, map_prod, ← mul_assoc]
    have e1 : reduction _ _ ⟨subst (extendedSubstSeries T.toUltrametricSetting E) (c I), hsqI I⟩ = d * ((MvPolynomial.coeff I pB : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) := by
      obtain ⟨hf, he⟩ := hce I hI; exact he
    refine congrArg₂ (· * ·) (e1.trans rfl) (Finset.prod_congr rfl fun l _ => ?_)
    rw [map_pow, residue_eq_reduction _ _ (hYn l)]
  rw [h0, mul_zero, reduction_eq_zero_iff, hGG] at key
  have hsmall : ∀ I ∈ s, Desingularization.NonarchimedeanAnalysis.supNorm (c I) < 1 := fun I hI =>
    lt_of_le_of_lt (supNorm_le_supNorm_sum_mul_prod_taylor_pow hp hTP hRF T y hyS hyI hind Y hY E s c hc I hI) key
  refine MvPolynomial.ext _ _ fun I => ?_
  rw [MvPolynomial.coeff_zero_apply]
  by_cases hI : I ∈ s
  · obtain ⟨hf, he⟩ := hce I hI
    have hz : reduction _ _ ⟨subst (extendedSubstSeries T.toUltrametricSetting E) (c I), isIntegralSeries_subst_extendedSubstSeries _ _ hp hf⟩ = 0 := by
      rw [reduction_eq_zero_iff]
      exact lt_of_le_of_lt (supNorm_subst_le _ (constantCoeff_extendedSubstSeries _ _) (isIntegralSeries_extendedSubstSeries _ _ hp) (hc I)) (hsmall I hI)
    have h2 : d * ((MvPolynomial.coeff I pB : substResidueClosure T.toUltrametricSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = 0 :=
      he.symm.trans hz
    have h3 := (mul_eq_zero.1 h2).resolve_left hd0
    exact_mod_cast h3
  · exact MvPolynomial.notMem_support_iff.1 hI

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

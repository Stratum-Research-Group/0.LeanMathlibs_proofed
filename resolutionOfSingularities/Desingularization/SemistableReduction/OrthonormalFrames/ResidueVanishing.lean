import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.SeriesResidue
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section

lemma exists_common_denominator {F : Type*} [Field F] (S : Subring F) {ι : Type*} (s : Finset ι) (w : ι → F)
    (hw : ∀ i ∈ s, w i ∈ Subfield.closure (S : Set F)) : ∃ d ∈ S, d ≠ 0 ∧ ∀ i ∈ s, d * w i ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, fun i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨d, hdS, hd0, hd⟩ := ih fun i hi => hw i (Finset.mem_insert_of_mem hi)
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hw a (Finset.mem_insert_self _ _))
    rw [Subring.closure_eq] at hy hz
    by_cases hz0 : z = 0
    · refine ⟨d, hdS, hd0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, hz0, div_zero, mul_zero]; exact S.zero_mem
      · exact hd i hi
    · refine ⟨d * z, S.mul_mem hdS hz, mul_ne_zero hd0 hz0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ hz0]; exact S.mul_mem hdS hy
      · rw [mul_comm d z, mul_assoc]; exact S.mul_mem hz (hd i hi)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma exists_restriction_eq_of_mem_span (hRF : RestrictionIsometric k p) (hess : Algebra.EssFiniteType k K) (T : HullSetting p η n n' j m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) :
    ∃ x : T.KK, (x : P) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) ∧ T.restriction x = f := by
  obtain ⟨hRadd, -, hRK', -, -⟩ := hRF K P η n n' j m T hess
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
theorem eq_zero_of_aeval_residue_eq_zero (hp : 0 < p) (hTP : TaylorPoints k p) (hRF : RestrictionIsometric k p)
    (hess : Algebra.EssFiniteType k K) (T : HullSetting p η n n' j m) (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hyS : ∀ l, y l ∈ Submodule.span T.K' (Set.range T.H.ex)) (hyI : ∀ l, CoeffsNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (Y : Fin m → T.KK) (hY : ∀ l, T.restriction (Y l) = y l) (hYn : ∀ l, ‖(Y l : P)‖ ≤ 1) (E : BigIsometricExtension k P)
    (pB : MvPolynomial (Fin m) (residueBaseSubfield T.toTangentSetting E hp))
    (h0 : MvPolynomial.aeval (fun l => residue T.toTangentSetting E (Y l)) pB = 0) : pB = 0 := by
  classical
  set s := pB.support
  obtain ⟨d, hdS, hd0, hd⟩ := exists_common_denominator (residueSubstSubring T.toTangentSetting E hp) s
    (fun I => ((MvPolynomial.coeff I pB : residueBaseSubfield T.toTangentSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q))
    (fun I _ => (MvPolynomial.coeff I pB).2)
  have hch : ∀ I, ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, HasCoeffNormLeOne f ∧ (I ∈ s → ∃ hf : HasCoeffNormLeOne f,
      reduction _ _ ⟨subst (substSeries T.toTangentSetting E) f, hasCoeffNormLeOne_subst_substSeries _ _ hp hf⟩ = d * ((MvPolynomial.coeff I pB : residueBaseSubfield T.toTangentSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q)) := by
    intro I
    by_cases hI : I ∈ s
    · obtain ⟨f, hf, he⟩ := hd I hI
      exact ⟨f, hf, fun _ => ⟨hf, he⟩⟩
    · exact ⟨0, fun J => by simp, fun h => absurd h hI⟩
  choose c hcI hce using hch
  have hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I) := fun I => ⟨1, hcI I⟩
  have hYint : ∀ l, HasCoeffNormLeOne (taylorMap T.toTangentSetting E (Y l)) := fun l => hasCoeffNormLeOne_taylorMap _ _ (hYn l)
  have hsqI : ∀ I, HasCoeffNormLeOne (subst (substSeries T.toTangentSetting E) (c I)) := fun I => hasCoeffNormLeOne_subst_substSeries _ _ hp (hcI I)
  set G : MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
    ∑ I ∈ s, subst (substSeries T.toTangentSetting E) (c I) * ∏ l, taylorMap T.toTangentSetting E (Y l) ^ I l with hG
  set Gi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q :=
    ∑ I ∈ s, (⟨_, hsqI I⟩ : integralSeriesSubring _ _) * ∏ l, (⟨_, hYint l⟩ : integralSeriesSubring _ _) ^ I l with hGi
  have hGG : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = G := by
    rw [hGi, hG, ← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
    simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
  have key : reduction _ _ Gi = d * MvPolynomial.aeval (fun l => residue T.toTangentSetting E (Y l)) pB := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, hGi, map_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [map_mul, map_prod, ← mul_assoc]
    have e1 : reduction _ _ ⟨subst (substSeries T.toTangentSetting E) (c I), hsqI I⟩ = d * ((MvPolynomial.coeff I pB : residueBaseSubfield T.toTangentSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) := by
      obtain ⟨hf, he⟩ := hce I hI; exact he
    refine congrArg₂ (· * ·) (e1.trans rfl) (Finset.prod_congr rfl fun l _ => ?_)
    rw [map_pow, residue_eq_reduction_taylorMap _ _ (hYn l)]
  rw [h0, mul_zero, reduction_eq_zero_iff, hGG] at key
  have hsmall : ∀ I ∈ s, Desingularization.NonarchimedeanAnalysis.supNorm (c I) < 1 := fun I hI =>
    lt_of_le_of_lt (supN_le_supN_sum_subst_mul_prod_taylor_pow hp hTP hRF hess T y hyS hyI hind Y hY E s c hc I hI) key
  refine MvPolynomial.ext _ _ fun I => ?_
  rw [MvPolynomial.coeff_zero_apply]
  by_cases hI : I ∈ s
  · obtain ⟨hf, he⟩ := hce I hI
    have hz : reduction _ _ ⟨subst (substSeries T.toTangentSetting E) (c I), hasCoeffNormLeOne_subst_substSeries _ _ hp hf⟩ = 0 := by
      rw [reduction_eq_zero_iff]
      exact lt_of_le_of_lt (supN_subst_le _ (constantCoeff_substSeries _ _) (hasCoeffNormLeOne_substSeries _ _ hp) (hc I)) (hsmall I hI)
    have h2 : d * ((MvPolynomial.coeff I pB : residueBaseSubfield T.toTangentSetting E hp) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) = 0 :=
      he.symm.trans hz
    have h3 := (mul_eq_zero.1 h2).resolve_left hd0
    exact_mod_cast h3
  · exact MvPolynomial.notMem_support_iff.1 hI

end

end Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials

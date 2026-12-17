import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.PowerSeriesIntegerLift
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_apply_of_inG {k : Type u} [Field k] [Algebra k Q] {g : Q ≃ₐ[k] Q} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : Q) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (g x - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (x - g x) (g x)
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_total ‖g x - x‖ ‖g x‖ with h' | h'
    · rwa [max_eq_right h'] at this
    · rw [max_eq_left h'] at this; linarith

lemma isBdd_aeval {m : ℕ} {y : Fin m → MvPowerSeries σ Q} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (y l))
    (G : MvPolynomial (Fin m) Q) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c
  | add p q hp hq => rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp (hy l)

variable [CompleteSpace Q] [LinearOrder σ] [Finite σ]

lemma evalAt_sum {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hf a)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

lemma evalAt_prod {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∏ i ∈ s, f i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hf a)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun i _ => hf i), ih]

lemma norm_evalAt_sub_constantCoeff_le {b : σ → Q} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hb : ∀ m, ‖b m‖ ≤ r)
    {f : MvPowerSeries σ Q} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum b f - constantCoeff f‖ ≤ B * r := by
  classical
  have hb' : ∀ m, ‖b m‖ < 1 := fun m => lt_of_le_of_lt (hb m) hr1
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨B, hf⟩
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum b f - constantCoeff f = Desingularization.NonarchimedeanAnalysis.evalTsum b (f - C (constantCoeff f)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' hfb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e]
  have := norm_evalAt_le_mul_pow_of_coeff_eq_zero hr0 hr1.le hb hB (g := f - C (constantCoeff f)) (N := 1) (fun I => by
      rw [map_sub, coeff_C]; split_ifs with h
      · rw [h, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]; exact hB
      · rw [sub_zero]; exact hf I) (fun I hI => by
      have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
      rw [this, map_sub, coeff_C, if_pos rfl, coeff_zero_eq_constantCoeff_apply, sub_self])
  simpa using this

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

def linearOrderSum (n n' : ℕ) : LinearOrder (Fin n ⊕ Fin n') :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

lemma isRestr_of_mem_span_expansion (T : HullSetting p η n n' j m) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact T.H.restr h
  | zero => exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_zero
  | add x y _ _ hx hy => exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_add hx hy
  | smul a x _ hx => exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_smul (a : P) hx

lemma norm_ambientCoords_le_one (hp : 0 < p) (T : TangentSetting p η n n' j) (i : Fin n ⊕ Fin n') : ‖(T.ε i : P)‖ ≤ 1 :=
  (T.opbK.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i

theorem supN_le_supN_sum_subst_mul_prod_taylor_pow (hp : 0 < p) (hTP : TaylorPoints k p) (hRF : RestrictionIsometric k p)
    (hess : Algebra.EssFiniteType k K) (T : HullSetting p η n n' j m) (y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hyS : ∀ l, y l ∈ Submodule.span T.K' (Set.range T.H.ex)) (hyI : ∀ l, CoeffsNormLeOne (y l))
    (hind : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (Y : Fin m → T.KK) (hY : ∀ l, T.restriction (Y l) = y l) (E : BigIsometricExtension k P)
    (s : Finset (Fin m →₀ ℕ)) (c : (Fin m →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (hc : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I))
    (I₀ : Fin m →₀ ℕ) (hI₀ : I₀ ∈ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm (c I₀) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ J ∈ s, subst (fun i => map (E.i : P →+* E.Q) (T.st i)) (c J) *
      ∏ l, map (E.i : P →+* E.Q) (T.taylor (Y l)) ^ J l) := by
  classical
  letI := linearOrderSum n n'
  have hbig := E.big
  haveI : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  haveI : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E.Q)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hon := hbig.onto
  set ι : P →+* E.Q := (E.i : P →+* E.Q) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := E.iso
  obtain ⟨hRadd, hRbdd, hRK', -, -⟩ := hRF K P η n n' j m T hess
  have hTPT := hTP K P η n n' j T.toTangentSetting T.big E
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
  have hst1 : ∀ i, HasCoeffNormLeOne (st' i) := fun i I => by
    rw [hstE, map_sub, coeff_C]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, htayC, sub_self, norm_zero]; exact zero_le_one
    · rw [sub_zero]
      exact (htayI _ I).trans ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ J ∈ s, subst st' (c J) * ∏ l, map ι (T.taylor (Y l)) ^ J l) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _)
  refine le_of_forall_lt fun ρ hρ => ?_
  obtain ⟨z, hz, hzρ⟩ := exists_norm_evalAt_gt_of_lt_supN hon (hc I₀) hρ
  obtain ⟨a, ha, haz⟩ := T.st_surj E z hz
  obtain ⟨g, hg, hga⟩ := hTPT.1 a ha
  have hgn := norm_apply_of_inG hg
  have hgsn : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hgn, AlgEquiv.apply_symm_apply]
  set d : (Fin m →₀ ℕ) → E.Q := fun J => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum z (c J)) with hd
  set yQ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun l => map ι (y l) with hyQ
  have hyQI : ∀ l, HasCoeffNormLeOne (yQ l) := fun l I => by rw [hyQ, coeff_map, hι]; exact hyI l I
  set Gd : MvPolynomial (Fin m) E.Q := ∑ J ∈ s, MvPolynomial.monomial J (d J) with hGd
  have hGd0 : MvPolynomial.coeff I₀ Gd = d I₀ := by
    simp only [hGd, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      if_pos hI₀]
  have hind' := norm_coeff_le_supN_aeval_map ι hι y (fun l => isRestr_of_mem_span_expansion T (hyS l)) hyI hind Gd I₀
  rw [hGd0, hd, hgsn] at hind'
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval yQ Gd) := isBdd_aeval (fun l => isBdd_of_hasCoeffNormLeOne (hyQI l)) Gd
  obtain ⟨ζ, hζ, hζρ⟩ := exists_norm_evalAt_gt_of_lt_supN hon hGb (lt_of_lt_of_le hzρ hind')
  obtain ⟨r, hr0, hr1, hrζ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hζ
  obtain ⟨ra, hra0, hra1, hra⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hresI : ∀ (x : T.KK) I, ‖coeff I (map ι (T.restriction x))‖ ≤ ‖(x : P)‖ := fun x I => by
    rw [coeff_map, hι]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hRbdd x).1 I).trans (le_of_eq (hRbdd x).2.2)
  have hresB : ∀ x : T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (T.restriction x)) := fun x => ⟨_, hresI x⟩
  have hresK : ∀ x : T.KK, x.1 ∈ T.K' → Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x)) = ι x := fun x hx => by
    rw [hRK' x hx, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  let ψ : T.KK →+* E.Q :=
    { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x))
      map_one' := by
        have := hresK 1 T.K'.one_mem
        simpa using this
      map_mul' := fun x x' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction (x * x'))) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x)) * Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x'))
        rw [(hRadd x x').2, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hζ (hresB x) (hresB x')]
      map_zero' := by
        have := hresK 0 T.K'.zero_mem
        simpa using this
      map_add' := fun x x' => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction (x + x'))) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x)) + Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x'))
        rw [(hRadd x x').1, map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hζ (hresB x) (hresB x')] }
  have hψ : ∀ x : T.KK, ψ x = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (map ι (T.restriction x)) := fun x => rfl
  have hψb : ∀ x : T.KK, ‖ψ x - ι x‖ ≤ ‖(x : P)‖ * r := fun x => by
    have := norm_evalAt_sub_constantCoeff_le hr0 hr1 hrζ (norm_nonneg _) (hresI x)
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      (hRbdd x).2.1] at this
  have hgab : ∀ x : T.KK, ‖g (ι x) - ι x‖ ≤ ‖(x : P)‖ * ra := fun x => by
    have := norm_evalAt_sub_constantCoeff_le hra0 hra1 hra (norm_nonneg _) (htayI x)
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
          mul_le_mul_of_nonneg_left (norm_ambientCoords_le_one hp T.toTangentSetting i) (le_trans hr0 (le_max_left _ _))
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
    rw [evalAt_subst hst0 hst1 hb (hc J)]
    simp only [e_st, hd, AlgEquiv.apply_symm_apply]
  have e_F : Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ J ∈ s, subst st' (c J) * ∏ l, map ι (T.taylor (Y l)) ^ J l) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum ζ (MvPolynomial.aeval yQ Gd)) := by
    rw [evalAt_sum hb _ _ fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBdd_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _)]
    rw [(isBdd_aeval_and_evalAt_aeval hζ (fun l => isBdd_of_hasCoeffNormLeOne (hyQI l)) Gd).2]
    simp only [hGd, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (isBdd_subst st' hst0 hst1 (hc J))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _), e_c,
      evalAt_prod hb _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (htayB _) _]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hb (htayB _), e_Y, map_mul, map_prod, map_pow, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hfin := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun i => (hb i).le) _ hFb
  rw [e_F, hgn] at hfin
  exact lt_of_lt_of_le hζρ hfin

end

end Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials

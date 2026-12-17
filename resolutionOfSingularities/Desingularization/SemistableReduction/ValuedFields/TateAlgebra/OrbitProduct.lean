import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.GaloisRelation
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc Pc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H))
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H))

include hK'P hKc hPc in
lemma completedBase_le_closedSubfield : Kc ≤ Pc := by
  intro x hx
  rw [← SetLike.mem_coe, hKc] at hx
  rw [← SetLike.mem_coe, hPc]
  exact closure_mono (fun z hz => (sup_le_sup_right hK'P _ : AffineSemistableModels.Rationality K' w ≤ AffineSemistableModels.Rationality P w) hz) hx

lemma monic_of_mem_factorSet {f q : Pc[X]} (h : q ∈ normalizedFactors f) : q.Monic := by
  classical
  exact (normalize_eq_self_iff_monic (ne_zero_of_mem_normalizedFactors h)).1
    (normalize_normalized_factor q h)

lemma mem_factorSet_of_dvd {f q : Pc[X]} (hf : f ≠ 0) (hq : q.Monic) (hirr : Irreducible q)
    (hdvd : q ∣ f) : q ∈ normalizedFactors f := by
  obtain ⟨q', hq', hassoc⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  rw [eq_of_monic_of_associated hq (monic_of_mem_factorSet hq') hassoc]
  exact hq'

lemma prod_coeff_mem (S : Subring H) {ι : Type*} (s : Finset ι) (f : ι → Pc[X])
    (h : ∀ q ∈ s, ∀ i, (((f q).coeff i : Pc) : H) ∈ S) (i : ℕ) :
    (((∏ q ∈ s, f q).coeff i : Pc) : H) ∈ S := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul]
    push_cast
    exact S.sum_mem fun x _ => S.mul_mem (h a (Finset.mem_insert_self _ _) _)
      (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) _)

lemma multiset_prod_coeff_mem (S : Subring H) (s : Multiset Pc[X])
    (h : ∀ q ∈ s, ∀ i, ((q.coeff i : Pc) : H) ∈ S) (i : ℕ) :
    ((s.prod.coeff i : Pc) : H) ∈ S := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.prod_zero, coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | cons a s ih =>
    rw [Multiset.prod_cons, coeff_mul]
    push_cast
    exact S.sum_mem fun x _ => S.mul_mem (h a (Multiset.mem_cons_self _ _) _)
      (ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)) _)

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = evalAt w (MvPowerSeries.map P.subtype (fc i)))

noncomputable def muPolynomial : Pc[X] := (minpoly Kc y).map (Subfield.inclusion hle)

include hy in
lemma orbitProd_monic : (muPolynomial hle y).Monic := (minpoly.monic hy).map _

lemma aeval_definingPolynomial : aeval y (muPolynomial hle y) = 0 := by
  unfold muPolynomial
  rw [aeval_def, eval₂_map]
  have : (algebraMap Pc H).comp (Subfield.inclusion hle) = algebraMap Kc H :=
    RingHom.ext fun _ => rfl
  rw [this, ← aeval_def, minpoly.aeval]

include hle hy in
lemma isIntegral_root : IsIntegral Pc y := ⟨muPolynomial hle y, orbitProd_monic hle y hy, aeval_definingPolynomial hle y⟩

lemma factor_dvd : minpoly Pc y ∣ muPolynomial hle y := minpoly.dvd Pc y (aeval_definingPolynomial hle y)

include hK'P hKc in
lemma orbitProd_invariant (g : P ≃+* P) (hg : MemGamma P K' g) :
    (muPolynomial hle y).map (hatEquiv hG Pc hPc g hg).toRingHom = muPolynomial hle y := by
  unfold muPolynomial
  rw [Polynomial.map_map]
  congr 1
  ext a
  exact congrArg Subtype.val
    (completionMap_eq_self_of_invariant hG Pc hPc g hg.1 K' hK'P hg.2 Kc hKc (Subfield.inclusion hle a) a.2)

include hfc in
lemma coeff_factor (i : ℕ) :
    (minpoly Pc y).coeff i = ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc (fc i) (hfc i).1⟩ :=
  Subtype.ext (hfc i).2.2

include hfc in
lemma coeff_twist (g : P ≃+* P) (hg : MemGamma P K' g) (i : ℕ) :
    ((minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom).coeff i =
      ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc _ (isRestricted_twist g hg.1 (fc i) (hfc i).1)⟩ := by
  rw [coeff_map]
  apply Subtype.ext
  show ((hat hG Pc hPc g ((minpoly Pc y).coeff i) : Pc) : H) =
    evalAt w (MvPowerSeries.map P.subtype (MvPowerSeries.map (g : P →+* P) (fc i)))
  rw [coeff_factor hG hPc y fc hfc i, completionMap_tateAlgebra hG Pc hPc g hg.1 (fc i) (hfc i).1]

noncomputable def orbit : Finset Pc[X] :=
  (normalizedFactors (muPolynomial hle y)).toFinset.filter
    (fun q => ∃ g, ∃ hg : MemGamma P K' g, q = (minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom)

include hK'P hKc hy in
lemma twist_mem_orbit (g : P ≃+* P) (hg : MemGamma P K' g) :
    (minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom ∈ orbit hG hPc hle y (K' := K') := by
  have hyP := isIntegral_root hle y hy
  refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 (mem_factorSet_of_dvd
    (orbitProd_monic hle y hy).ne_zero ((minpoly.monic hyP).map _) ?_ ?_), g, hg, rfl⟩
  · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (hatEquiv hG Pc hPc g hg))).2
      (minpoly.irreducible hyP)
  · have := Polynomial.map_dvd (hatEquiv hG Pc hPc g hg).toRingHom (factor_dvd hle y)
    rwa [orbitProd_invariant hG hK'P hKc hPc hle y g hg] at this

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

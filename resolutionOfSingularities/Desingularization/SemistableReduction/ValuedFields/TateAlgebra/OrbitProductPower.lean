import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.InvariantTateApproximation
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation UniqueFactorizationMonoid
open scoped Cardinal Classical

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

lemma aeval_map_algebraMap {H : Type u} [Field H] {Kc Pc : Subfield H} (hle : Kc ≤ Pc) (y : H)
    (q : Kc[X]) : aeval y (q.map (Subfield.inclusion hle)) = aeval y q := by
  rw [aeval_def, eval₂_map]
  have : (algebraMap Pc H).comp (Subfield.inclusion hle) = algebraMap Kc H := RingHom.ext fun _ => rfl
  rw [this, ← aeval_def]

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [Fact p.Prime] [CharP H p] {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H}
  (hU : HullDynamics.universalExtension.{u}) (hmaxi : HullDynamics.IsMaximallyComplete P) (hK'P : K' ≤ P) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K')
  (hcard1 : #K' < #(residue P)) (hcard2 : ℵ₀ < #(residue P)) (hG : AffineSemistableModels.GaussLemma P w)
  (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = evalAt w (MvPowerSeries.map P.subtype (fc i)))

lemma baseMinpoly_monic : (unitMu hG hPc hle y (K' := K')).Monic :=
  monic_prod_of_monic _ _ fun q hq =>
    monic_of_mem_factorSet (Multiset.mem_toFinset.1 ((mem_orbit hG hPc hle y).1 hq).1)

include hU hmaxi hK'P hsph hcard1 hcard2 hKc hy hfc in
lemma baseMinpoly_coeff_pow (i : ℕ) :
    ∃ e : ℕ, (((unitMu hG hPc hle y (K' := K')).coeff i : Pc) : H) ^ p ^ e ∈ Kc := by
  set z := (unitMu hG hPc hle y (K' := K')).coeff i
  have happ := exists_invariant_approx_tate (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc z
    (baseMinpoly_coeff_mem_tate hG hK'P hKc hPc hle y hy fc hfc i)
    (fun τ hτ => baseMinpoly_coeff_invariant hG hK'P hKc hPc hle y hy fc hfc τ hτ i)
  let _ : Algebra Kc Pc := (Subfield.inclusion hle).toAlgebra
  have hint : IsIntegral Kc z :=
    isIntegral_coeff_of_dvd (minpoly Kc y) _ (minpoly.monic hy) (baseMinpoly_monic hG hPc hle y)
      (baseMinpoly_dvd hG hK'P hKc hPc hle y hy fc hfc) i
  let f : Pc →ₐ[Kc] H := { Pc.subtype with commutes' := fun _ => rfl }
  have hintH : IsIntegral Kc (z : H) := hint.map f
  have hcl : IsClosed (Kc : Set H) := by rw [hKc]; exact isClosed_closure
  have : CompleteSpace Kc := hcl.completeSpace_coe
  have : CharP Kc p := charP_subfield Kc p
  obtain ⟨e, he⟩ := pow_mem_of_approximation (K := Kc) (H := H) (p := p) (fun c => rfl) (z : H) hintH
    (fun ε hε => by
      obtain ⟨a, ⟨e, hae⟩, ha⟩ := happ ε hε
      exact ⟨a, ⟨e, ⟨_, hae⟩, rfl⟩, ha⟩)
  obtain ⟨k, hk⟩ := he
  exact ⟨e, by rw [← hk]; exact k.2⟩

include hU hmaxi hK'P hsph hcard1 hcard2 hKc hy hfc in
lemma baseMinpoly_pow_eq : ∃ E : ℕ, ∀ i, (((unitMu hG hPc hle y (K' := K')).coeff i : Pc) : H) ^ p ^ E ∈ Kc := by
  choose e he using baseMinpoly_coeff_pow (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc
  set d := (unitMu hG hPc hle y (K' := K')).natDegree
  refine ⟨∑ i ∈ Finset.range (d + 1), e i, fun i => ?_⟩
  by_cases hi : i ≤ d
  · have hle' : e i ≤ ∑ j ∈ Finset.range (d + 1), e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← Nat.add_sub_cancel' hle', pow_add, pow_mul]
    exact Kc.pow_mem (he i) _
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), Kc.zero_mem]

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [hpf : Fact p.Prime] [hch : CharP H p] {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H}
  (hU : HullDynamics.universalExtension.{u}) (hmaxi : HullDynamics.IsMaximallyComplete P) (hK'P : K' ≤ P) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K')
  (hcard1 : #K' < #(residue P)) (hcard2 : ℵ₀ < #(residue P)) (hG : AffineSemistableModels.GaussLemma P w)
  (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = evalAt w (MvPowerSeries.map P.subtype (fc i)))
include hU hmaxi hK'P hsph hcard1 hcard2 hKc hy hfc hpf hch hPc

lemma orbitProd_dvd_pow : ∃ E : ℕ, muPolynomial hle y ∣ (unitMu hG hPc hle y (K' := K')) ^ p ^ E := by
  obtain ⟨E, hE⟩ := baseMinpoly_pow_eq (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc
  have : CharP Pc p := charP_subfield Pc p
  set ι := Subfield.inclusion hle
  set M := unitMu hG hPc hle y (K' := K')
  have hlift : M.map (iterateFrobenius Pc p E) ∈ Polynomial.lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hE n⟩, Subtype.ext rfl⟩
  obtain ⟨N, hN⟩ := (mem_lifts _).1 hlift
  have key : (expand Kc (p ^ E) N).map ι = M ^ p ^ E := by
    rw [map_expand, hN, ← map_iterateFrobenius_expand p M E, map_expand]
  have haev : aeval y (expand Kc (p ^ E) N) = 0 := by
    rw [← aeval_map_algebraMap hle y, key, map_pow,
      aeval_eq_zero_of_dvd_aeval_eq_zero (factor_dvd_baseMinpoly hG hK'P hKc hPc hle y hy fc hfc)
        (minpoly.aeval Pc y),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  refine ⟨E, ?_⟩
  rw [← key]
  exact Polynomial.map_dvd ι (minpoly.dvd Kc y haev)

lemma factorSet_mem_orbit (q : Pc[X]) (hq : q ∈ normalizedFactors (muPolynomial hle y)) :
    q ∈ orbit hG hPc hle y (K' := K') := by
  obtain ⟨E, hE⟩ := orbitProd_dvd_pow (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc
  have hqp := prime_of_normalized_factor q hq
  have h1 : q ∣ unitMu hG hPc hle y (K' := K') :=
    hqp.dvd_of_dvd_pow ((dvd_of_mem_normalizedFactors hq).trans hE)
  unfold unitMu at h1
  obtain ⟨o, ho, hqo⟩ := (hqp.dvd_finsetProd_iff _).1 h1
  have ho' := Multiset.mem_toFinset.1 ((mem_orbit hG hPc hle y).1 ho).1
  have hassoc := hqp.irreducible.associated_of_dvd (irreducible_of_normalized_factor o ho') hqo
  rw [eq_of_monic_of_associated (monic_of_mem_factorSet hq) (monic_of_mem_factorSet ho') hassoc]
  exact ho

omit hU hmaxi hK'P hsph hcard1 hcard2 hKc hfc hpf hch hPc in
lemma orbitProd_eq_prod : muPolynomial hle y = (normalizedFactors (muPolynomial hle y)).prod := by
  have hm : ((normalizedFactors (muPolynomial hle y)).prod).Monic := by
    have := monic_multiset_prod_of_monic (normalizedFactors (muPolynomial hle y)) (fun q => q)
      (fun q hq => monic_of_mem_factorSet hq)
    simpa using this
  exact (eq_of_monic_of_associated hm (orbitProd_monic hle y hy)
    (prod_normalizedFactors (orbitProd_monic hle y hy).ne_zero)).symm

lemma orbitProd_coeff_mem_tate (i : ℕ) : (((muPolynomial hle y).coeff i : Pc) : H) ∈ tateAlgebra P w hG.1 := by
  rw [orbitProd_eq_prod hle y hy]
  exact multiset_prod_coeff_mem _ _ (fun q hq j => orbit_coeff_mem_tate hG hK'P hKc hPc hle y hy fc hfc q
    (factorSet_mem_orbit (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hy fc hfc q hq) j) i

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_list_absorbing {R : Type*} [CommRing R] [IsNoetherianRing R] {α : Type*}
    (Φ : List α → Ideal R) (hmono : ∀ L L' : List α, (∀ p ∈ L, p ∈ L') → Φ L ≤ Φ L') (S : Set α) :
    ∃ L : List α, (∀ p ∈ L, p ∈ S) ∧ ∀ p ∈ S, Φ [p] ≤ Φ L := by
  have hmax := (set_has_maximal_iff_noetherian (R := R) (M := R)).mpr inferInstance
    (Φ '' {L | ∀ p ∈ L, p ∈ S}) ⟨Φ [], [], fun p hp => absurd hp List.not_mem_nil, rfl⟩
  obtain ⟨M, hM⟩ := hmax
  obtain ⟨L, hL⟩ := hM.1
  refine ⟨L, hL.1, fun p hp => ?_⟩
  have hle : Φ L ≤ Φ (p :: L) := hmono L (p :: L) (fun q hq => List.mem_cons_of_mem p hq)
  have hmem : (p :: L) ∈ {L | ∀ p ∈ L, p ∈ S} := fun q hq =>
    (List.mem_cons.mp hq).elim (fun h => h ▸ hp) (hL.1 q)
  have heq : Φ L = Φ (p :: L) := by
    by_contra hne
    refine hM.2 (Φ (p :: L)) ⟨p :: L, hmem, rfl⟩ ?_
    rw [← hL.2]
    exact lt_of_le_of_ne hle hne
  rw [heq]
  exact hmono [p] (p :: L) (fun q hq => by simp_all)

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.mem_of_coe_eq_sum {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (I : Ideal R) {ι : Type*} (s : Finset ι) (t : ι → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (ht : ∀ i ∈ s, ∃ h : t i ∈ R, (⟨t i, h⟩ : R) ∈ I) :
    ∀ x : R, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i ∈ s, t i → x ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [Finset.sum_empty] at hx
    rw [show x = 0 from Subtype.ext hx]
    exact I.zero_mem
  | insert a s ha ih =>
    intro x hx
    obtain ⟨hR, hI⟩ := ht a (Finset.mem_insert_self a s)
    have h2 : x - ⟨t a, hR⟩ ∈ I := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) _ (by
      change (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) - t a = _
      rw [hx, Finset.sum_insert ha]; ring)
    have h3 := I.add_mem h2 hI
    rwa [sub_add_cancel] at h3

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_zpow_weightTwo_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {t : K}
    (h1 : (single (2 • Pi.single D (1 : ℤ)) t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (h2 : (single (-(2 • Pi.single D (1 : ℤ))) t⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (n : ℤ) :
    (single (n • (2 • Pi.single D (1 : ℤ))) (t ^ n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have h := R.pow_mem h1 m
    rw [single_pow] at h
    rwa [natCast_zsmul, zpow_natCast]
  · have h := R.pow_mem h2 m
    rw [single_pow, smul_neg, inv_pow] at h
    rwa [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_prod_weightTwo_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hτ : ∀ D ∈ Dset, (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (w : Fin r → ℤ) (hw : ∀ D ∉ Dset, w D = 0) :
    (single (2 • w) (∏ D, τ D ^ (w D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
  classical
  have hmem : (∏ D ∈ Dset, single (w D • (2 • Pi.single D (1 : ℤ))) (τ D ^ (w D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R :=
    Subalgebra.prod_mem _ fun D hD => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_zpow_weightTwo_mem (hτ D hD).1 (hτ D hD).2 (w D)
  rw [prod_single] at hmem
  have hsum : (∑ D ∈ Dset, w D • (2 • Pi.single D (1 : ℤ))) = 2 • w := by
    funext x
    have hterm : ∀ D, (w D • (2 • Pi.single D (1 : ℤ) : Fin r → ℤ)) x = if x = D then 2 * w x else 0 := by
      intro D
      by_cases h : x = D
      · subst h; simp; ring
      · simp [h]
    rw [Finset.sum_apply, Finset.sum_congr rfl (fun D _ => hterm D), Finset.sum_ite_eq]
    split_ifs with hx
    · simp
    · rw [Pi.smul_apply, hw x hx]; simp
  have hprod : (∏ D ∈ Dset, τ D ^ (w D)) = ∏ D, τ D ^ (w D) :=
    Finset.prod_subset (Finset.subset_univ _) (fun D _ hD => by rw [hw D hD, zpow_zero])
  rwa [hsum, hprod] at hmem

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_mul_prod_mem_degreeZeroPart {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hτ : ∀ D ∈ Dset, (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (w : Fin r → ℤ) (hw : ∀ D ∉ Dset, w D = 0) (b : K) (hb : (single (2 • w) b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    (single 0 (b * ∏ D, τ D ^ (-(w D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R := by
  refine Algebra.mem_inf.mpr ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_prod_weightTwo_mem hτ (-w) (fun D hD => by rw [Pi.neg_apply, hw D hD, neg_zero])
  have h2 := R.mul_mem hb h
  rw [single_mul_single, smul_neg, add_neg_cancel] at h2
  simpa only [Pi.neg_apply] using h2

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership

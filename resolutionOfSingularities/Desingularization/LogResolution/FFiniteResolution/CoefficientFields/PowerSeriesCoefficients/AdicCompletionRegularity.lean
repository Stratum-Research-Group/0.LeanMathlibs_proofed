import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionNoetherian
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PrimeRegularParameter
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRegularity

theorem ringKrullDim_eq_of_span_eq_maximalIdeal {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsLocalRing R]
    [IsLocalRing S] [IsNoetherianRing S] (ι : R →+* S) {m : ℕ} (z : Fin m → R)
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m)
    (hjz : Ideal.span (Set.range (ι ∘ z)) = maximalIdeal S)
    (hpull : ∀ (N : ℕ) (x : R), ι x ∈ maximalIdeal S ^ N → x ∈ maximalIdeal R ^ N)
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ maximalIdeal S ^ N) : ringKrullDim S = m := by
  classical
  have hmapM : (maximalIdeal R).map ι = maximalIdeal S := by
    rw [← hspan, ← hjz, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · calc ringKrullDim S ≤ (maximalIdeal S).spanFinrank := ringKrullDim_le_spanFinrank_maximalIdeal S
      _ ≤ m := by
        rw [← hjz]
        have := Submodule.spanFinrank_span_le_ncard_of_finite (R := S) (Set.finite_range (ι ∘ z))
        have h2 : (Set.range (ι ∘ z)).ncard ≤ m := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
        exact_mod_cast this.trans h2
  · obtain ⟨s, hsmin, hscard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hscard]
    have hsle : Ideal.span (s : Set S) ≤ maximalIdeal S := hsmin.1.2
    obtain ⟨c, hc⟩ : ∃ c, maximalIdeal S ^ c ≤ Ideal.span (s : Set S) := by
      apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun Q ⟨hsQ, hQ⟩ => hsmin.2 ⟨hQ, hsQ⟩ (le_maximalIdeal hQ.ne_top)
    choose rr hrr using hdec (c + 1)
    set T : Finset R := s.image rr with hT_def
    have hTmax : Ideal.span (T : Set R) ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      intro x hx
      rw [hT_def, Finset.coe_image] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      have hgS : g ∈ maximalIdeal S := hsle (Ideal.subset_span hg)
      have h1 : ι (rr g) ∈ maximalIdeal S := by
        have e : ι (rr g) = g - (g - ι (rr g)) := by ring
        rw [e]; refine Ideal.sub_mem _ hgS ?_
        exact Ideal.pow_le_self (Nat.succ_ne_zero c) (hrr g)
      have := hpull 1 _ (by rw [pow_one]; exact h1)
      rwa [pow_one] at this
    have hpow : maximalIdeal R ^ c ≤ Ideal.span (T : Set R) := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson ⊥)
      intro x hx
      have hxS : ι x ∈ Ideal.span (s : Set S) := by
        apply hc
        rw [← hmapM, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hx
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hxS
      choose b hb using fun k => hdec (c + 1) (f k)
      set y := ∑ k, b k * rr (g k) with hy_def
      have hy : y ∈ Ideal.span (T : Set R) := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _
        (Ideal.subset_span (by rw [hT_def, Finset.coe_image]; exact ⟨_, (g k).2, rfl⟩))
      have hxy : ι (x - y) ∈ maximalIdeal S ^ (c + 1) := by
        have e : ι (x - y) = ∑ k, (f k * ((g k : S) - ι (rr (g k))) + (f k - ι (b k)) * ι (rr (g k))) := by
          rw [map_sub, ← hfg, hy_def, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, smul_eq_mul]; ring
        rw [e]
        exact Ideal.sum_mem _ fun k _ =>
          Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hrr _)) (Ideal.mul_mem_right _ _ (hb k))
      have hxy' := hpull (c + 1) _ hxy
      have e2 : x = y + (x - y) := by ring
      rw [e2]
      refine Submodule.add_mem_sup hy ?_
      rw [Ideal.smul_eq_mul, ← pow_succ']
      exact hxy'
    have hmin : maximalIdeal R ∈ (Ideal.span (T : Set R)).minimalPrimes := by
      refine ⟨⟨inferInstance, hTmax⟩, fun Q hQ _ => ?_⟩
      intro x hx
      exact hQ.1.mem_of_pow_mem c (hQ.2 (hpow (Ideal.pow_mem_pow hx c)))
    have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    have hT : T.card ≤ s.card := Finset.card_image_le
    rw [← hdim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 (hh.trans (by exact_mod_cast hT))

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem mem_maximalIdeal_pow_iff_eval_eq_zero (N : ℕ) (x : AdicCompletion (maximalIdeal R) R) :
    x ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ N ↔
      AdicCompletion.eval (maximalIdeal R) R N x = 0 := by
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
    ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal R).fg_of_isNoetherianRing]
  rfl

theorem mem_maximalIdeal_pow_of_algebraMap_mem (N : ℕ) (x : R)
    (hx : algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ N) : x ∈ maximalIdeal R ^ N := by
  rw [mem_maximalIdeal_pow_iff_eval_eq_zero] at hx
  rw [AdicCompletion.algebraMap_apply] at hx
  simp [AdicCompletion.eval] at hx
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mul_top] at hx

theorem exists_sub_algebraMap_mem_maximalIdeal_pow (N : ℕ) (s : AdicCompletion (maximalIdeal R) R) :
    ∃ r : R, s - algebraMap R (AdicCompletion (maximalIdeal R) R) r ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ N := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal R) R N s)
  refine ⟨r, ?_⟩
  rw [mem_maximalIdeal_pow_iff_eval_eq_zero, map_sub, ← hr, AdicCompletion.algebraMap_apply]
  simp [AdicCompletion.eval]

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRegularity

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRegularity

theorem adicCompletionNoetherianDimPrime : AdicCompletionNoetherianDimPrime.{u} := by
  intro R _ _ n v hspan hdim
  have : IsNoetherianRing R := inferInstance
  set ι := algebraMap R (AdicCompletion (maximalIdeal R) R)
  have hjz : Ideal.span (Set.range (ι ∘ v)) = maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    calc Ideal.span (Set.range (ι ∘ v)) = (Ideal.span (Set.range v)).map ι := by
          rw [Ideal.map_span, Set.range_comp]
      _ = (maximalIdeal R).map ι := by rw [hspan]
      _ = _ := AdicCompletion.maximalIdeal_eq_map.symm
  have hcomp : IsAdicComplete (Ideal.span (Set.range (ι ∘ v))) (AdicCompletion (maximalIdeal R) R) := by
    rw [hjz]; infer_instance
  have hnoeth : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity.isNoetherianRing_of_isAdicComplete_of_forall_sub_mem_pow ι (ι ∘ v) (fun N s => by rw [hjz]; exact exists_sub_algebraMap_mem_maximalIdeal_pow N s)
  have hd : ringKrullDim (AdicCompletion (maximalIdeal R) R) = n :=
    ringKrullDim_eq_of_span_eq_maximalIdeal ι v hspan hdim hjz mem_maximalIdeal_pow_of_algebraMap_mem exists_sub_algebraMap_mem_maximalIdeal_pow
  refine ⟨hnoeth, hd, fun i => ?_⟩
  have hreg : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hd, ← hjz]
    have := Submodule.spanFinrank_span_le_ncard_of_finite (R := AdicCompletion (maximalIdeal R) R)
      (Set.finite_range (ι ∘ v))
    have h2 : (Set.range (ι ∘ v)).ncard ≤ n := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    exact_mod_cast this.trans h2
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity.prime_of_span_eq_maximalIdeal (ι ∘ v) hjz hd i

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

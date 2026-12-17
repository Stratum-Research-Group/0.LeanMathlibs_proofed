import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.RegularSemistableLocalRing
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.JacobianCriterion
open IsLocalRing MvPolynomial
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.StandardModelEquation

section
variable (O : Type u) [CommRing O] (r c s : ℕ) (ϖ : O)

noncomputable def modelEquation : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O := (∏ i : Fin (r + 1), X (Sum.inr i)) - C ϖ

noncomputable def polynomialToModel : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O →+* Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s ϖ :=
  (MvPolynomial.map (Ideal.Quotient.mk _)).comp (sumRingEquiv O (Fin c ⊕ Fin s) (Fin (r + 1))).toRingHom

theorem polynomialToModel_surjective : Function.Surjective (polynomialToModel O r c s ϖ) :=
  (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp (sumRingEquiv O (Fin c ⊕ Fin s) (Fin (r + 1))).surjective

theorem polynomialToModel_C (a : O) : polynomialToModel O r c s ϖ (C a) = algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s ϖ) a := by
  show MvPolynomial.map _ (sumRingEquiv O (Fin c ⊕ Fin s) (Fin (r + 1)) (C a)) = _
  rw [sumRingEquiv_C, map_C]; rfl

theorem ker_polynomialToModel : RingHom.ker (polynomialToModel O r c s ϖ) = Ideal.span {modelEquation O r c s ϖ} := by
  have h1 : sumRingEquiv O (Fin c ⊕ Fin s) (Fin (r + 1)) (modelEquation O r c s ϖ) = C ((∏ i : Fin (r + 1), X i) - C ϖ) := by
    simp [modelEquation, map_sub, map_prod]
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  show MvPolynomial.map (Ideal.Quotient.mk _) (sumRingEquiv O (Fin c ⊕ Fin s) (Fin (r + 1)) f) = 0 ↔ _
  rw [← RingHom.mem_ker, MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, ← h1,
    Ideal.mem_span_singleton]
  exact map_dvd_iff _

theorem polynomialToModel_modelEquation : polynomialToModel O r c s ϖ (modelEquation O r c s ϖ) = 0 := by
  rw [← RingHom.mem_ker, ker_polynomialToModel]; exact Ideal.mem_span_singleton_self _

theorem pderiv_modelEquation : pderiv (Sum.inr 0) (modelEquation O r c s ϖ) = ∏ i : Fin r, X (Sum.inr i.succ) := by
  have h0 : pderiv (Sum.inr 0) (∏ i : Fin r, (X (Sum.inr i.succ) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O)) = 0 :=
    Finset.prod_induction _ (fun a => pderiv (Sum.inr 0) a = 0)
      (fun a b ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]) (Derivation.map_one_eq_zero _)
      (fun i _ => pderiv_X_of_ne fun h => Fin.succ_ne_zero _ (Sum.inr.inj h))
  unfold modelEquation
  rw [map_sub, pderiv_C, sub_zero, Fin.prod_univ_succ, Derivation.leibniz, pderiv_X_self, h0, smul_zero, zero_add,
    smul_eq_mul, mul_one]

end

theorem pderiv_mem_of_mem_sq {O : Type u} {ι : Type*} [CommRing O] (q : Ideal (MvPolynomial ι O)) (i : ι)
    {z : MvPolynomial ι O} (hz : z ∈ q ^ 2) : pderiv i z ∈ q := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb)
  · rw [map_add]; exact q.add_mem ha hb

theorem algebraMap_not_mem_maximalIdeal_sq_of_pderiv {O : Type u} {ι : Type*} [CommRing O] (𝔫 : Ideal (MvPolynomial ι O)) [h𝔫 : 𝔫.IsPrime]
    (t : MvPolynomial ι O) (ht : t ∈ 𝔫) (i : ι) (hd : pderiv i t ∉ 𝔫) :
    algebraMap _ (Localization.AtPrime 𝔫) t ∉ maximalIdeal (Localization.AtPrime 𝔫) ^ 2 := by
  intro h
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff 𝔫.primeCompl] at h
  obtain ⟨⟨z, s⟩, hzs⟩ := h
  rw [← map_mul] at hzs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists 𝔫.primeCompl _).1 hzs
  have h2 : ((c : MvPolynomial ι O) * s) * t ∈ 𝔫 ^ 2 := by
    have : ((c : MvPolynomial ι O) * s) * t = c * (t * s) := by ring
    rw [this, hc]
    exact Ideal.mul_mem_left _ _ z.2
  have h3 := pderiv_mem_of_mem_sq 𝔫 i h2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h3
  have h4 : ((c : MvPolynomial ι O) * s) * pderiv i t ∈ 𝔫 := (𝔫.add_mem_iff_left (𝔫.mul_mem_right _ ht)).1 h3
  rcases h𝔫.mem_or_mem h4 with h5 | h5
  · rcases h𝔫.mem_or_mem h5 with h6 | h6
    · exact c.2 h6
    · exact s.2 h6
  · exact hd h5

end Desingularization.SemistableReduction.LevelIdeals.StandardModelEquation

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.StandardModelEquation

theorem standardModelRegularSemistable : StandardModelRegularSemistable.{u} := by
  intro O _ _ _ ϖ hϖ r c s 𝔭 _
  classical
  obtain ⟨𝔫, h𝔫⟩ : ∃ 𝔫, 𝔭.comap (polynomialToModel O r c s ϖ) = 𝔫 := ⟨_, rfl⟩
  have hP : 𝔫.IsPrime := h𝔫 ▸ Ideal.comap_isPrime (polynomialToModel O r c s ϖ) 𝔭
  have hmem : ∀ a, a ∈ 𝔫 ↔ polynomialToModel O r c s ϖ a ∈ 𝔭 := fun a => by rw [← h𝔫]; rfl
  obtain ⟨ψT, hψT, hkT, hcT⟩ := RegularSemistableLocalRing.exists_surjective_localization_map_of_comap_eq (polynomialToModel O r c s ϖ) (polynomialToModel_surjective O r c s ϖ) 𝔭 𝔫 h𝔫
  rw [ker_polynomialToModel, Ideal.map_span, Set.image_singleton] at hkT
  have ht : modelEquation O r c s ϖ ∈ 𝔫 := by rw [hmem, polynomialToModel_modelEquation]; exact 𝔭.zero_mem
  rw [← polynomialToModel_C]
  by_cases hc : (C ϖ : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫
  swap
  · have hu : IsUnit (algebraMap _ (Localization.AtPrime 𝔭) (polynomialToModel O r c s ϖ (C ϖ))) :=
      IsLocalization.map_units _ (⟨polynomialToModel O r c s ϖ (C ϖ), fun h => hc ((hmem _).2 h)⟩ : 𝔭.primeCompl)
    refine ⟨?_, fun h => absurd hu h⟩
    refine RegularSemistableLocalRing.isRegularLocalRing_of_ker_eq_span_not_mem_sq ψT hψT _ hkT ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔫 _).2 ht)
      (algebraMap_not_mem_maximalIdeal_sq_of_pderiv 𝔫 _ ht (Sum.inr 0) ?_)
    rw [pderiv_modelEquation]
    intro h
    apply hc
    have h1 : (C ϖ : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) =
        X (Sum.inr 0) * ∏ i : Fin r, X (Sum.inr i.succ) - modelEquation O r c s ϖ := by
      unfold modelEquation; rw [Fin.prod_univ_succ]; ring
    rw [h1]
    exact 𝔫.sub_mem (𝔫.mul_mem_left _ h) ht
  have hπB : Function.Surjective (MvPolynomial.map (σ := (Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (residue O)) :=
    MvPolynomial.map_surjective _ residue_surjective
  have hkB0 : RingHom.ker (MvPolynomial.map (σ := (Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (residue O)) = Ideal.span {C ϖ} := by
    rw [MvPolynomial.ker_map, ker_residue, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hle : RingHom.ker (MvPolynomial.map (σ := (Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (residue O)) ≤ 𝔫 := by
    rw [hkB0, Ideal.span_le, Set.singleton_subset_iff]; exact hc
  obtain ⟨𝔫', h𝔫'⟩ : ∃ 𝔫', 𝔫.map (MvPolynomial.map (residue O)) = 𝔫' := ⟨_, rfl⟩
  have hP' : 𝔫'.IsPrime := h𝔫' ▸ Ideal.map_isPrime_of_surjective hπB hle
  have hcm : 𝔫'.comap (MvPolynomial.map (residue O)) = 𝔫 := by
    rw [← h𝔫', Ideal.comap_map_of_surjective _ hπB, ← RingHom.ker_eq_comap_bot]; exact sup_eq_left.2 hle
  obtain ⟨ψB, hψB, hkB, hcB⟩ := RegularSemistableLocalRing.exists_surjective_localization_map_of_comap_eq _ hπB 𝔫' 𝔫 hcm
  rw [hkB0, Ideal.map_span, Set.image_singleton] at hkB
  have hne : Nonempty {i : Fin (r + 1) // (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫} := by
    have h1 : (∏ i : Fin (r + 1), (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O)) ∈ 𝔫 := by
      have h2 : (∏ i : Fin (r + 1), (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O)) =
          modelEquation O r c s ϖ + C ϖ := by unfold modelEquation; ring
      rw [h2]; exact 𝔫.add_mem ht hc
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
    exact ⟨⟨i, hi⟩⟩
  have hfB : ∀ j : {i : Fin (r + 1) // (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫},
      (X (Sum.inr j.1) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (ResidueField O)) ∈ 𝔫' := fun j => by
    have h1 := Ideal.mem_map_of_mem (MvPolynomial.map (residue O)) j.2
    rwa [MvPolynomial.map_X, h𝔫'] at h1
  have hdet : (Matrix.of fun i j : {i : Fin (r + 1) // (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫} =>
      pderiv (Sum.inr i.1) (X (Sum.inr j.1) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (ResidueField O))).det ∉ 𝔫' := by
    have h1 : (Matrix.of fun i j : {i : Fin (r + 1) // (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫} =>
        pderiv (Sum.inr i.1) (X (Sum.inr j.1) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (ResidueField O))) = 1 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.of_apply, pderiv_X, Matrix.one_apply]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, Pi.single_eq_same]
      · rw [if_neg h, Pi.single_eq_of_ne]
        exact fun h' => h (Subtype.ext (Sum.inr.inj h')).symm
    rw [h1, Matrix.det_one]
    exact fun h => hP'.ne_top ((Ideal.eq_top_iff_one _).2 h)
  obtain ⟨d, w', hgen, hdim⟩ := RegularSemistableLocalRing.exists_extend_to_regular_system_of_parameters
    (fun j : {i : Fin (r + 1) // (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫} =>
      algebraMap _ (Localization.AtPrime 𝔫') (X (Sum.inr j.1) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (ResidueField O)))
    (fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔫' _).2 (hfB j))
    (fun a ha => Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity.mem_maximalIdeal_of_sum_mul_mem_sq_of_det_notMem 𝔫' _ hfB (fun j => Sum.inr j.1) hdet a ha)
  obtain ⟨x, hxdef⟩ : ∃ x : {i : Fin (r + 1) // (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫} →
      Localization.AtPrime 𝔫, x = fun j => algebraMap _ _ (X (Sum.inr j.1) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) :=
    ⟨_, rfl⟩
  have hx : (ψB ∘ x) = fun j => algebraMap _ (Localization.AtPrime 𝔫')
      (X (Sum.inr j.1) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) (ResidueField O)) := funext fun j => by
    rw [Function.comp_apply, hxdef, hcB, MvPolynomial.map_X]
  rw [← hx] at hgen
  have hprod : algebraMap _ (Localization.AtPrime 𝔭) (polynomialToModel O r c s ϖ (C ϖ)) =
      ∏ i : Fin (r + 1), algebraMap _ (Localization.AtPrime 𝔭) (polynomialToModel O r c s ϖ (X (Sum.inr i))) := by
    have h0 := polynomialToModel_modelEquation O r c s ϖ
    unfold modelEquation at h0
    rw [map_sub, sub_eq_zero] at h0
    rw [← h0, map_prod, map_prod]
  have hun : IsUnit (∏ i : {i : Fin (r + 1) // ¬ (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫},
      algebraMap _ (Localization.AtPrime 𝔭) (polynomialToModel O r c s ϖ (X (Sum.inr i.1)))) :=
    IsUnit.prod_univ_iff.2 fun i =>
      IsLocalization.map_units _ (⟨polynomialToModel O r c s ϖ (X (Sum.inr i.1)), fun h => i.2 ((hmem _).2 h)⟩ : 𝔭.primeCompl)
  obtain ⟨e, he⟩ := hun
  have hform : algebraMap _ (Localization.AtPrime 𝔭) (polynomialToModel O r c s ϖ (C ϖ)) = e * ∏ j, (ψT ∘ x) j := by
    rw [hprod]
    refine (Fintype.prod_subtype_mul_prod_subtype
      (fun i => (X (Sum.inr i) : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ∈ 𝔫)
      (fun i => algebraMap _ (Localization.AtPrime 𝔭) (polynomialToModel O r c s ϖ (X (Sum.inr i))))).symm.trans ?_
    rw [he, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.comp_apply, hxdef, hcT]
  have hϖx : ψT (algebraMap _ _ (C ϖ : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O)) ∈ Ideal.span (Set.range (ψT ∘ x)) := by
    rw [hcT, hform]
    obtain ⟨j₀⟩ := hne
    exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀))
      (Ideal.subset_span ⟨j₀, rfl⟩))
  have hne0 : algebraMap _ (Localization.AtPrime 𝔫) (C ϖ : MvPolynomial ((Fin c ⊕ Fin s) ⊕ Fin (r + 1)) O) ≠ 0 := by
    intro h
    have h1 := IsLocalization.injective (Localization.AtPrime 𝔫) 𝔫.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm)
    exact hϖ.ne_zero (C_injective _ _ (h1.trans C_0.symm))
  have hdom : IsDomain (Localization.AtPrime 𝔫) := IsLocalization.isDomain_localization 𝔫.primeCompl_le_nonZeroDivisors
  obtain ⟨hreg, hd, w, hw⟩ := RegularSemistableLocalRing.isRegularLocalRing_quotient_of_uniformizer_mem_span ψT hψT _ hkT ψB hψB _ hkB hne0 x d w' hgen hdim hϖx
  exact RegularSemistableLocalRing.isRegularSemistableLocalRing_of_eq_unit_mul_prod _ (ψT ∘ x) d w hw hd e hform

end Desingularization.SemistableReduction.LevelIdeals

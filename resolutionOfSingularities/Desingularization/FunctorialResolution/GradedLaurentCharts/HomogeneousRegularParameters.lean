import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.CotangentParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
section

open IsLocalRing

universe u

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_homogeneous_regularParameters_extending : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousParametersExtend.{u} := by
  intro k K _ _ _ r R hR hN P _ hP hreg s e he hex
  obtain ⟨d0, y0, σ0, hσ0, ⟨hy0span, hy0dim⟩, hy0e⟩ := hex
  classical
  have := hreg
  let A := Localization.AtPrime P
  have hy0m : ∀ j, algebraMap R A (y0 j) ∈ maximalIdeal A := fun j => by
    rw [← hy0span]; exact Ideal.subset_span ⟨j, rfl⟩
  have hli0 := _root_.Desingularization.LogResolution.RegularSystemMonomials.linearIndependent_toCotangent_of_span_eq_maximalIdeal (fun j => algebraMap R A (y0 j)) hy0span hy0dim hy0m
  let T : Set R := {x | x ∈ P ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} ∪ Set.range e
  have hTP : ∀ x ∈ T, x ∈ P := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact hx.1
    · rw [← hy0e i]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).mp (hy0m _)
  let v : T → A := fun x => algebraMap R A x
  have hv : ∀ x, v x ∈ maximalIdeal A := fun x =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).mpr (hTP x x.2)
  have hspan : Ideal.span (Set.range v) = maximalIdeal A := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨x, rfl⟩; exact hv x
    · have h1 : maximalIdeal A = P.map (algebraMap R A) :=
        Localization.AtPrime.map_eq_maximalIdeal.symm
      have h2 : P.map (algebraMap R A) =
          (Ideal.span {x : R | x ∈ P ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}).map (algebraMap R A) :=
        congrArg (Ideal.map (algebraMap R A)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR P hP)
      rw [h1, h2, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Ideal.subset_span ⟨⟨x, Or.inl hx⟩, rfl⟩
  let e' : Fin s → T := fun i => ⟨e i, Or.inr ⟨i, rfl⟩⟩
  have he' : LinearIndependent (ResidueField A)
      (fun i => (maximalIdeal A).toCotangent ⟨v (e' i), hv (e' i)⟩) := by
    have hfun : (fun i => (maximalIdeal A).toCotangent ⟨v (e' i), hv (e' i)⟩) =
        (fun j => (maximalIdeal A).toCotangent ⟨algebraMap R A (y0 j), hy0m j⟩) ∘ σ0 := by
      funext i
      exact congrArg _ (Subtype.ext (by simp [v, e', hy0e i]))
    rw [hfun]
    exact hli0.comp σ0 hσ0
  obtain ⟨d, t, σ, hσ, hte, htspan, hdim⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_regularParameters_extending v hv hspan e' he'
  refine ⟨d, fun j => (t j : R), σ, hσ, ⟨htspan, hdim⟩,
    fun i => congrArg Subtype.val (hte i), fun j => ?_⟩
  rcases (t j).2 with hx | ⟨i, hi⟩
  · exact hx.2
  · show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous ((t j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    rw [← hi]; exact he i

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_localization_eq_span_oddParameters : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddIdealGeneratedByOddParameters.{u} := by
  intro k K _ _ _ r D R hR hN P _ hP hOP d y hy hrsp
  obtain ⟨hyspan, -⟩ := hrsp
  classical
  let A := Localization.AtPrime P
  let alg := algebraMap R A
  let J : Ideal A := Ideal.span ((fun j => alg (y j)) '' {j | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)})
  have hym : ∀ j, y j ∈ P := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).mp
      (by rw [← hyspan]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hodd_mem : ∀ x : R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := fun x hx => by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal; exact Ideal.subset_span hx
  have key : ∀ f : R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) →
      alg f ∈ J ⊔ maximalIdeal A • (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map alg := by
    intro f hf
    obtain ⟨nf, hfh, hfodd⟩ := hf
    have hfP : f ∈ P := hOP (hodd_mem f ⟨nf, hfh, hfodd⟩)
    have hmap : alg f ∈ (Ideal.span (Set.range y)).map alg := by
      have e1 : alg '' Set.range y = Set.range (fun j => alg (y j)) := (Set.range_comp _ _).symm
      rw [Ideal.map_span, e1, hyspan]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A P f).mpr hfP
    obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl A).mp hmap
    rw [← map_mul] at hxs
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl A).mp hxs
    let s' : R := (c : R) * (s : R)
    have hs' : s' ∉ P := fun h => by
      rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
      · exact c.2 h
      · exact s.2 h
    have hs'f : s' * f ∈ Ideal.span (Set.range y) := by
      have : s' * f = (c : R) * (x : R) := by rw [← hc]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ x.2
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs'f
    obtain ⟨n, hn⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_component_not_mem R hR P hs'
    have hnD : ¬ Odd (n D) := fun hodd => hn (hOP (hodd_mem _ ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _, hodd⟩))
    have hy' : ∀ j, ∃ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := hy
    choose my hmy using hy'
    let β : Fin d → R := fun j => ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (b j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n + nf - my j), hR _ (b j).2 _⟩
    have hid : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR s' s'.2 n⟩ : R) * f = ∑ j, β j * y j := by
      apply Subtype.ext
      have hb' : ∑ j, (b j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
        have := congrArg Subtype.val hb
        simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] using this
      have hL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (n + nf) =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ nf hfh, add_sub_cancel_right]
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      rw [← hL, ← hb', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ _ (hmy j) _
    have hunit : IsUnit (alg ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR s' s'.2 n⟩) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff A P _).mpr hn
    have hmem : alg (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR s' s'.2 n⟩ * f) ∈
        J ⊔ maximalIdeal A • (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map alg := by
      rw [hid, RingHom.map_finsetSum]
      apply Ideal.sum_mem
      intro j _
      rw [map_mul]
      by_cases hj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
      · apply Ideal.mem_sup_left
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
      · apply Ideal.mem_sup_right
        have hmj : ¬ Odd (my j D) := fun h => hj ⟨my j, hmy j, h⟩
        have hβ : β j ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := by
          refine hodd_mem _ ⟨n + nf - my j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _, ?_⟩
          rw [Int.not_odd_iff_even] at hnD hmj
          simp only [Pi.add_apply, Pi.sub_apply]
          exact (hnD.add_odd hfodd).sub_even hmj
        rw [mul_comm, smul_eq_mul]
        exact Ideal.mul_mem_mul
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).mpr (hym j))
          (Ideal.mem_map_of_mem _ hβ)
    have hf' : alg f = ↑hunit.unit⁻¹ * alg (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n, hR s' s'.2 n⟩ * f) := by
      rw [map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [hf']
    exact Ideal.mul_mem_left _ _ hmem
  apply le_antisymm
  · have hfg : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map alg).FG := IsNoetherian.noetherian _
    apply Submodule.le_of_le_smul_of_le_jacobson_bot hfg
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    apply Ideal.map_le_of_le_comap
    show Ideal.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) ≤ _
    rw [Ideal.span_le]
    intro g hg
    exact Ideal.mem_comap.mpr (key g hg)
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Ideal.mem_map_of_mem _ (hodd_mem _ hj)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters

import Foliation.AllRanks.Global.Assembly.TangentFormsLogarithmicRoute

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries IsLocalRing

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

open Assembly

set_option maxHeartbeats 2000000 in
theorem tangentFormsLogarithmicAlongBoundary : TangentFormsLogarithmicAlongBoundary.{u} := by
  intro R P k E _ _ _ _ _ _ K F L D hD f Bq r x H θ hθ l
  have hpres := tangentFormsPreserveChartRing R P k E K F L D hD f Bq r x H θ hθ
  obtain ⟨hR, hP, hK, -, -, hDi, -, -, hDK, hf0, hσ, -, -, -, hDB, -, -, hloc, hT1, hT2⟩ := H
  obtain ⟨-, hθD, hθP⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F D {(f : E)} θ).1 hθ
  have hfs : ((f : D) : E) ∈ spanIn D {((f : D) : E)} :=
    LocalGoodness.mem_span_iff_spanIn.2 (Submodule.subset_span rfl)
  obtain ⟨a0, ha0⟩ := Submodule.mem_span_singleton.1 (LocalGoodness.mem_span_iff_spanIn.1 (hθP _ f.2 hfs))
  have hu : ∃ u ∈ D, θ (f : E) = u * f := ⟨a0, a0.2, by rw [← ha0]; rfl⟩
  have h5 := resolvedLocalRingsDerivationStable R hR P hP k E K hK D hD hDi hDK f hf0 hσ θ hθD hu
  have h3 := resolvedLocalRingsRegular R hR P hP k E K hK D hD hDi hDK f hf0 hσ
  have hf0E : ((f : D) : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hX0 : ((x l : Bq) : E) ≠ 0 := by
    intro h0
    have hxl : x l = 0 := Subtype.ext h0
    have hbot : (⊥ : Ideal Bq).IsPrime := Ideal.isPrime_bot
    obtain ⟨a, ha, hae⟩ := (hT1 ⊥ hbot).2 ⟨l, by rw [hxl]; exact Submodule.zero_mem _⟩
    rw [Ideal.mem_bot.1 ha] at hae
    exact hf0E (by rw [← hae]; rfl)
  have hloc' : ∀ m : Ideal Bq, m.IsMaximal →
      θ ((x l : Bq) : E) / ((x l : Bq) : E) ∈ RationalCharts.localizationAt Bq m := by
    intro m hm
    haveI := hm.isPrime
    have hone : (1 : Bq) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
    have hmemO : RationalCharts.localizationAt Bq m ∈ principalizedResolutionLocalRings R P k D hD f :=
      hloc _ ⟨m, hm.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq m⟩
    have hle : ∀ z ∈ Bq, z ∈ RationalCharts.localizationAt Bq m := fun z hz =>
      Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, hone, by simp⟩
    by_cases hxm : x l ∈ m
    · haveI hreg : IsRegularLocalRing (RationalCharts.localizationAt Bq m) := h3 _ hmemO
      have hθO : ∀ z ∈ RationalCharts.localizationAt Bq m, θ z ∈ RationalCharts.localizationAt Bq m := h5 _ hmemO
      let xt : RationalCharts.localizationAt Bq m := ⟨((x l : Bq) : E), hle _ (x l).2⟩
      have hxt : xt ∈ maximalIdeal (RationalCharts.localizationAt Bq m) := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        obtain ⟨w, hw⟩ := hu'.exists_left_inv
        have hwE : (w : E) * ((x l : Bq) : E) = 1 := congrArg Subtype.val hw
        have hw' : (w : E) ∈ ((RationalCharts.localizationAt Bq m : Subalgebra k E) : Set E) := w.2
        rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at hw'
        obtain ⟨a, s, hs, hwe⟩ := hw'
        have hs0 : (s : E) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
        rw [hwe] at hwE
        have h1 : (a : E) * ((x l : Bq) : E) = s := by
          calc (a : E) * ((x l : Bq) : E) = ((a : E) / s * ((x l : Bq) : E)) * s := by field_simp
            _ = s := by rw [hwE, one_mul]
        apply hs
        have : s = a * x l := Subtype.ext (by push_cast; exact h1.symm)
        rw [this]; exact Ideal.mul_mem_left _ _ hxm
      have hxt2 : xt ∉ maximalIdeal (RationalCharts.localizationAt Bq m) ^ 2 := by
        intro h2
        obtain ⟨s, t, hs, ht, he⟩ := exists_fraction_of_mem_maximalIdeal_sq Bq m xt h2
        have hs0 : (s : E) ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m.zero_mem)
        have hst' : (s : E) * ((x l : Bq) : E) = t := by
          have he' : ((x l : Bq) : E) = t / s := he
          rw [he']; field_simp
        have hst : s * x l = t := Subtype.ext (by push_cast; exact hst')
        have key := hT2 m hm (Pi.single l s) (fun j hj => by
            by_cases hjl : j = l
            · subst hjl; exact absurd hxm hj
            · simp [Pi.single_apply, hjl]) (by
            rw [Finset.sum_eq_single l (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
            simp only [Pi.single_eq_same]; rw [hst]; exact ht)
        exact hs (by simpa using key l)
      have hprime : (Ideal.span {xt} : Ideal (RationalCharts.localizationAt Bq m)).IsPrime := by
        haveI := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hxt hxt2
        haveI : IsDomain ((RationalCharts.localizationAt Bq m) ⧸ Ideal.span {xt}) :=
          Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
        exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
      have hKr := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {xt} : Ideal (RationalCharts.localizationAt Bq m))
        (fun h => by
          have h' : (Ideal.span {xt} : Ideal (RationalCharts.localizationAt Bq m)) ≤ maximalIdeal _ :=
            (Ideal.span_singleton_le_iff_mem _).2 hxt
          rw [h] at h'
          exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h'))
      let ft : RationalCharts.localizationAt Bq m := ⟨((f : D) : E), hle _ (hDB f.2)⟩
      have hft0 : ft ≠ 0 := fun h => hf0E (congrArg Subtype.val h)
      have hftx : ft ∈ (Ideal.span {xt} : Ideal (RationalCharts.localizationAt Bq m)) := by
        let ι : Bq →+* RationalCharts.localizationAt Bq m := (Subalgebra.inclusion (show Bq ≤ RationalCharts.localizationAt Bq m from hle)).toRingHom
        haveI := hprime
        have hQ : ((Ideal.span {xt}).comap ι).IsPrime := inferInstance
        have hxQ : x l ∈ (Ideal.span {xt}).comap ι := by
          rw [Ideal.mem_comap]
          have : ι (x l) = xt := Subtype.ext rfl
          rw [this]; exact Ideal.mem_span_singleton_self _
        obtain ⟨a, ha, hae⟩ := (hT1 _ hQ).2 ⟨l, hxQ⟩
        have : ι a = ft := Subtype.ext hae
        rw [← this]; exact ha
      obtain ⟨u, huD, hue⟩ := hu
      obtain ⟨w, hwO, hwe⟩ := logarithmic_of_prime_charZero (RationalCharts.localizationAt Bq m) θ hθO xt hprime hKr ft hft0 hftx
        ⟨u, hle _ (hDB huD)⟩ hue
      have hwe' : θ ((x l : Bq) : E) = w * ((x l : Bq) : E) := hwe
      rw [hwe', mul_div_cancel_right₀ _ hX0]
      exact hwO
    · have hinv : ((x l : Bq) : E)⁻¹ ∈ RationalCharts.localizationAt Bq m :=
        Algebra.subset_adjoin ⟨1, x l, hxm, by simp⟩
      rw [div_eq_mul_inv]
      exact mul_mem (hle _ (hpres _ (x l).2)) hinv
  have hmemB : θ ((x l : Bq) : E) / ((x l : Bq) : E) ∈ Bq := by
    apply mem_of_forall_isMaximal_fraction Bq
    intro m hm
    haveI := hm.isPrime
    have h' : θ ((x l : Bq) : E) / ((x l : Bq) : E) ∈ ((RationalCharts.localizationAt Bq m : Subalgebra k E) : Set E) :=
      hloc' m hm
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at h'
    exact h'
  exact ⟨_, hmemB, (div_mul_cancel₀ _ hX0).symm⟩

end Foliation.AllRanks.Global.Assembly

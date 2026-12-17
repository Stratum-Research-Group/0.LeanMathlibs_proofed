import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.WeightZeroPart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace UnramifiedChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration KaehlerDifferential
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight weightZeroPart InvariantChartSetting positiveOrthant)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff weightZeroPart_le hasWeight_mul hasWeight_pow hasWeight_inv hasWeight_congr hasWeight_algebraMap weightZeroPart_mono)

universe u

section

theorem mem_span_kaehlerD_quotient_of_localization {A A' : Type*} [CommRing A] [CommRing A'] (j : A →+* A') (g u r : A) (M : Set A)
    (hspan : ∀ ω : Ω[(A ⧸ Ideal.span {g})⁄ℤ], Ideal.Quotient.mk (Ideal.span {g}) r • ω ∈
      Submodule.span (A ⧸ Ideal.span {g}) (D ℤ (A ⧸ Ideal.span {g}) '' (Ideal.Quotient.mk (Ideal.span {g}) '' M)))
    (hu : IsUnit (j u)) (hr : IsUnit (j r)) (hloc : ∀ a' : A', ∃ n : ℕ, ∃ x : A, j u ^ n * a' = j x) :
    ∀ ω' : Ω[(A' ⧸ Ideal.span {j g})⁄ℤ], ω' ∈ Submodule.span (A' ⧸ Ideal.span {j g})
      (D ℤ (A' ⧸ Ideal.span {j g}) '' (Ideal.Quotient.mk (Ideal.span {j g}) '' (j '' M))) := by
  have hII : Ideal.span {g} ≤ (Ideal.span {j g}).comap j := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.subset_span rfl
  letI : Algebra (A ⧸ Ideal.span {g}) (A' ⧸ Ideal.span {j g}) := (Ideal.quotientMap _ j hII).toAlgebra
  have hι : ∀ a, algebraMap (A ⧸ Ideal.span {g}) (A' ⧸ Ideal.span {j g}) (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (j a) := fun a => Ideal.quotientMap_mk
  have key := mem_span_kaehlerD_image_of_localization (B := A ⧸ Ideal.span {g}) (B' := A' ⧸ Ideal.span {j g}) (Ideal.Quotient.mk _ '' M)
    (Ideal.Quotient.mk _ r) (Ideal.Quotient.mk _ u) hspan (by rw [hι]; exact hu.map _) (by rw [hι]; exact hr.map _)
    (fun β => by
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective β
      obtain ⟨n, x, hx⟩ := hloc a'
      exact ⟨n, Ideal.Quotient.mk _ x, by rw [map_pow, hι, ← map_pow, ← map_mul, hx, hι]⟩)
  intro ω'
  refine Submodule.span_mono ?_ (key ω')
  rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨j z, ⟨z, hz, rfl⟩, rfl⟩, (congrArg (D ℤ _) (hι z)).symm⟩

end

section
variable {Λ K' K'' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] [Field K''] [Algebra Λ K''] [Algebra K' K'']
  [IsScalarTower Λ K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra Λ K''} {r : ℕ} {f : K'}
  (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem character_image_subset_weightZeroPart (hT : T ≠ 0) {E' : Subalgebra Λ K''} (hE' : E ≤ E') :
    character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ exponentWeight H a = 0} ⊆ (weightZeroPart (K' := K') E' : Set K'') := by
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_weightZeroPart_iff (T := T)).2 ⟨character_mem H hE' ha.1, hasWeight_congr ha.2 (hasWeight_character H hT a)⟩

theorem differentialsSpannedMod_of_numBoundaryCoords_eq_zero {c : K'} (hTS : InvariantChartSetting p T E r c f) (hs : H.s = 0) (s : K'') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.DifferentialsSpannedMod (weightZeroPart (K' := K') (away E s)) (algebraMap K' K'' f)
      (character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ exponentWeight H a = 0} ∪ Set.range fun _ : Fin ee => (0 : K'')) := by
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  have hM : (character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ exponentWeight H a = 0} ∪ Set.range fun _ : Fin ee => (0 : K''))
      ⊆ (weightZeroPart (K' := K') (away E s) : Set K'') := by
    refine Set.union_subset (character_image_subset_weightZeroPart H hT (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E s)) ?_
    rintro _ ⟨i, rfl⟩; exact zero_mem _
  refine ⟨mem_weightZeroPart_away hTS s, hM, fun ω => ?_⟩
  have hfi : (algebraMap K' K'' f)⁻¹ ∈ weightZeroPart (K' := K') (away E s) := by
    refine weightZeroPart_le_away s ((mem_weightZeroPart_iff (T := T)).2 ⟨inv_mem_of_numBoundaryCoords_eq_zero H hs, ?_⟩)
    rw [← map_inv₀]; exact hasWeight_algebraMap _
  have hf0 : algebraMap K' K'' f ≠ 0 :=
    fun h => hTS.f_ne ((map_eq_zero_iff _ (algebraMap K' K'').injective).1 h)
  have hu : IsUnit (⟨_, mem_weightZeroPart_away hTS s⟩ : weightZeroPart (K' := K') (away E s)) :=
    IsUnit.of_mul_eq_one (b := ⟨_, hfi⟩) (Subtype.ext (mul_inv_cancel₀ hf0))
  haveI : Subsingleton (weightZeroPart (K' := K') (away E s) ⧸
      Ideal.span {(⟨_, mem_weightZeroPart_away hTS s⟩ : weightZeroPart (K' := K') (away E s))}) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu)
  haveI : Subsingleton Ω[(weightZeroPart (K' := K') (away E s) ⧸
      Ideal.span {(⟨_, mem_weightZeroPart_away hTS s⟩ : weightZeroPart (K' := K') (away E s))})⁄ℤ] := Module.subsingleton
    (weightZeroPart (K' := K') (away E s) ⧸ Ideal.span {(⟨_, mem_weightZeroPart_away hTS s⟩ : weightZeroPart (K' := K') (away E s))}) _
  rw [Subsingleton.elim ω 0]; exact zero_mem _

theorem differentialsSpannedMod_away_mul [FaithfulSMul Λ K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) {c : K'} (hTS : InvariantChartSetting p T E r c f) {s1 tt : K''}
    (hs1 : s1 ∈ weightZeroPart (K' := K') E) (hs10 : s1 ≠ 0) (hk : tt ∈ weightZeroPart (K' := K') E) (htt0 : tt ≠ 0)
    (y : Fin ee → weightZeroPart (K' := K') (away E s1)) (rA : weightZeroPart (K' := K') (away E s1)) (k : ℕ) (htt : tt = s1 ^ k * rA)
    (hspan : ∀ ω : Ω[(weightZeroPart (K' := K') (away E s1) ⧸ Ideal.span {(⟨_, mem_weightZeroPart_away hTS s1⟩ : weightZeroPart (K' := K') (away E s1))})⁄ℤ],
      Ideal.Quotient.mk (Ideal.span {(⟨_, mem_weightZeroPart_away hTS s1⟩ : weightZeroPart (K' := K') (away E s1))}) rA • ω ∈ Submodule.span (weightZeroPart (K' := K') (away E s1) ⧸
          Ideal.span {(⟨_, mem_weightZeroPart_away hTS s1⟩ : weightZeroPart (K' := K') (away E s1))})
        (D ℤ _ '' (Ideal.Quotient.mk (Ideal.span {(⟨_, mem_weightZeroPart_away hTS s1⟩ : weightZeroPart (K' := K') (away E s1))}) ''
        ({a : weightZeroPart (K' := K') (away E s1) | (a : K'') ∈ weightZeroMonomialsInIdeal H} ∪ Set.range y)))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.DifferentialsSpannedMod (weightZeroPart (K' := K') (away E (s1 * tt))) (algebraMap K' K'' f)
      (character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ exponentWeight H a = 0} ∪ Set.range fun i => (y i : K'')) := by
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  have hs1E := weightZeroPart_le (K' := K') E hs1
  have httE := weightZeroPart_le (K' := K') E hk
  have hAA' : weightZeroPart (K' := K') (away E s1) ≤ weightZeroPart (K' := K') (away E (s1 * tt)) :=
    weightZeroPart_mono (K' := K') (T := T) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.away_le_away_mul (E := E) hs1E httE hs10 htt0)
  have hs1tt : s1 * tt ∈ weightZeroPart (K' := K') E := (weightZeroPart (K' := K') E).mul_mem hs1 hk
  have hs1tt0 : s1 * tt ≠ 0 := mul_ne_zero hs10 htt0
  have htti : tt⁻¹ ∈ weightZeroPart (K' := K') (away E (s1 * tt)) := by
    refine (mem_weightZeroPart_iff (T := T)).2 ⟨(hB.mem_away (weightZeroPart_le (K' := K') E hs1tt) hs1tt0).2 ⟨1, ?_⟩,
      hasWeight_congr (by simp) (hasWeight_inv ((mem_weightZeroPart_iff (T := T)).1 hk).2)⟩
    rw [pow_one, mul_assoc, mul_inv_cancel₀ htt0, mul_one]; exact hs1E
  have htA : tt ∈ weightZeroPart (K' := K') (away E s1) := weightZeroPart_le_away s1 hk
  let j : weightZeroPart (K' := K') (away E s1) →+* weightZeroPart (K' := K') (away E (s1 * tt)) := (Subalgebra.inclusion hAA').toRingHom
  have hjc : ∀ a : weightZeroPart (K' := K') (away E s1), ((j a : weightZeroPart (K' := K') (away E (s1 * tt))) : K'') = a :=
    fun a => Subalgebra.coe_inclusion hAA' a
  have hu : IsUnit (j ⟨tt, htA⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨tt⁻¹, htti⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, hjc]
    exact mul_inv_cancel₀ htt0
  have hru : IsUnit (j rA) := by
    refine IsUnit.of_mul_eq_one (b := ⟨s1 ^ k * tt⁻¹, (weightZeroPart (K' := K') (away E (s1 * tt))).mul_mem
      ((weightZeroPart (K' := K') (away E (s1 * tt))).pow_mem (hAA' (weightZeroPart_le_away s1 hs1)) k) htti⟩) (Subtype.ext ?_)
    rw [Subalgebra.coe_mul, hjc, Subalgebra.coe_one]
    show (rA : K'') * (s1 ^ k * tt⁻¹) = 1
    have e : (rA : K'') * (s1 ^ k * tt⁻¹) = tt * tt⁻¹ := by rw [htt]; ring
    rw [e, mul_inv_cancel₀ htt0]
  have hloc : ∀ a' : weightZeroPart (K' := K') (away E (s1 * tt)), ∃ n : ℕ, ∃ x : weightZeroPart (K' := K') (away E s1),
      j ⟨tt, htA⟩ ^ n * a' = j x := by
    intro a'
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_weightZeroPart hB hT hs1tt hs1tt0 a'.2
    have hx : tt ^ n * (a' : K'') ∈ weightZeroPart (K' := K') (away E s1) := by
      have e : tt ^ n * (a' : K'') = s1⁻¹ ^ n * ((s1 * tt) ^ n * a') := by
        rw [mul_pow s1 tt n, ← mul_assoc, ← mul_assoc, ← mul_pow s1⁻¹ s1 n, inv_mul_cancel₀ hs10, one_pow,
          one_mul]
      rw [e]
      exact (weightZeroPart (K' := K') (away E s1)).mul_mem ((weightZeroPart (K' := K') (away E s1)).pow_mem (inv_mem_weightZeroPart_away hs1) n)
        (weightZeroPart_le_away s1 hn)
    refine ⟨n, ⟨_, hx⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hjc, hjc]
  have key := mem_span_kaehlerD_quotient_of_localization j ⟨_, mem_weightZeroPart_away hTS s1⟩ ⟨tt, htA⟩ rA _ hspan hu hru hloc
  have hjf : j ⟨_, mem_weightZeroPart_away hTS s1⟩ = ⟨_, mem_weightZeroPart_away hTS (s1 * tt)⟩ := Subtype.ext (hjc _)
  rw [hjf] at key
  have hM : (character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ exponentWeight H a = 0} ∪ Set.range fun i => (y i : K'')) ⊆
      (weightZeroPart (K' := K') (away E (s1 * tt)) : Set K'') := by
    refine Set.union_subset (character_image_subset_weightZeroPart H hT (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E _)) ?_
    rintro _ ⟨i, rfl⟩; exact hAA' (y i).2
  refine ⟨mem_weightZeroPart_away hTS _, hM, fun ω => Submodule.span_mono ?_ (key ω)⟩
  rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hzM : (z : K'') ∈ character H '' {a | a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc ∧ exponentWeight H a = 0} ∪
      Set.range fun i => (y i : K'') := by
    rcases hz with ⟨b, hb, hw, he, -⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨b, ⟨hb, hw⟩, he.symm⟩
    · exact Or.inr ⟨i, rfl⟩
  exact ⟨⟨z, hzM⟩, congrArg (D ℤ _) (congrArg (Ideal.Quotient.mk _) (Subtype.ext (hjc z).symm))⟩

end
end UnramifiedChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

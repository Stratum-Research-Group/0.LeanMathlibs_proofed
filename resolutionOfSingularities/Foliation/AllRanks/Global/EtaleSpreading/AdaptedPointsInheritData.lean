import Foliation.AllRanks.Global.EtaleSpreading.AdaptedPointsWeakData

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem adaptedPoints_inheritData : AdaptedNbhdPointsAreStrongVG K F X π := by
  intro hS P V hV y' hy'
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hpt : IsPoint y' := Seeing.isPoint_of_mem_isVariety P.isNormalVariety (hV.1.1 hy')
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, ((P.equations i : K) : E) = P.roots i ^ P.rootDegree := fun i => (P.isStronglyVeryGood_roots.1.1.2.2.1 i).symm
  have hGR : ∀ i, P.equations i ∈ y' := fun i => (centre_eq_iUnion_dataZeros hS P V hV).2 i y' hy'
  have hn0 : ∀ i, P.roots i ≠ 0 := vgPoint_root_ne_zero P
  refine ⟨?_, fun r'' e he fπ' hfπ' => ⟨adaptedPoint_isWeaklyVeryGood K F X π hS P V hV hy' e he, ?_⟩⟩
  · obtain ⟨J, -, -, -, hprinc⟩ := P.isNormalizedBlowupModel
    obtain ⟨g, -, hg⟩ := hprinc y' (hV.1.1 hy')
    exact ⟨g, hg⟩
  obtain ⟨a, ha, h5a⟩ := centreGenerator_eq_unit_mul_monomial K F X π hS P V hV
  refine ⟨a ∘ e, fun t => ha (e t), fun M hM => ?_⟩
  have hf0 : fπ' ≠ 0 := centreGenerator_ne_zero P (hV.1.1 hy') hfπ'
  have hUnit : ∀ i, i ∉ Set.range e → IsUnitIn y' (P.equations i) := fun i hi =>
    isUnitIn_of_mem_of_not_nonUnits (hGR i) (fun h => hi ((he i).2 h))

  have hN0 : (∏ i, P.roots i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hn0 i))
  have hGpE : (((∏ i, P.equations i ^ a i : K)) : E) = (∏ i, P.roots i ^ a i) ^ P.rootDegree := by
    push_cast
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => by rw [hGn i]; ring)
  have hGp0 : (∏ i, P.equations i ^ a i : K) ≠ 0 := by
    intro h0
    have : (((∏ i, P.equations i ^ a i : K)) : E) = 0 := by rw [h0]; rfl
    rw [hGpE] at this
    exact hN0 (pow_eq_zero_iff hm.ne' |>.mp this)
  have hhU : IsUnitIn y' (fπ' ^ P.rootDegree / ∏ i, P.equations i ^ a i) := by
    have hgy : ∀ M' : Ideal (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree), M'.IsMaximal →
        ((fπ' : E) / ∏ i, P.roots i ^ a i) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M' ∧
        ((fπ' : E) / ∏ i, P.roots i ^ a i)⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M' := by
      intro M' hM'
      obtain ⟨w, hw, hwi, hfw⟩ := h5a y' hy' fπ' hfπ' M' hM'
      have ee : (fπ' : E) / ∏ i, P.roots i ^ a i = w := by rw [hfw]; field_simp
      rw [ee]; exact ⟨hw, hwi⟩
    have h1 := mem_of_forall_maximal_mem_localisation _ (fun M' hM' => (hgy M' hM').1)
    have h2 := mem_of_forall_maximal_mem_localisation _ (fun M' hM' => (hgy M' hM').2)
    have e1 : (((fπ' ^ P.rootDegree / ∏ i, P.equations i ^ a i : K)) : E) = ((fπ' : E) / ∏ i, P.roots i ^ a i) ^ P.rootDegree := by
      rw [div_pow, ← hGpE]; push_cast; rfl
    have e2 : ((((fπ' ^ P.rootDegree / ∏ i, P.equations i ^ a i)⁻¹ : K)) : E) = (((fπ' : E) / ∏ i, P.roots i ^ a i)⁻¹) ^ P.rootDegree := by
      rw [IntermediateField.coe_inv, e1, inv_pow]
    refine ⟨mem_of_isIntegral_toE hpt ?_, div_ne_zero (pow_ne_zero _ hf0) hGp0, mem_of_isIntegral_toE hpt ?_⟩
    · rw [e1]; exact (Subalgebra.pow_mem _ h1 _).1
    · rw [e2]; exact (Subalgebra.pow_mem _ h2 _).1

  have hmap : (Finset.univ.map e : Finset (Fin P.numEquations)) = Finset.univ.filter (fun i => i ∈ Set.range e) := by
    ext i; simp [Finset.mem_map, Set.mem_range]
  have hsplit : (∏ i, P.equations i ^ a i : K) = (∏ t, P.equations (e t) ^ a (e t)) *
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ Set.range e), P.equations i ^ a i := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ Set.range e), ← hmap,
      Finset.prod_map]
  have hQU : IsUnitIn y' (∏ i ∈ Finset.univ.filter (fun i => i ∉ Set.range e), P.equations i ^ a i) :=
    LocalGoodness.isUnitIn_prod _ (fun i hi => LocalGoodness.isUnitIn_pow (hUnit i (Finset.mem_filter.1 hi).2) _)
  have hP1 : (∏ t, P.equations (e t) ^ a (e t) : K) ≠ 0 := by
    intro h0; apply hGp0; rw [hsplit, h0, zero_mul]
  have hwU : IsUnitIn y' (fπ' ^ P.rootDegree / ∏ t, P.equations (e t) ^ a (e t)) := by
    have ee : fπ' ^ P.rootDegree / ∏ t, P.equations (e t) ^ a (e t) = (fπ' ^ P.rootDegree / ∏ i, P.equations i ^ a i) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ Set.range e), P.equations i ^ a i := by
      rw [hsplit]
      have hQ0 := hQU.2.1
      field_simp
    rw [ee]; exact isUnitIn_mul hhU hQU

  have hN'0 : (∏ t, (P.roots ∘ e) t ^ (a ∘ e) t) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun t _ => pow_ne_zero _ (hn0 (e t)))
  have hG'E : (((∏ t, P.equations (e t) ^ a (e t) : K)) : E) = (∏ t, (P.roots ∘ e) t ^ (a ∘ e) t) ^ P.rootDegree := by
    push_cast
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun t _ => by simp only [Function.comp_apply]; rw [hGn (e t)]; ring)
  have e1 : (((fπ' ^ P.rootDegree / ∏ t, P.equations (e t) ^ a (e t) : K)) : E) = ((fπ' : E) / ∏ t, (P.roots ∘ e) t ^ (a ∘ e) t) ^ P.rootDegree := by
    rw [div_pow, ← hG'E]; push_cast; rfl
  have e2 : ((((fπ' ^ P.rootDegree / ∏ t, P.equations (e t) ^ a (e t))⁻¹ : K)) : E) =
      (((fπ' : E) / ∏ t, (P.roots ∘ e) t ^ (a ∘ e) t)⁻¹) ^ P.rootDegree := by
    rw [IntermediateField.coe_inv, e1, inv_pow]
  have hint : ∀ z : E, z ^ P.rootDegree ∈ Statement.mapToExtension K y' → IsIntegral (Statement.mapToExtension K y') z := fun z hz =>
    IsIntegral.of_pow hm (by
      have := isIntegral_algebraMap (R := Statement.mapToExtension K y') (A := E) (x := (⟨z ^ P.rootDegree, hz⟩ : Statement.mapToExtension K y'))
      simpa using this)
  have hsK : ∀ t, (P.roots ∘ e) t ∈ kummerExtension K (P.roots ∘ e) P.rootDegree := fun t =>
    (IntermediateField.subset_adjoin K _ (Or.inl ⟨t, rfl⟩) : (P.roots ∘ e) t ∈ IntermediateField.adjoin K _)
  have hwK : (fπ' : E) / ∏ t, (P.roots ∘ e) t ^ (a ∘ e) t ∈ kummerExtension K (P.roots ∘ e) P.rootDegree :=
    div_mem (Local.Uniformization.mem_kprime_of_mem K (P.roots ∘ e) P.rootDegree fπ'.2) (prod_mem (fun t _ => pow_mem (hsK t) _))
  have hwO : (fπ' : E) / ∏ t, (P.roots ∘ e) t ^ (a ∘ e) t ∈ kummerNormalization K (Statement.mapToExtension K y') (P.roots ∘ e) P.rootDegree :=
    ⟨hint _ (by rw [← e1]; exact Subalgebra.mem_map.mpr ⟨_, hwU.1, rfl⟩), hwK⟩
  have hwO' : ((fπ' : E) / ∏ t, (P.roots ∘ e) t ^ (a ∘ e) t)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K y') (P.roots ∘ e) P.rootDegree :=
    ⟨hint _ (by rw [← e2]; exact Subalgebra.mem_map.mpr ⟨_, hwU.2.2, rfl⟩), (kummerExtension K (P.roots ∘ e) P.rootDegree).inv_mem hwK⟩
  refine ⟨(fπ' : E) / ∏ t, (P.roots ∘ e) t ^ (a ∘ e) t, le_locAt_maximal _ hM hwO, le_locAt_maximal _ hM hwO', ?_⟩
  field_simp

theorem adaptedNbhdProperties_of_exists_of_preGood (h1 : AdaptedNbhdExists K F X π) (h4 : AdaptedNbhdIsPreGood K F X π) : AdaptedNbhdProperties K F X π :=
  ⟨h1, adaptedNbhdOfSubset K F X π, adaptedPoints_inheritData K F X π, h4, adaptedNeighbourhood_centreStructure K F X π, centreGenerator_eq_unit_mul_monomial K F X π⟩

end Foliation.AllRanks.Global.EtaleSpreading

import Foliation.AllRanks.Global.EtaleSpreading.CentreGeneratorMonomial
import Foliation.AllRanks.Local.Slicing.BoundaryIndEtale

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isPartOfRegularSystem_comp {O : Type*} [CommRing O] [IsLocalRing O] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (x : ι → O) (e : ι' ≃ ι) (h : CodimOne.Local.Statement.IsPartOfRegularSystem x) : CodimOne.Local.Statement.IsPartOfRegularSystem (x ∘ e) := by
  obtain ⟨d, nl, hspan, hdim⟩ := h
  refine ⟨d, nl, ?_, ?_⟩
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]; exact hspan
  · rw [Fintype.card_congr e]; exact hdim

theorem inv_mem_of_inv_mem_locAt_onor [Desingularization.PerfectBaseField k] {y' : Subalgebra k K} (hpt : IsPoint y') {r : ℕ} (n : Fin r → E) (m : ℕ)
    (M : Ideal (kummerNormalization K (Statement.mapToExtension K y') n m)) (hM : M.IsMaximal) {z : E} (hz : z ∈ Statement.mapToExtension K y')
    (hzi : z⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') n m) M) : z⁻¹ ∈ Statement.mapToExtension K y' := by
  by_contra hno
  have hz0 : z ≠ 0 := by rintro rfl; apply hno; rw [inv_zero]; exact zero_mem _
  have hle : Statement.mapToExtension K y' ≤ kummerNormalization K (Statement.mapToExtension K y') n m := Local.Uniformization.le_onor K _ (mem_of_mem_toE K y') n m
  letI : Algebra (Statement.mapToExtension K y') (kummerNormalization K (Statement.mapToExtension K y') n m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (Statement.mapToExtension K y') (kummerNormalization K (Statement.mapToExtension K y') n m) := Local.Uniformization.onor_isIntegral K _ n m hle
  haveI : IsLocalRing (Statement.mapToExtension K y') := (Local.Assembly.toE_localNoetherianNormal_of_isPoint K y' hpt).1
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Statement.mapToExtension K y') M
  have he := IsLocalRing.eq_maximalIdeal hmax
  have hy : (⟨z, hz⟩ : Statement.mapToExtension K y') ∈ maximalIdeal (Statement.mapToExtension K y') := by
    refine (IsLocalRing.mem_maximalIdeal _).2 (fun hu => ?_)
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : z * (w : E) = 1 := by have := congrArg Subtype.val hw; simpa using this
    apply hno
    rw [← eq_inv_of_mul_eq_one_right hw']
    exact w.2
  rw [← he] at hy
  have hy' : algebraMap (Statement.mapToExtension K y') (kummerNormalization K (Statement.mapToExtension K y') n m) ⟨z, hz⟩ ∈ M := hy
  obtain ⟨a, b, hb, hab⟩ := (Local.Slicing.mem_localizationAt_iff (kummerNormalization K (Statement.mapToExtension K y') n m) M hM.isPrime z⁻¹).1 hzi
  apply hb
  have hb0 : (b : E) ≠ 0 := by
    intro h0; apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]; exact M.zero_mem
  have hmul := M.mul_mem_right a hy'
  convert hmul using 1
  apply Subtype.ext
  show (b : E) = z * (a : E)
  have : (a : E) = z⁻¹ * b := by rw [hab]; field_simp
  rw [this, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]

variable (K F X π)

theorem adaptedPoint_isWeaklyVeryGood (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (V : Model k K) (hV : IsAdaptedNbhd P V)
    {y' : Subalgebra k K} (hy' : y' ∈ V) {r'' : ℕ} (e : Fin r'' ↪ Fin P.numEquations)
    (he : ∀ i, i ∈ Set.range e ↔ P.equations i ∈ nonUnits y') :
    IsWeaklyVeryGood K F (Statement.mapToExtension K y') (toEFamily (P.equations ∘ e)) (P.roots ∘ e) P.rootDegree := by
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : IsAlgClosed E := hS.2.2.1
  haveI : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hpt : IsPoint y' := Seeing.isPoint_of_mem_isVariety P.isNormalVariety (hV.1.1 hy')
  obtain ⟨hloc, hnoeth, hic, hft, hfr⟩ := Local.Assembly.toE_localNoetherianNormal_of_isPoint K y' hpt
  haveI := hloc
  haveI := hnoeth
  haveI := hic
  haveI := hft
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, ((P.equations i : K) : E) = P.roots i ^ P.rootDegree := fun i => (P.isStronglyVeryGood_roots.1.1.2.2.1 i).symm
  have hGR : ∀ i, P.equations i ∈ y' := fun i => (centre_eq_iUnion_dataZeros hS P V hV).2 i y' hy'
  have hGO : ∀ i, ((P.equations i : K) : E) ∈ Statement.mapToExtension K y' := fun i => Subalgebra.mem_map.mpr ⟨_, hGR i, rfl⟩
  have hUnit : ∀ i, i ∉ Set.range e → IsUnitIn y' (P.equations i) := fun i hi =>
    isUnitIn_of_mem_of_not_nonUnits (hGR i) (fun h => hi ((he i).2 h))
  have hn0 : ∀ i, P.roots i ≠ 0 := vgPoint_root_ne_zero P

  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree)
  obtain ⟨hreg0, nb0, hnb0, hbd0, hgg0⟩ := hV.2.2.2.1 y' hy' M₀ hM₀
  haveI := hreg0
  have hnO : ∀ i, P.roots i ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ := fun i =>
    le_locAt_maximal _ hM₀ (hV.2.2.1 y' hy' i)
  have hiff : ∀ i, i ∈ Set.range e ↔ (P.roots i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ := by
    intro i
    constructor
    · intro hi hinv
      have hG : ((P.equations i : K) : E)⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ := by
        rw [hGn, ← inv_pow]; exact Subalgebra.pow_mem _ hinv _
      have h2 := inv_mem_of_inv_mem_locAt_onor hpt P.roots P.rootDegree M₀ hM₀ (hGO i) hG
      obtain ⟨w, hw, hwz⟩ := Subalgebra.mem_map.mp h2
      have : w = (P.equations i)⁻¹ := Subtype.ext (by rw [IntermediateField.coe_inv]; exact hwz)
      exact ((he i).1 hi).2 ⟨hGR i, fun h0 => hn0 i (by
        have : P.roots i ^ P.rootDegree = 0 := by rw [← hGn, h0]; rfl
        exact (pow_eq_zero_iff hm.ne').mp this), this ▸ hw⟩
    · intro hinv
      by_contra hi
      apply hinv
      have hu := hUnit i hi
      have hGi : ((P.equations i : K) : E)⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ := by
        rw [← IntermediateField.coe_inv]
        exact le_locAt_maximal _ hM₀ (Local.Uniformization.le_onor K _ (mem_of_mem_toE K y') _ _
          (Subalgebra.mem_map.mpr ⟨_, hu.2.2, rfl⟩))
      have ee : (P.roots i)⁻¹ = P.roots i ^ (P.rootDegree - 1) * ((P.equations i : K) : E)⁻¹ := by
        obtain ⟨m', hm'⟩ : ∃ m', P.rootDegree = m' + 1 := ⟨P.rootDegree - 1, by omega⟩
        rw [hGn, hm', Nat.add_sub_cancel, pow_succ]
        have := hn0 i
        field_simp
      rw [ee]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hnO i) _) hGi
  let eqv : Fin r'' ≃ {i : Fin P.numEquations // (P.roots i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀} :=
    Equiv.ofBijective (fun t => ⟨e t, (hiff (e t)).1 ⟨t, rfl⟩⟩)
      ⟨fun t₁ t₂ h => e.injective (congrArg Subtype.val h),
       fun ⟨i, hi⟩ => let ⟨t, ht⟩ := (hiff i).2 hi; ⟨t, Subtype.ext ht⟩⟩

  let J := {j : Fin P.numEquations // j ∉ Set.range e}
  let xJ : Fin (Fintype.card J) → E := fun t => P.roots ((Fintype.equivFin J).symm t).1
  let F0 : IntermediateField K E := IntermediateField.adjoin K (Set.range xJ ∪ Set.range (P.roots ∘ e))
  have hnF0 : ∀ i, P.roots i ∈ F0 := by
    intro i
    apply IntermediateField.subset_adjoin
    by_cases hi : i ∈ Set.range e
    · obtain ⟨t, rfl⟩ := hi; exact Or.inr ⟨t, rfl⟩
    · refine Or.inl ⟨Fintype.equivFin J ⟨i, hi⟩, ?_⟩
      show P.roots ((Fintype.equivFin J).symm (Fintype.equivFin J ⟨i, hi⟩)).1 = P.roots i
      rw [Equiv.symm_apply_apply]
  have hKF0 : ∀ z, z ∈ kummerExtension K P.roots P.rootDegree → z ∈ F0 := by
    intro z hz
    have hle : IntermediateField.adjoin K (Set.range P.roots ∪ {z : E | z ^ P.rootDegree = 1}) ≤ F0 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (⟨i, rfl⟩ | hw)
      · exact hnF0 i
      · exact F0.algebraMap_mem ⟨w, KummerCharts.mem_intermediateField_of_pow_eq_one K hm hw⟩
    exact hle hz
  have hF0K : ∀ z, z ∈ F0 → z ∈ kummerExtension K P.roots P.rootDegree := by
    intro z hz
    have hle : F0 ≤ IntermediateField.adjoin K (Set.range P.roots ∪ {z : E | z ^ P.rootDegree = 1}) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨_, rfl⟩)
      · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨_, rfl⟩)
    exact hle hz
  have hx : ∀ t, Local.Slicing.IsUnitIn (Statement.mapToExtension K y') (xJ t ^ P.rootDegree) := by
    intro t
    have hu := hUnit _ ((Fintype.equivFin J).symm t).2
    show Local.Slicing.IsUnitIn (Statement.mapToExtension K y') (P.roots ((Fintype.equivFin J).symm t).1 ^ P.rootDegree)
    rw [← hGn]
    refine ⟨hGO _, fun h0 => hu.2.1 (Subtype.ext h0), ?_⟩
    rw [← IntermediateField.coe_inv]
    exact Subalgebra.mem_map.mpr ⟨_, hu.2.2, rfl⟩
  have hs : ∀ t, (P.roots ∘ e) t ^ P.rootDegree ∈ Statement.mapToExtension K y' := fun t => by
    show P.roots (e t) ^ P.rootDegree ∈ Statement.mapToExtension K y'
    rw [← hGn]; exact hGO _
  have ha : Local.Slicing.normalizationIn K (Statement.mapToExtension K y') F0 ≤ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ := by
    intro z hz
    obtain ⟨hzi, hzF⟩ := (Local.Slicing.mem_normalizationIn_iff K (Statement.mapToExtension K y') F0).1 hz
    exact le_locAt_maximal _ hM₀ ⟨hzi, hF0K z hzF⟩
  have hb : ∀ z ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀, ∃ a ∈ Local.Slicing.normalizationIn K (Statement.mapToExtension K y') F0,
      ∃ b ∈ Local.Slicing.normalizationIn K (Statement.mapToExtension K y') F0, b ≠ 0 ∧ b⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ ∧
        z = a / b := by
    intro z hz
    obtain ⟨a, b, hbM, hab⟩ := (Local.Slicing.mem_localizationAt_iff (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ hM₀.isPrime z).1 hz
    refine ⟨a, (Local.Slicing.mem_normalizationIn_iff K (Statement.mapToExtension K y') F0).2 ⟨a.2.1, hKF0 _ a.2.2⟩, b,
      (Local.Slicing.mem_normalizationIn_iff K (Statement.mapToExtension K y') F0).2 ⟨b.2.1, hKF0 _ b.2.2⟩, ?_, ?_, hab⟩
    · intro h0; apply hbM
      have : b = 0 := Subtype.ext h0
      rw [this]; exact M₀.zero_mem
    · exact (Local.Slicing.mem_localizationAt_iff (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ hM₀.isPrime _).2 ⟨1, b, hbM, by simp⟩
  have hc : ∀ z ∈ Statement.mapToExtension K y', z⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀ → z⁻¹ ∈ Statement.mapToExtension K y' :=
    fun z hz hzi => inv_mem_of_inv_mem_locAt_onor hpt P.roots P.rootDegree M₀ hM₀ hz hzi
  have hvg := fun (M : Ideal (kummerNormalization K (Statement.mapToExtension K y') (P.roots ∘ e) P.rootDegree)) (hM : M.IsMaximal) =>
    Local.Slicing.isFreeStronglyGoodAt_kummerNormalization_of_regular_cover K F (Statement.mapToExtension K y') (mem_of_mem_toE K y') hfr hm xJ (P.roots ∘ e) hx hs F0 rfl
      (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K y') P.roots P.rootDegree) M₀) ha hb hc (nb0 ∘ eqv) (fun t => hnb0 (eqv t))
      (isPartOfRegularSystem_comp nb0 eqv hbd0) ((Local.Assembly.isFreeStronglyGoodAt_comp_equiv_iff K F _ nb0 eqv).2 hgg0) M hM
  refine ⟨⟨hm, fun t => hGO (e t), fun t => (P.isStronglyVeryGood_roots.1.1.2.2.1 (e t)), fun M hM => ?_⟩, fun M hM => ?_⟩
  · obtain ⟨hr, nb, hnb, hbd, -⟩ := hvg M hM
    exact ⟨hr, nb, hnb, hbd⟩
  · obtain ⟨-, nb, hnb, -, hgg⟩ := hvg M hM
    exact ⟨nb, hnb, hgg⟩

end Foliation.AllRanks.Global.EtaleSpreading

import Foliation.AllRanks.Local.TowerCharts.AdjoinBoundaryLoc

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists CodimOne.CurvesInputs IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem locAt_Pn_locAt_Pn_le (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) :
    localizationAt (localizationAt H S.residueEvalKernel) S.residueEvalKernel ≤ localizationAt H S.residueEvalKernel := by
  refine Algebra.adjoin_le ?_
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem ha (inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hHO hb hbP)

theorem adjoin_le_locAt_Pn (hS : S.IsStandardRings) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) {ι : Type*} (h : ι → E)
    (hh : ∀ j, h j ∈ H) (hF : IntermediateField.adjoin k (Set.range h) ≤ FTaField_of_isStdRg hS) {x : E}
    (hx : x ∈ IntermediateField.adjoin k (Set.range h)) : x ∈ localizationAt H S.residueEvalKernel := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact le_localizationAt_Pn_of_isStdRg hS H (hh j)
  | algebraMap r => exact (localizationAt H S.residueEvalKernel).algebraMap_mem r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy
  | inv x hxF hx =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact zero_mem _
    · exact inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hHO hx (ev_ne_zero_of_mem_of_le_liftFieldAlgClosure hS hF hxF h0)

theorem coe_inclusion_toRingHom {A B : Subalgebra k E} (h : A ≤ B) (x : A) :
    (((Subalgebra.inclusion h).toRingHom x : B) : E) = (x : E) := rfl

theorem isLocalHom_inclusion_of_isUnit {A B : Subalgebra k E} (h : A ≤ B)
    (H : ∀ x : A, IsUnit ((Subalgebra.inclusion h).toRingHom x) → IsUnit x) :
    IsLocalHom (Subalgebra.inclusion h).toRingHom := ⟨H⟩

theorem adjoinBoundaryLoc_mono {F1 F2 : IntermediateField k E} (h12 : F1 ≤ F2) : adjoinBoundaryLoc S F1 ≤ adjoinBoundaryLoc S F2 :=
  localizationAt_mono_left (Algebra.adjoin_mono (Set.union_subset_union_left _ fun _ hx => h12 hx)) S.residueEvalKernel

theorem adjoinBoundaryLoc_inclusion_isLocalHom (hS : S.IsStandardRings) {F1 F2 : IntermediateField k E} (hF1 : F1 ≤ FTaField_of_isStdRg hS)
    (hF2 : F2 ≤ FTaField_of_isStdRg hS) (hC : adjoinBoundaryLoc S F1 ≤ adjoinBoundaryLoc S F2) : IsLocalHom (Subalgebra.inclusion hC).toRingHom :=
  isLocalHom_inclusion_of_isUnit hC fun x hx => (isUnit_adjoinBoundaryLoc_iff hS hF1 x).2 (by
    have h2 := (isUnit_adjoinBoundaryLoc_iff hS hF2 _).1 hx
    rwa [coe_inclusion_toRingHom] at h2)

theorem adjoinBoundaryLoc_essFiniteType (hS : S.IsStandardRings) {F1 F2 : IntermediateField k E} (hF2 : F2 ≤ FTaField_of_isStdRg hS)
    {ι : Type u} [Finite ι] (h : ι → E) (hgen : F2 = IntermediateField.adjoin k (Set.range h))
    (hC : adjoinBoundaryLoc S F1 ≤ adjoinBoundaryLoc S F2) :
    @Algebra.EssFiniteType (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) _ _ (Subalgebra.inclusion hC).toRingHom.toAlgebra := by
  classical
  letI : Algebra (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) := (Subalgebra.inclusion hC).toRingHom.toAlgebra
  have hmem : ∀ j, h j ∈ F2 := fun j => by rw [hgen]; exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  let D0h : Subalgebra k E := Algebra.adjoin k (Set.range h ∪ Set.range S.regularParams)
  have hD0O : D0h ≤ S.strictHenselization := Algebra.adjoin_le (by
    rintro x (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_Osh_of_le_liftFieldAlgClosure hS hF2 (hmem j)
    · exact n_mem_Osh_of_isStdRg hS i)
  have hD0C : D0h ≤ adjoinBoundaryLoc S F2 := (Algebra.adjoin_mono (Set.union_subset_union_left _ (by
    rintro _ ⟨j, rfl⟩; exact hmem j))).trans (adjoinBoundary_le_adjoinBoundaryLoc hS)
  have hCD0 : adjoinBoundaryLoc S F2 ≤ localizationAt D0h S.residueEvalKernel := by
    refine le_trans (localizationAt_mono_left ?_ S.residueEvalKernel) (locAt_Pn_locAt_Pn_le hS hD0O)
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨i, rfl⟩)
    · rw [hgen] at hx hF2
      exact adjoin_le_locAt_Pn hS hD0O h (fun j => Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)) hF2 hx
    · exact le_localizationAt_Pn_of_isStdRg hS _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  letI iD : Algebra D0h (adjoinBoundaryLoc S F2) := (Subalgebra.inclusion hD0C).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (adjoinBoundaryLoc S F2) (evKernelIdeal hS D0h hD0O) :=
    isLocalizationAtPrime_evKernelIdeal_of_between hS hD0O hD0C hCD0
      (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoinBoundary_le_Osh hS hF2) (hD0C hb) h0)
  have hfin : (Set.range h ∪ Set.range S.regularParams).Finite := (Set.finite_range h).union (Set.finite_range _)
  haveI : Algebra.FiniteType k D0h := by
    refine (Subalgebra.fg_iff_finiteType _).1 ?_
    have := Subalgebra.fg_adjoin_finset (R := k) hfin.toFinset
    rwa [hfin.coe_toFinset] at this
  haveI : Algebra.EssFiniteType D0h (adjoinBoundaryLoc S F2) :=
    Algebra.EssFiniteType.of_isLocalization (adjoinBoundaryLoc S F2) (evKernelIdeal hS D0h hD0O).primeCompl
  haveI : IsScalarTower k D0h (adjoinBoundaryLoc S F2) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType k (adjoinBoundaryLoc S F2) := Algebra.EssFiniteType.comp k D0h (adjoinBoundaryLoc S F2)
  haveI : IsScalarTower k (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.EssFiniteType.of_comp k (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2)

theorem map_maximalIdeal_adjoinBoundaryLoc (hS : S.IsStandardRings) {F1 F2 : IntermediateField k E} (hF1 : F1 ≤ FTaField_of_isStdRg hS)
    (hF2 : F2 ≤ FTaField_of_isStdRg hS) (hC : adjoinBoundaryLoc S F1 ≤ adjoinBoundaryLoc S F2) [IsLocalRing (adjoinBoundaryLoc S F1)] [IsLocalRing (adjoinBoundaryLoc S F2)] :
    (maximalIdeal (adjoinBoundaryLoc S F1)).map (Subalgebra.inclusion hC).toRingHom = maximalIdeal (adjoinBoundaryLoc S F2) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, isUnit_adjoinBoundaryLoc_iff hS hF2, not_not]
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_adjoinBoundaryLoc_iff hS hF1, not_not] at hx
    rw [coe_inclusion_toRingHom]
    exact hx
  · intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_adjoinBoundaryLoc_iff hS hF2, not_not] at hx
    refine (Ideal.span_le.2 ?_) (mem_span_n_of_ev_eq_zero hS hF2 x hx)
    rintro y ⟨i, hi⟩
    have hy : y = (Subalgebra.inclusion hC).toRingHom ⟨S.regularParams i, n_mem_adjoinBoundaryLoc hS i⟩ := Subtype.ext (by
      rw [coe_inclusion_toRingHom]; exact hi)
    rw [hy]
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_adjoinBoundaryLoc_iff hS hF1, not_not]
    exact ev_n_eq_zero_of_isStdRg hS i

set_option maxHeartbeats 1600000 in

theorem adjoinBoundaryLoc_residueField_finite (hS : S.IsStandardRings) {F1 F2 : IntermediateField k E} (hF1 : F1 ≤ FTaField_of_isStdRg hS)
    (hF2 : F2 ≤ FTaField_of_isStdRg hS) {ι : Type u} [Finite ι] (h : ι → E)
    (hgen : F2 = IntermediateField.adjoin k (Set.range h)) (halg : ∀ j, IsAlgebraic F1 (h j))
    (hC : adjoinBoundaryLoc S F1 ≤ adjoinBoundaryLoc S F2) [IsLocalRing (adjoinBoundaryLoc S F1)] [IsLocalRing (adjoinBoundaryLoc S F2)] :
    letI : Algebra (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) := (Subalgebra.inclusion hC).toRingHom.toAlgebra
    haveI : IsLocalHom (algebraMap (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2)) := adjoinBoundaryLoc_inclusion_isLocalHom hS hF1 hF2 hC
    Module.Finite (ResidueField (adjoinBoundaryLoc S F1)) (ResidueField (adjoinBoundaryLoc S F2)) := by
  classical
  letI : Algebra (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) := (Subalgebra.inclusion hC).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2)) := adjoinBoundaryLoc_inclusion_isLocalHom hS hF1 hF2 hC
  have hmem : ∀ j, h j ∈ F2 := fun j => by rw [hgen]; exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  let β : ι → ResidueField (adjoinBoundaryLoc S F2) := fun j => residue (adjoinBoundaryLoc S F2) ⟨h j, mem_adjoinBoundaryLoc_of_mem hS (hmem j)⟩
  let ι1 : F1 →+* adjoinBoundaryLoc S F1 := (algebraMap F1 E).codRestrict (adjoinBoundaryLoc S F1).toSubring (fun x => mem_adjoinBoundaryLoc_of_mem hS x.2)
  let ι2 : F1 →+* adjoinBoundaryLoc S F2 := (algebraMap F1 E).codRestrict (adjoinBoundaryLoc S F2).toSubring (fun x => hC (mem_adjoinBoundaryLoc_of_mem hS x.2))
  have hcomp : (algebraMap (ResidueField (adjoinBoundaryLoc S F1)) (ResidueField (adjoinBoundaryLoc S F2))).comp ((residue (adjoinBoundaryLoc S F1)).comp ι1) =
      (residue (adjoinBoundaryLoc S F2)).comp ι2 := by
    refine RingHom.ext fun x => ?_
    have e : algebraMap (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) (ι1 x) = ι2 x := Subtype.ext (by
      rw [RingHom.algebraMap_toAlgebra, coe_inclusion_toRingHom, RingHom.codRestrict_apply, RingHom.codRestrict_apply])
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ResidueField.algebraMap_residue, e]
  have hint : ∀ j, IsIntegral (ResidueField (adjoinBoundaryLoc S F1)) (β j) := by
    intro j
    obtain ⟨p, hp0, hp⟩ := halg j
    refine IsAlgebraic.isIntegral ⟨p.map ((residue (adjoinBoundaryLoc S F1)).comp ι1),
      (Polynomial.map_ne_zero_iff ((residue (adjoinBoundaryLoc S F1)).comp ι1).injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have e0 : Polynomial.eval₂ ι2 (⟨h j, mem_adjoinBoundaryLoc_of_mem hS (hmem j)⟩ : adjoinBoundaryLoc S F2) p = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ p ι2 (adjoinBoundaryLoc S F2).val.toRingHom (⟨h j, mem_adjoinBoundaryLoc_of_mem hS (hmem j)⟩ : adjoinBoundaryLoc S F2)
      show ((adjoinBoundaryLoc S F2).val.toRingHom (Polynomial.eval₂ ι2 _ p)) = 0
      rw [this]
      rw [Polynomial.aeval_def] at hp
      exact hp
    show Polynomial.eval₂ ((residue (adjoinBoundaryLoc S F2)).comp ι2) (residue (adjoinBoundaryLoc S F2) ⟨h j, mem_adjoinBoundaryLoc_of_mem hS (hmem j)⟩) p = 0
    rw [← Polynomial.hom_eval₂, e0, map_zero]
  let Fg := IntermediateField.adjoin (ResidueField (adjoinBoundaryLoc S F1)) (Set.range β)
  have hres_alg : ∀ r : k, residue (adjoinBoundaryLoc S F2) (algebraMap k (adjoinBoundaryLoc S F2) r) ∈ Fg := by
    intro r
    have : algebraMap k (adjoinBoundaryLoc S F2) r = algebraMap (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) (algebraMap k (adjoinBoundaryLoc S F1) r) :=
      Subtype.ext rfl
    rw [this, ← ResidueField.algebraMap_residue]
    exact Fg.algebraMap_mem _
  have hF2res : ∀ y (hy : y ∈ F2), residue (adjoinBoundaryLoc S F2) ⟨y, mem_adjoinBoundaryLoc_of_mem hS hy⟩ ∈ Fg := by
    intro y hy
    have hy' := hy
    rw [hgen] at hy'
    induction hy' using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap r => exact hres_alg r
    | add x y hx' hy' ihx ihy =>
      have hx2 : x ∈ F2 := by rw [hgen]; exact hx'
      have hy2 : y ∈ F2 := by rw [hgen]; exact hy'
      have e : (⟨x + y, mem_adjoinBoundaryLoc_of_mem hS (add_mem hx2 hy2)⟩ : adjoinBoundaryLoc S F2) = ⟨x, mem_adjoinBoundaryLoc_of_mem hS hx2⟩ + ⟨y, mem_adjoinBoundaryLoc_of_mem hS hy2⟩ :=
        Subtype.ext rfl
      rw [e, map_add]; exact add_mem (ihx hx2) (ihy hy2)
    | mul x y hx' hy' ihx ihy =>
      have hx2 : x ∈ F2 := by rw [hgen]; exact hx'
      have hy2 : y ∈ F2 := by rw [hgen]; exact hy'
      have e : (⟨x * y, mem_adjoinBoundaryLoc_of_mem hS (mul_mem hx2 hy2)⟩ : adjoinBoundaryLoc S F2) = ⟨x, mem_adjoinBoundaryLoc_of_mem hS hx2⟩ * ⟨y, mem_adjoinBoundaryLoc_of_mem hS hy2⟩ :=
        Subtype.ext rfl
      rw [e, map_mul]; exact mul_mem (ihx hx2) (ihy hy2)
    | inv x hx' ihx =>
      have hx2 : x ∈ F2 := by rw [hgen]; exact hx'
      by_cases h0 : x = 0
      · have e : (⟨x⁻¹, mem_adjoinBoundaryLoc_of_mem hS (inv_mem hx2)⟩ : adjoinBoundaryLoc S F2) = 0 := Subtype.ext (by show x⁻¹ = 0; rw [h0, inv_zero])
        rw [e, map_zero]; exact zero_mem _
      · have e : (⟨x, mem_adjoinBoundaryLoc_of_mem hS hx2⟩ : adjoinBoundaryLoc S F2) * ⟨x⁻¹, mem_adjoinBoundaryLoc_of_mem hS (inv_mem hx2)⟩ = 1 :=
          Subtype.ext (mul_inv_cancel₀ h0)
        have e2 := congrArg (residue (adjoinBoundaryLoc S F2)) e
        rw [map_mul, map_one] at e2
        rw [eq_inv_of_mul_eq_one_right e2]
        exact inv_mem (ihx hx2)
  have hDres : ∀ y (hy : y ∈ adjoinBoundary S F2), residue (adjoinBoundaryLoc S F2) ⟨y, adjoinBoundary_le_adjoinBoundaryLoc hS hy⟩ ∈ Fg := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨i, rfl⟩
      · exact hF2res x hx
      · have : residue (adjoinBoundaryLoc S F2) ⟨S.regularParams i, adjoinBoundary_le_adjoinBoundaryLoc hS (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩ = 0 := by
          rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_adjoinBoundaryLoc_iff hS hF2, not_not]
          exact ev_n_eq_zero_of_isStdRg hS i
        rw [this]; exact zero_mem _
    | algebraMap r => exact hres_alg r
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, adjoinBoundary_le_adjoinBoundaryLoc hS (add_mem hx hy)⟩ : adjoinBoundaryLoc S F2) = ⟨x, adjoinBoundary_le_adjoinBoundaryLoc hS hx⟩ + ⟨y, adjoinBoundary_le_adjoinBoundaryLoc hS hy⟩ :=
        Subtype.ext rfl
      rw [e, map_add]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, adjoinBoundary_le_adjoinBoundaryLoc hS (mul_mem hx hy)⟩ : adjoinBoundaryLoc S F2) = ⟨x, adjoinBoundary_le_adjoinBoundaryLoc hS hx⟩ * ⟨y, adjoinBoundary_le_adjoinBoundaryLoc hS hy⟩ :=
        Subtype.ext rfl
      rw [e, map_mul]; exact mul_mem ihx ihy
  have hgen' : ∀ z : ResidueField (adjoinBoundaryLoc S F2), z ∈ Fg := by
    intro z
    obtain ⟨x, rfl⟩ := residue_surjective z
    obtain ⟨a, ha, b, hb, hb0, hxe⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS (adjoinBoundary_le_Osh hS hF2) x.2
    have hbne : b ≠ 0 := fun h => hb0 (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
    have hbi : b⁻¹ ∈ adjoinBoundaryLoc S F2 := inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoinBoundary_le_Osh hS hF2) (adjoinBoundary_le_adjoinBoundaryLoc hS hb) hb0
    have e1 : x = ⟨a, adjoinBoundary_le_adjoinBoundaryLoc hS ha⟩ * ⟨b⁻¹, hbi⟩ := Subtype.ext (by rw [hxe, div_eq_mul_inv]; rfl)
    have e2 : (⟨b, adjoinBoundary_le_adjoinBoundaryLoc hS hb⟩ : adjoinBoundaryLoc S F2) * ⟨b⁻¹, hbi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hbne)
    have e3 := congrArg (residue (adjoinBoundaryLoc S F2)) e2
    rw [map_mul, map_one] at e3
    rw [e1, map_mul, eq_inv_of_mul_eq_one_right e3]
    exact mul_mem (hDres a ha) (inv_mem (hDres b hb))
  exact finite_of_adjoin_integral_generators β hint hgen'

theorem adjoinBoundaryLoc_essentiallyEtale (hS : S.IsStandardRings) {F1 F2 : IntermediateField k E} (hF2 : F2 ≤ FTaField_of_isStdRg hS)
    (h12 : F1 ≤ F2) {ι : Type u} [Finite ι] (h : ι → E) (hgen : F2 = IntermediateField.adjoin k (Set.range h))
    (halg : ∀ j, IsAlgebraic F1 (h j)) :
    IsLocalHom (Subalgebra.inclusion (adjoinBoundaryLoc_mono (S := S) h12)).toRingHom ∧
      @EssentiallyEtale (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) _ _ (Subalgebra.inclusion (adjoinBoundaryLoc_mono (S := S) h12)).toRingHom.toAlgebra := by
  haveI := hS.charZero
  have hF1 : F1 ≤ FTaField_of_isStdRg hS := h12.trans hF2
  have hC : adjoinBoundaryLoc S F1 ≤ adjoinBoundaryLoc S F2 := adjoinBoundaryLoc_mono h12
  have hloc := adjoinBoundaryLoc_inclusion_isLocalHom hS hF1 hF2 hC
  refine ⟨hloc, ?_⟩
  letI : Algebra (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) := (Subalgebra.inclusion hC).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2)) := hloc
  haveI := adjoinBoundaryLoc_isRegularLocalRing hS hF1
  haveI := adjoinBoundaryLoc_isRegularLocalRing hS hF2
  haveI := adjoinBoundaryLoc_essFiniteType hS hF2 h hgen hC
  have hd : ringKrullDim (adjoinBoundaryLoc S F1) = ringKrullDim (adjoinBoundaryLoc S F2) := by rw [ringKrullDim_adjoinBoundaryLoc hS hF1, ringKrullDim_adjoinBoundaryLoc hS hF2]
  have hmax := map_maximalIdeal_adjoinBoundaryLoc hS hF1 hF2 hC
  have hfinR := adjoinBoundaryLoc_residueField_finite hS hF1 hF2 h hgen halg hC
  haveI : CharZero (ResidueField (adjoinBoundaryLoc S F1)) :=
    (RingHom.charZero_iff ((residue (adjoinBoundaryLoc S F1)).comp (algebraMap k (adjoinBoundaryLoc S F1))).injective).1 inferInstance
  haveI : Algebra.IsAlgebraic (ResidueField (adjoinBoundaryLoc S F1)) (ResidueField (adjoinBoundaryLoc S F2)) := Algebra.IsAlgebraic.of_finite _ _
  have hsep : Algebra.IsSeparable (ResidueField (adjoinBoundaryLoc S F1)) (ResidueField (adjoinBoundaryLoc S F2)) := inferInstance
  exact essEtaleOfUnramifiedRegularSameDim_holds (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) hd hmax hfinR hsep

theorem adjoinBoundaryLoc_essentiallyEtale_of_finset (hS : S.IsStandardRings) {F1 F2 : IntermediateField k E} (hF2 : F2 ≤ FTaField_of_isStdRg hS)
    (h12 : F1 ≤ F2) (s : Finset E) (hgen : F2 = IntermediateField.adjoin k (s : Set E))
    (halg : ∀ x ∈ s, IsAlgebraic F1 x) :
    IsLocalHom (Subalgebra.inclusion (adjoinBoundaryLoc_mono (S := S) h12)).toRingHom ∧
      @EssentiallyEtale (adjoinBoundaryLoc S F1) (adjoinBoundaryLoc S F2) _ _ (Subalgebra.inclusion (adjoinBoundaryLoc_mono (S := S) h12)).toRingHom.toAlgebra := by
  have hgen' : F2 = IntermediateField.adjoin k (Set.range (fun x : s => (x : E))) := by
    rw [hgen, Subtype.range_coe_subtype]; rfl
  exact adjoinBoundaryLoc_essentiallyEtale hS hF2 h12 (fun x : s => (x : E)) hgen' (fun x => halg x.1 x.2)

end Foliation.AllRanks.Local.TowerCharts

import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.LogChartAlgebra.LocalSubringMaximalIdeal
import Desingularization.LogResolution.LogChartAlgebra.NormalVarieties
import Desingularization.LogResolution.LogChartAlgebra.FiniteNormalization
import Desingularization.LogResolution.FunctionFieldModels.AffineOpenCharts
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.OpenRegularLocus

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitIdeal (k K : Type u) [Field k] [Field K] [Algebra k K] : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {1}

theorem one_mem_radical_unitIdeal (R : Subalgebra k K) : (1 : K) ∈ Desingularization.LogRegularModels.radical R (unitIdeal k K R) :=
  ⟨one_mem R, 1, by
    rw [pow_one]
    exact Submodule.subset_span (Submodule.subset_span (Set.mem_singleton 1))⟩

theorem one_mem_unitIdeal (R : Subalgebra k K) : (1 : K) ∈ unitIdeal k K R :=
  Submodule.subset_span (Set.mem_singleton 1)

theorem isUnitIn_of_mul_eq_one {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : x * y = 1) :
    Desingularization.LogRegularModels.IsUnitIn R x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  refine ⟨hx, hx0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]; exact hy

theorem prod_zpow_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ}
    (ha : a ∈ C.Q) (h0 : a ≠ 0) : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem prod_zpow_mul_prod_zpow_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, e i ^ (-a) i : Kˣ) : K) = 1 := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  simp [zpow_neg]

theorem eq_zero_of_mem_monoid_of_one_mem_radical {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical R πR) :
    ∀ a ∈ C.Q, a = 0 := by
  obtain ⟨a₀, ha₀, hun, hrad⟩ := C.bdry
  have h0 : a₀ = 0 := by
    by_contra hne
    have hm := prod_zpow_mem_nonUnits C ha₀ hne
    rw [hrad] at h1
    obtain ⟨-, n, hn⟩ := h1
    rw [one_pow] at hn
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
    apply hm.2
    refine isUnitIn_of_mul_eq_one hm.1 t.2 ?_
    rw [mul_comm]; exact ht
  intro a ha
  obtain ⟨n, hn⟩ := hun a ha
  rw [h0, smul_zero, zero_sub] at hn
  by_contra hne
  have hm := prod_zpow_mem_nonUnits C ha hne
  have hm' := prod_zpow_mem_nonUnits C hn (neg_ne_zero.2 hne)
  exact hm.2 (isUnitIn_of_mul_eq_one hm.1 hm'.1 (prod_zpow_mul_prod_zpow_neg C.e a))

theorem isStrictNormalCrossingsFFinite_of_isLogRegularFFinite {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical R (π R)) (hg : IsLogRegularFFinite π R) :
    IsStrictNormalCrossingsFFinite π R := by
  obtain ⟨C⟩ := hg
  have hQ := eq_zero_of_mem_monoid_of_one_mem_radical C h1
  have hall : ∀ a : Fin C.r → ℤ, a = 0 := by
    intro a
    have hcl : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le ⊥).2 fun x hx => (AddSubgroup.mem_bot).2 (hQ x hx)
    have ha : a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
    exact (AddSubgroup.mem_bot).1 (hcl ha)
  refine ⟨C, fun a => ?_⟩
  rw [hall a]
  exact ⟨fun _ _ => le_rfl, fun _ => C.Q.zero_mem⟩

theorem exists_isUnitIn_forall_isRegularLocalRing (hGC : GoodPointHasLogChartRing k) (hCG : LogChartRingPointsGood k) (hSR : SncIffRegularMonomialBoundary k) (hRG : RegularPointIsGood k)
    {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {A₁ : Subalgebra k K} (hA₁ : Desingularization.LogRegularModels.IsAffineChart A₁) (hsub : Desingularization.LogRegularModels.spec A₁ ⊆ W)
    {R : Subalgebra k K} (hRA₁ : R ∈ Desingularization.LogRegularModels.spec A₁) (hreg : IsRegularLocalRing R) :
    ∃ s ∈ A₁, Desingularization.LogRegularModels.IsUnitIn R s ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A₁, Desingularization.LogRegularModels.IsUnitIn R' s → IsRegularLocalRing R' := by
  have hB := localizationAxioms k
  have hgood : IsLogRegularFFinite (unitIdeal k K) R := hRG K W (unitIdeal k K) hW R (hsub hRA₁) hreg (one_mem_unitIdeal R)
  obtain ⟨C⟩ := hgood
  have hGen : ∃ T : Set K, T.Finite ∧ IsGeneratedOn A₁ (unitIdeal k K) T :=
    ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A₁), fun _ _ => rfl⟩
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K (unitIdeal k K) A₁ R hA₁ hRA₁ hGen C
  obtain ⟨-, hsp⟩ := hB.away_chart hA₁ hs hu.2.1
  refine ⟨s, hs, hu, fun R' hR'A hR's => ?_⟩
  have hR' : R' ∈ Desingularization.LogRegularModels.spec (away A₁ s) := by rw [hsp]; exact ⟨hR'A, hR's⟩
  obtain ⟨C', -⟩ := hCG K (unitIdeal k K) _ _ _ _ _ _ _ _ _ hL R' hR'
  have hsnc := isStrictNormalCrossingsFFinite_of_isLogRegularFFinite (one_mem_radical_unitIdeal R') ⟨C'⟩
  have hloc : IsLocalRing R' := AffineChartLocalization.isLocalRing_of_isLocalSubring (hB.spec_iff.1 hR'A).1
  exact ((hSR K (unitIdeal k K) R' ⟨A₁, hA₁, hR'A⟩).1 hsnc).1

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {x y : K} (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) :
    Desingularization.LogRegularModels.IsUnitIn R x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact h.2.1 (zero_mul y)
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    have hy0 : y ≠ 0 := by rintro rfl; exact h.2.1 (mul_zero x)
    field_simp
  rw [e]; exact mul_mem hy h.2.2

def IsOpenRegularLocusOfModels (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : AlgebraicGeometry.Scheme.{u})
  [AlgebraicGeometry.IsIntegral S], Desingularization.LogResolution.SchemeModels.FunctionFieldModel S k K → IsOpen {x : S | IsRegularLocalRing (S.presheaf.stalk x)}

open AlgebraicGeometry in
theorem isOpenRegularLocusOfModels_of_finiteNormalization (k : Type u) [Field k] (hGC : GoodPointHasLogChartRing k) (hCG : LogChartRingPointsGood k) (hSR : SncIffRegularMonomialBoundary k)
    (hRG : RegularPointIsGood k) (hNF : Desingularization.LogResolution.BirationalAlgebra.FiniteNormalization k) : IsOpenRegularLocusOfModels k := by
  classical
  intro K _ _ S _ M
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hB := localizationAxioms k
  have hRx : IsRegularLocalRing (M.stalkImage x) := ((Desingularization.LogResolution.SchemeModels.isRegularAndNormalIffStalkImage k K S M x).1).1 hx
  have hU := Desingularization.LogResolution.SchemeModels.VarietyCharts.isAffineOpen_affineOpenNbhd x
  have hxU := Desingularization.LogResolution.SchemeModels.VarietyCharts.mem_affineOpenNbhd x
  have hAfg := Desingularization.LogResolution.SchemeModels.VarietyCharts.chart_fg M hU (Desingularization.LogResolution.SchemeModels.VarietyCharts.genericPoint_mem_of_mem hxU)
  have hAfr := Desingularization.LogResolution.SchemeModels.VarietyCharts.generatesField_chart M hU (Desingularization.LogResolution.SchemeModels.VarietyCharts.genericPoint_mem_of_mem hxU)
  set A := Desingularization.LogResolution.SchemeModels.VarietyCharts.chart M (Desingularization.LogResolution.SchemeModels.VarietyCharts.affineOpenNbhd x) (Desingularization.LogResolution.SchemeModels.VarietyCharts.genericPoint_mem_of_mem hxU) with hAdef
  obtain ⟨hBc, T, hT, hTsp⟩ := hNF hAfg hAfr
  have hRA : M.stalkImage x ∈ Desingularization.LogRegularModels.spec A := Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkImage_mem_spec_chart M hB hU x hxU
  have hAN : A ≤ Desingularization.LogRegularModels.normalization A := fun z hz =>
    FiniteNormalization.mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A)))
  have hBR : Desingularization.LogRegularModels.normalization A ≤ M.stalkImage x := by
    intro z hz
    have hz1 : IsIntegral A z := FiniteNormalization.mem_normalization_iff.1 hz
    have hz' : IsIntegral (M.stalkImage x) z := hB.normal_val.2 (fun O hO hO' =>
      hB.normal_val.1 hz1 O hO ((Desingularization.LogResolution.SchemeModels.VarietyCharts.chart_le_stalkImage M _ x hxU).trans hO'))
    have := Desingularization.LogResolution.SchemeModels.VarietyCharts.isFractionRing_stalkImage M hU hxU
    have := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (M.stalkImage x)
    obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.stalkImage x) (K := K)).1 hz'
    rw [← hw]; exact w.2
  have hRB : M.stalkImage x ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A) := hB.mid hRA hAN hBR
  obtain ⟨s, hs, hsu, hall⟩ := exists_isUnitIn_forall_isRegularLocalRing hGC hCG hSR hRG (Desingularization.LogResolution.BirationalAlgebra.VarietyProperties.isNormalVariety_spec hB hBc) hBc subset_rfl hRB hRx
  have hLoc := (hB.spec_iff.1 hRA).2.2
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hLoc _ (hBR hs)
  have hden : ∀ t ∈ T, ∃ a ∈ A, ∃ b ∈ A, Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) b ∧ t = a / b := fun t ht => by
    have htN : t ∈ (Desingularization.LogRegularModels.normalization A : Set K) := by rw [hTsp]; exact Submodule.subset_span ht
    exact hLoc t (hBR htN)
  choose! an hanA bd hbdA hbdU hteq using hden
  have hgA : (∏ t ∈ hT.toFinset, bd t) ∈ A := prod_mem fun t ht => hbdA t (hT.mem_toFinset.1 ht)
  have hgU : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) (∏ t ∈ hT.toFinset, bd t) :=
    Finset.prod_induction _ (Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x)) (fun _ _ h1 h2 => LocalSubrings.IsUnitIn.mul h1 h2) (LocalSubrings.isUnitIn_one _)
      (fun t ht => hbdU t (hT.mem_toFinset.1 ht))
  have haU : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) a := by
    have := LocalSubrings.IsUnitIn.mul hsu hbu
    rwa [div_mul_cancel₀ a hbu.2.1] at this
  have hfA : a * b * (∏ t ∈ hT.toFinset, bd t) ∈ A := mul_mem (mul_mem ha hb) hgA
  have hfU : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) (a * b * (∏ t ∈ hT.toFinset, bd t)) := LocalSubrings.IsUnitIn.mul (LocalSubrings.IsUnitIn.mul haU hbu) hgU
  obtain ⟨f', hf'⟩ := (Desingularization.LogResolution.SchemeModels.VarietyCharts.mem_chart M).1 hfA
  have hfy : ∀ y (hyU : y ∈ Desingularization.LogResolution.SchemeModels.VarietyCharts.affineOpenNbhd x), Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) (a * b * (∏ t ∈ hT.toFinset, bd t)) ↔
      IsUnit ((S.presheaf.germ (Desingularization.LogResolution.SchemeModels.VarietyCharts.affineOpenNbhd x) y hyU).hom f') := by
    intro y hyU
    have e1 := Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkToField_germ M (Desingularization.LogResolution.SchemeModels.VarietyCharts.affineOpenNbhd x) y hyU f'
    have e2 : Desingularization.LogResolution.SchemeModels.VarietyCharts.sectionsToField M (Desingularization.LogResolution.SchemeModels.VarietyCharts.affineOpenNbhd x) (Desingularization.LogResolution.SchemeModels.VarietyCharts.genericPoint_mem_of_mem hyU) f' =
        a * b * (∏ t ∈ hT.toFinset, bd t) := hf'
    rw [← e2, ← e1]
    exact Desingularization.LogResolution.SchemeModels.VarietyCharts.isUnitIn_stalkToField_iff M hB y _
  refine ⟨S.basicOpen f', fun y hy => ?_, (S.basicOpen f').isOpen,
    (S.mem_basicOpen f' x hxU).2 ((hfy x hxU).1 hfU)⟩
  have hyU : y ∈ Desingularization.LogResolution.SchemeModels.VarietyCharts.affineOpenNbhd x := S.basicOpen_le f' hy
  have hfyU := (hfy y hyU).2 ((S.mem_basicOpen f' y hyU).1 hy)
  have hAy : A ≤ M.stalkImage y := Desingularization.LogResolution.SchemeModels.VarietyCharts.chart_le_stalkImage M _ y hyU
  have hRyA : M.stalkImage y ∈ Desingularization.LogRegularModels.spec A := Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkImage_mem_spec_chart M hB hU y hyU
  have hgy : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) (∏ t ∈ hT.toFinset, bd t) := by
    rw [mul_comm] at hfyU
    exact isUnitIn_left_of_mul hfyU (hAy hgA) (hAy (mul_mem ha hb))
  have haby : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) (a * b) := isUnitIn_left_of_mul hfyU (hAy (mul_mem ha hb)) (hAy hgA)
  have hay : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) a := isUnitIn_left_of_mul haby (hAy ha) (hAy hb)
  have hby : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) b := by
    rw [mul_comm] at haby
    exact isUnitIn_left_of_mul haby (hAy hb) (hAy ha)
  have hTy : ∀ t ∈ T, t ∈ M.stalkImage y := by
    intro t ht
    have htF : t ∈ hT.toFinset := hT.mem_toFinset.2 ht
    have hbt : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) (bd t) := by
      rw [← Finset.mul_prod_erase _ _ htF] at hgy
      exact isUnitIn_left_of_mul hgy (hAy (hbdA t ht)) (hAy (prod_mem fun t' ht' =>
        hbdA t' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase ht'))))
    rw [hteq t ht, div_eq_mul_inv]
    exact mul_mem (hAy (hanA t ht)) hbt.2.2
  have hNy : Desingularization.LogRegularModels.normalization A ≤ M.stalkImage y := by
    intro z hz
    have hz2 : z ∈ Desingularization.LogRegularModels.spanIn A T := by rw [← hTsp]; exact hz
    refine Submodule.span_induction (p := fun z _ => z ∈ M.stalkImage y) (fun t ht => hTy t ht) (zero_mem _)
      (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun c z _ h => ?_) hz2
    rw [Algebra.smul_def]
    exact mul_mem (hAy c.2) h
  have hRyB : M.stalkImage y ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A) := hB.mid hRyA hAN hNy
  have hsy : Desingularization.LogRegularModels.IsUnitIn (M.stalkImage y) (a / b) := by
    rw [div_eq_mul_inv]; exact LocalSubrings.IsUnitIn.mul hay (LocalSubrings.IsUnitIn.inv hby)
  have := hall _ hRyB hsy
  exact ((Desingularization.LogResolution.SchemeModels.isRegularAndNormalIffStalkImage k K S M y).1).2 this

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.OpenRegularLocus

import Foliation.AllRanks.Global.Stages.QuotientChartIdeals
import Foliation.AllRanks.Global.Stages.GoodnessFromFreeTangent

noncomputable section

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_inclusion_of_isIntegral {A C : Subalgebra k E} (hAC : A ≤ C) {b : C} (h : IsIntegral A (b : E)) :
    letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
    IsIntegral A b := by
  letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  obtain ⟨P, hPm, hev⟩ := h
  refine ⟨P, hPm, ?_⟩
  apply Subtype.val_injective
  have e := Polynomial.hom_eval₂ P (algebraMap A C) C.val.toRingHom b
  have e2 : C.val.toRingHom.comp (algebraMap A C) = algebraMap A E := rfl
  rw [e2] at e
  exact e.trans hev

section Pset

variable (K : IntermediateField k E) {A₀ : Subalgebra k K}

theorem under_eq_imageIdeal_of_idealSet {C : Subalgebra k E} (hAC : Statement.mapToExtension K A₀ ≤ C) {P : Ideal C} {p : Ideal A₀}
    (h : ∀ a : A₀, ((a : K) : E) ∈ idealSet P ↔ a ∈ p) :
    letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
    P.under (Statement.mapToExtension K A₀) = imageIdeal K A₀ p := by
  letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  ext a'
  obtain ⟨a, rfl⟩ := (subalgebraImageEquiv K A₀).surjective a'
  rw [subalgebraImageEquiv_mem_imageIdeal_iff, ← h a, Ideal.under_def, Ideal.mem_comap]
  exact (coe_mem_idealSet_iff' P ⟨_, hAC ⟨a, a.2, rfl⟩⟩).symm

theorem mem_idealSet_iff_of_under_eq_imageIdeal {C : Subalgebra k E} (hAC : Statement.mapToExtension K A₀ ≤ C) {P : Ideal C} {p : Ideal A₀}
    (h : letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
      P.under (Statement.mapToExtension K A₀) = imageIdeal K A₀ p) :
    ∀ a : A₀, ((a : K) : E) ∈ idealSet P ↔ a ∈ p := by
  letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  intro a
  rw [← subalgebraImageEquiv_mem_imageIdeal_iff K A₀ p, ← h, Ideal.under_def, Ideal.mem_comap]
  exact coe_mem_idealSet_iff' P ⟨_, hAC ⟨a, a.2, rfl⟩⟩

theorem mem_idealSet_iff_of_liesOver {C : Subalgebra k E} (hAC : Statement.mapToExtension K A₀ ≤ C) {x : Subalgebra k K}
    (hA₀x : A₀ ≤ x) {p : Ideal A₀} (hpc : ∀ a : A₀, a ∈ p ↔ ¬ IsUnitIn x a) {P : Ideal C} (hP : P.IsPrime)
    (hlo : LiesOverPoint K C P x) : ∀ a : A₀, ((a : K) : E) ∈ idealSet P ↔ a ∈ p := by
  intro a
  rw [FieldCriterion.mem_idealSet_iff_mem_nonUnits_of_liesOver K hP hlo (hA₀x a.2) (hAC ⟨a, a.2, rfl⟩), hpc a]
  exact ⟨fun h => h.2, fun h => ⟨hA₀x a.2, h⟩⟩

end Pset

theorem exists_quotientChart_of_specialization (hk : IsAlgClosed k) (hk0 : CharZero k) (hE : IsAlgClosed E) (K : IntermediateField k E)
    (hKE : Algebra.IsAlgebraic K E) (X : Model k K) (π : IdealSheaf k K) {Yl : Model k K} (hv : IsNormalVariety Yl)
    (Cs : ChartFamily k E) {B : Subalgebra k E} {S0 : Subgroup (E ≃ₐ[K] E)} (hEt : IsEtaleChart K Cs B)
    (hst : ∀ σ ∈ S0, autImage K σ B = B)
    (hinv : ∀ P : Ideal (fixedSubalgebra K B S0), P.IsPrime → EtaleOverCoarseAt K Yl (fixedSubalgebra K B S0) (idealSet P))
    (hadm : IsAdmissibleCoverE K X π (fixedSubalgebra K B S0) B)
    {x0 x : Subalgebra k K} (hx0 : x0 ∈ Yl) (hx : x ∈ Yl) (hle : x0 ≤ x) {Q0 : Ideal B} (hQ0 : Q0.IsPrime)
    (hlo0 : LiesOverPoint K B Q0 x0) :
    ∃ Bx : Subalgebra k E, ∃ Sx : Subgroup (E ≃ₐ[K] E),
      IsEtaleChart K Cs Bx ∧ (∀ σ ∈ Sx, autImage K σ Bx = Bx) ∧
      (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
      (∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K Yl (fixedSubalgebra K Bx Sx) (idealSet P)) ∧
      IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx := by
  haveI := hk
  haveI := hk0
  haveI := hE
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k

  have hAB := hadm.1
  have hP0 : (Q0.comap (Subalgebra.inclusion hAB)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨A₀, hA₀, hA₀Y, g, hgA, hgP0, hleA, hEtA⟩ := hinv _ hP0
  have hg0 : g ≠ 0 := ne_zero_of_not_mem_idealSet hgP0
  have hgB : g ∈ B := hAB hgA
  have hgQ0 : g ∉ idealSet Q0 := by
    rintro ⟨y, hy, hye⟩
    apply hgP0
    refine ⟨⟨g, hgA⟩, ?_, rfl⟩
    show Subalgebra.inclusion hAB ⟨g, hgA⟩ ∈ Q0
    have : Subalgebra.inclusion hAB ⟨g, hgA⟩ = y := Subtype.ext hye.symm
    rw [this]; exact hy
  obtain ⟨hEt1, hst1, hinv1, hadm1⟩ := quotientChart_awayE_of_invariant K X π Cs hEt hst hadm hgA hg0
  obtain ⟨hA1B1, hN1, hint1, hoff1⟩ := hadm1
  obtain ⟨Q1, hQ1, hQ1m⟩ := CentreLocus.exists_prime_awayE_over B hgB hg0 hQ0 hgQ0
  have htr1 : idealSet Q1 ∩ (B : Set E) = idealSet Q0 := CentreLocus.prime_awayE_trace_eq hgB hQ0 hgQ0 hQ1m
  have hlo1 : LiesOverPoint K (awayE B g) Q1 x0 := FieldCriterion.liesOver_of_le_of_inter_eq K (subalgebra_le_awayE B g) hQ1 htr1 hlo0
  have hA₀A1 : Statement.mapToExtension K A₀ ≤ awayE (fixedSubalgebra K B S0) g := hEtA.1
  have hA₀B1 : Statement.mapToExtension K A₀ ≤ awayE B g := hA₀A1.trans hA1B1

  have hA₀x0 : A₀ ≤ x0 := le_point_of_liesOver K hv hA₀Y hA₀B1 hQ1 hx0 hlo1
  have hA₀x : A₀ ≤ x := hA₀x0.trans hle
  have hxA : x ∈ spec A₀ := (ChartProperties.normalVarietyProperties k).chart_mem hv hA₀Y hx hA₀x
  have hx0A : x0 ∈ spec A₀ := (ChartProperties.normalVarietyProperties k).chart_mem hv hA₀Y hx0 hA₀x0
  obtain ⟨p, hp, hpc, hxp, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hA₀x hxA
  obtain ⟨m, hm, hmc, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hA₀x0 hx0A
  have hpm : p ≤ m := fun a ha => (hmc a).2 (fun hU => (hpc a).1 ha (FieldCriterion.isUnitIn_of_le_subalgebra hle hU))

  letI iA : Algebra (Statement.mapToExtension K A₀) (awayE (fixedSubalgebra K B S0) g) :=
    (Subalgebra.inclusion hA₀A1).toRingHom.toAlgebra
  haveI : Algebra.Etale (Statement.mapToExtension K A₀) (awayE (fixedSubalgebra K B S0) g) := hEtA.2
  haveI : Algebra.HasGoingDown (Statement.mapToExtension K A₀) (awayE (fixedSubalgebra K B S0) g) := Algebra.HasGoingDown.of_flat
  haveI : (imageIdeal K A₀ p).IsPrime := imageIdeal_isPrime K A₀ hp
  haveI : (imageIdeal K A₀ m).IsPrime := imageIdeal_isPrime K A₀ hm
  set q0 : Ideal (awayE (fixedSubalgebra K B S0) g) := Q1.comap (Subalgebra.inclusion hA1B1) with hq0def
  haveI hq0 : q0.IsPrime := Ideal.IsPrime.comap _
  have hq0ps : ∀ a : A₀, ((a : K) : E) ∈ idealSet q0 ↔ a ∈ m := by
    intro a
    rw [← mem_idealSet_iff_of_liesOver K hA₀B1 hA₀x0 hmc hQ1 hlo1 a]
    have ha1 : ((a : K) : E) ∈ awayE (fixedSubalgebra K B S0) g := hA₀A1 ⟨a, a.2, rfl⟩
    rw [coe_mem_idealSet_iff' q0 ⟨_, ha1⟩, hq0def, Ideal.mem_comap]
    exact coe_mem_idealSet_iff' Q1 _ |>.symm
  haveI : q0.LiesOver (imageIdeal K A₀ m) := ⟨(under_eq_imageIdeal_of_idealSet K hA₀A1 hq0ps).symm⟩
  obtain ⟨q, -, hq, hqlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := imageIdeal K A₀ p) (q := imageIdeal K A₀ m) q0
    (imageIdeal_mono K A₀ hpm)
  have hqps : ∀ a : A₀, ((a : K) : E) ∈ idealSet q ↔ a ∈ p := mem_idealSet_iff_of_under_eq_imageIdeal K hA₀A1 hqlo.over.symm
  obtain ⟨Q, hQ, hQtr⟩ := FieldCriterion.exists_prime_over_of_integral hA1B1 (fun y hy => hint1 y hy) q hq
  have hQps : ∀ a : A₀, ((a : K) : E) ∈ idealSet Q ↔ a ∈ p := by
    intro a
    have ha1 : ((a : K) : E) ∈ awayE (fixedSubalgebra K B S0) g := hA₀A1 ⟨a, a.2, rfl⟩
    rw [← hqps a, ← hQtr]
    exact ⟨fun h => ⟨h, ha1⟩, fun h => h.1⟩
  letI iB : Algebra (Statement.mapToExtension K A₀) (awayE B g) := (Subalgebra.inclusion hA₀B1).toRingHom.toAlgebra
  have hQun : Q.under (Statement.mapToExtension K A₀) = imageIdeal K A₀ p := under_eq_imageIdeal_of_idealSet K hA₀B1 hQps
  have hloQ : LiesOverPoint K (awayE B g) Q x := by
    rw [hxp]; exact liesOver_locAt_of_under_eq_imageIdeal K hA₀B1 hp hQ hQun

  letI iAB : Algebra (awayE (fixedSubalgebra K B S0) g) (awayE B g) := (Subalgebra.inclusion hA1B1).toRingHom.toAlgebra
  haveI : IsScalarTower (Statement.mapToExtension K A₀) (awayE (fixedSubalgebra K B S0) g) (awayE B g) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (Statement.mapToExtension K A₀) (awayE B g) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (awayE (fixedSubalgebra K B S0) g) (awayE B g) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k (awayE B g) := (Subalgebra.fg_iff_finiteType _).1 hN1.1
  haveI : Algebra.FiniteType (Statement.mapToExtension K A₀) (awayE B g) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI : Algebra.FiniteType (awayE (fixedSubalgebra K B S0) g) (awayE B g) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI : Algebra.IsIntegral (awayE (fixedSubalgebra K B S0) g) (awayE B g) := ⟨fun b => isIntegral_inclusion_of_isIntegral hA1B1 (hint1 b b.2)⟩
  haveI : Module.Finite (awayE (fixedSubalgebra K B S0) g) (awayE B g) := Algebra.IsIntegral.finite
  haveI : Algebra.QuasiFinite (Statement.mapToExtension K A₀) (awayE (fixedSubalgebra K B S0) g) := inferInstance
  haveI : Algebra.QuasiFinite (awayE (fixedSubalgebra K B S0) g) (awayE B g) := inferInstance
  haveI : Algebra.QuasiFinite (Statement.mapToExtension K A₀) (awayE B g) :=
    Algebra.QuasiFinite.trans _ (awayE (fixedSubalgebra K B S0) g) _
  haveI : Q.IsPrime := hQ
  haveI : Q.LiesOver (imageIdeal K A₀ p) := ⟨hQun.symm⟩
  obtain ⟨y', hy'Q, hy'all⟩ := Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver (imageIdeal K A₀ p) Q
  have hyB : (y' : E) ∈ awayE B g := y'.2
  have hyQ : (y' : E) ∉ idealSet Q := fun h => hy'Q ((coe_mem_idealSet_iff' Q y').1 h)
  have hyall : ∀ Q' : Ideal (awayE B g), Q'.IsPrime → LiesOverPoint K (awayE B g) Q' x → Q' ≠ Q →
      (y' : E) ∈ idealSet Q' := by
    intro Q' hQ' hlo' hne
    haveI := hQ'
    haveI : Q'.LiesOver (imageIdeal K A₀ p) :=
      ⟨(under_eq_imageIdeal_of_idealSet K hA₀B1 (mem_idealSet_iff_of_liesOver K hA₀B1 hA₀x hpc hQ' hlo')).symm⟩
    exact (coe_mem_idealSet_iff' Q' y').2 (hy'all Q' hQ' hne inferInstance)

  obtain ⟨Qs, hQsmax, hQQs, hyQs⟩ := QuotientChartReduction.exists_maximal_ge_not_mem (awayE B g) hN1.1 Q hQ hyB hyQ

  have hAfg : (fixedSubalgebra K (awayE B g) S0).FG := by
    rw [hinv1]; exact fg_of_isEtaleOver (hA₀.1.map K.val) hEtA
  have hKA : ∀ y ∈ K, y ∈ fracE (fixedSubalgebra K (awayE B g) S0) := by
    intro y hy
    rw [hinv1]
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hA₀.2.1 ⟨y, hy⟩
    refine ⟨(a : E), hA₀A1 ⟨a, ha, rfl⟩, (b : E), hA₀A1 ⟨b, hb, rfl⟩, fun h => hb0 (Subtype.ext h), ?_⟩
    have := congrArg Subtype.val e
    simpa using this
  have hint1' : ∀ y ∈ awayE B g, IsIntegral (fixedSubalgebra K (awayE B g) S0) y := by
    rw [hinv1]; exact hint1
  obtain ⟨Sx, hstx, hdecx, hfixA, h₁, hh₁C, hh₁Qs, hEt₁⟩ :=
    exists_decompositionGroup_etale hk hk0 hE K hKE hst1 hN1 hint1' hAfg hKA Qs hQsmax
  rw [hinv1] at hEt₁ hfixA

  have hSxQ : ∀ σ ∈ Sx, ∀ b ∈ awayE B g, (σ b ∈ idealSet Q ↔ b ∈ idealSet Q) := by
    intro σ hσ
    let e := (awayE B g).equivMapOfInjective (σ.toAlgHom.restrictScalars k) σ.injective
    let φ : autImage K σ (awayE B g) →+* awayE B g := e.symm.toAlgHom.toRingHom
    let Q' : Ideal (autImage K σ (awayE B g)) := Q.comap φ
    have hQ' : Q'.IsPrime := Ideal.comap_isPrime _ _
    have hQQ' : idealSet Q' = σ '' idealSet Q := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(e.symm z : E), ⟨e.symm z, hz, rfl⟩, ?_⟩
        have : e (e.symm z) = z := e.apply_symm_apply z
        exact congrArg Subtype.val this
      · rintro ⟨b, ⟨b', hb', rfl⟩, rfl⟩
        refine ⟨e b', ?_, rfl⟩
        show e.symm (e b') ∈ Q
        rw [e.symm_apply_apply]; exact hb'
    have hl' := CentreLocus.liesOver_autImage K σ hQ hQ' hQQ' hloQ
    obtain ⟨J, hJ, hJps, hJlo⟩ := exists_prime_of_subalgebra_eq K (hstx σ hσ) hQ' hl'
    have hJQs : ∀ z ∈ idealSet J, z ∈ idealSet Qs := by
      intro z hz
      rw [hJps, hQQ'] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hwB : w ∈ awayE B g := FieldCriterion.coe_mem_of_mem_idealSet hw
      have hwQs : w ∈ idealSet Qs := by
        obtain ⟨w', hw', rfl⟩ := hw
        exact ⟨w', hQQs hw', rfl⟩
      exact (hdecx σ hσ w hwB).2 hwQs
    have hJeq : J = Q := by
      by_contra hne
      exact hyQs (hJQs _ (hyall J hJ hJlo hne))
    have hps : idealSet Q = σ '' idealSet Q := by rw [← hQQ', ← hJps, hJeq]
    intro b _
    constructor
    · intro h
      rw [hps] at h
      obtain ⟨w, hw, hwe⟩ := h
      rw [← σ.injective hwe]; exact hw
    · intro h; rw [hps]; exact ⟨b, h, rfl⟩

  obtain ⟨c, hcdef⟩ : ∃ c, c = galoisOrbitProd K hKE Sx (y' : E) := ⟨_, rfl⟩
  have hor : ∀ σ ∈ Sx, σ (y' : E) ∈ awayE B g ∧ σ (y' : E) ∉ idealSet Q := by
    intro σ hσ
    have hmem : σ (y' : E) ∈ awayE B g := by
      have h1 : σ (y' : E) ∈ autImage K σ (awayE B g) := Subalgebra.mem_map.2 ⟨(y' : E), hyB, rfl⟩
      rwa [hstx σ hσ] at h1
    exact ⟨hmem, fun hin => hyQ ((hSxQ σ hσ _ hyB).1 hin)⟩
  have hc : c ∈ awayE B g ∧ c ∉ idealSet Q := by
    rw [hcdef]
    exact galoisOrbitProd_induction K hKE Sx _ (fun z => z ∈ awayE B g ∧ z ∉ idealSet Q)
      ⟨(awayE B g).one_mem, one_not_mem_idealSet_of_isPrime hQ⟩
      (fun a b ha hb => ⟨(awayE B g).mul_mem ha.1 hb.1, mul_not_mem_idealSet hQ ha.1 hb.1 ha.2 hb.2⟩) hor
  have hcfix : ∀ σ ∈ Sx, σ c = c := fun σ hσ => by rw [hcdef]; exact apply_galoisOrbitProd K hKE Sx _ hσ
  obtain ⟨r, hr, hrB⟩ : ∃ r, c = (y' : E) * r ∧ r ∈ awayE B g := by
    classical
    refine ⟨_, hcdef.trans (galoisOrbitProd_eq_mul_prod_erase K hKE Sx _), ?_⟩
    refine Subalgebra.prod_mem _ (fun z hz => ?_)
    have hz' := Finset.mem_of_mem_erase hz
    rw [Set.Finite.mem_toFinset] at hz'
    obtain ⟨σ, hσ, rfl⟩ := hz'
    exact (hor σ hσ).1
  have hCB : fixedSubalgebra K (awayE B g) Sx ≤ awayE B g := inf_le_left
  have hcC : c ∈ fixedSubalgebra K (awayE B g) Sx := (mem_fixedSubalgebra_iff K _ Sx c).2 ⟨hc.1, hcfix⟩
  have hc0 : c ≠ 0 := ne_zero_of_not_mem_idealSet hc.2
  have hh₁B : h₁ ∈ awayE B g := hCB hh₁C
  have hh₁fix : ∀ σ ∈ Sx, σ h₁ = h₁ := ((mem_fixedSubalgebra_iff K _ Sx h₁).1 hh₁C).2
  have hh₁Q : h₁ ∉ idealSet Q := by
    rintro ⟨z, hz, hze⟩; exact hh₁Qs ⟨z, hQQs hz, hze⟩
  have hh₁0 : h₁ ≠ 0 := ne_zero_of_not_mem_idealSet hh₁Q
  have hhB : h₁ * c ∈ awayE B g := (awayE B g).mul_mem hh₁B hc.1
  have hh0 : h₁ * c ≠ 0 := mul_ne_zero hh₁0 hc0
  have hhQ : h₁ * c ∉ idealSet Q := mul_not_mem_idealSet hQ hh₁B hc.1 hh₁Q hc.2
  have hhfix : ∀ σ ∈ Sx, σ (h₁ * c) = h₁ * c := fun σ hσ => by rw [map_mul, hh₁fix σ hσ, hcfix σ hσ]
  have hA1C : awayE (fixedSubalgebra K B S0) g ≤ fixedSubalgebra K (awayE B g) Sx := fun z hz =>
    (mem_fixedSubalgebra_iff K _ Sx z).2 ⟨hA1B1 hz, fun σ hσ => hfixA σ hσ z hz⟩
  have hCh : awayE (fixedSubalgebra K (awayE B g) Sx) (h₁ * c) = awayE (awayE (fixedSubalgebra K (awayE B g) Sx) h₁) c :=
    InitialCharts.awayE_mul_eq_awayE_awayE _ hh₁C hcC hh₁0 hc0
  have hEtCh : IsEtaleOver (awayE (fixedSubalgebra K B S0) g) (awayE (fixedSubalgebra K (awayE B g) Sx) (h₁ * c)) := by
    rw [hCh]
    exact isEtaleOver_trans hEt₁ (isEtaleOver_awayE _ c (subalgebra_le_awayE _ h₁ hcC) hc0)
  have hinvx := fixedSubalgebra_awayE K (awayE B g) Sx hhB hh0 hhfix
  refine ⟨awayE (awayE B g) (h₁ * c), Sx, CentreLocus.isEtaleChart_awayE K hEt1 hhB hh0, fun σ hσ => ?_, ?_, ?_, ?_⟩
  · rw [autImage_awayE_eq K σ (awayE B g) (h₁ * c), hstx σ hσ, hhfix σ hσ]
  · refine QuotientChartReduction.existsUnique_lift_prime_awayE_liesOver K hhB hh0 hQ hhQ hloQ (fun Q' hQ' hlo' hhQ' => ?_)
    by_contra hne
    apply hhQ'
    have hyQ' := hyall Q' hQ' hlo' hne
    have hcQ' : c ∈ idealSet Q' := by rw [hr, mul_comm]; exact FieldCriterion.mul_mem_idealSet_of_mem hrB hyQ'
    exact FieldCriterion.mul_mem_idealSet_of_mem hh₁B hcQ'
  · rw [hinvx]
    intro P hP
    refine ⟨A₀, hA₀, hA₀Y, 1, (awayE _ _).one_mem, one_not_mem_idealSet_of_isPrime hP, ?_, ?_⟩
    · rw [QuotientChartReduction.awayE_one]; exact (isEtaleOver_trans hEtA hEtCh).1
    · rw [QuotientChartReduction.awayE_one]; exact isEtaleOver_trans hEtA hEtCh
  · rw [hinvx]
    refine ⟨CentreLocus.awayE_mono hCB _, CentreLocus.isNormalDomE_awayE hN1 hhB hh0, fun z hz => ?_, fun Q' hQ' hoff' => ?_⟩
    · obtain ⟨b, hb, n, rfl⟩ := exists_eq_div_pow_of_mem_awayE (awayE B g) (h₁ * c) hhB hz
      rw [div_eq_mul_inv, ← inv_pow]
      refine IsIntegral.mul (isIntegral_mono_subalgebra (hA1C.trans (subalgebra_le_awayE _ (h₁ * c))) (hint1 b hb)) ?_
      have hm : ((h₁ * c)⁻¹) ^ n ∈ awayE (fixedSubalgebra K (awayE B g) Sx) (h₁ * c) :=
        (awayE _ _).pow_mem (inv_mem_awayE_self _ _) n
      exact isIntegral_algebraMap (x := (⟨((h₁ * c)⁻¹) ^ n, hm⟩ : awayE (fixedSubalgebra K (awayE B g) Sx) (h₁ * c)))
    · have hq' : (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE (awayE B g) (h₁ * c)))).IsPrime :=
        Ideal.IsPrime.comap _ (hK := hQ')
      have hoffq : PrimeOffZ K X π (awayE B g)
          (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE (awayE B g) (h₁ * c)))) := by
        obtain ⟨R, hR, hl, h1⟩ := hoff'
        exact ⟨R, hR, (liesOver_awayE_iff K hhB hh0 Q' hQ' R).1 hl, h1⟩
      obtain ⟨-, g', hg'B, hg'q, hetg⟩ := hoff1 _ hq' hoffq
      have hg'Q' : g' ∉ idealSet Q' := by
        rintro ⟨z, hz, hze⟩
        apply hg'q
        refine ⟨⟨g', hg'B⟩, ?_, rfl⟩
        show Subalgebra.inclusion (subalgebra_le_awayE (awayE B g) (h₁ * c)) ⟨g', hg'B⟩ ∈ Q'
        have : Subalgebra.inclusion (subalgebra_le_awayE (awayE B g) (h₁ * c)) ⟨g', hg'B⟩ = z := Subtype.ext hze.symm
        rw [this]; exact hz
      refine ⟨CentreLocus.awayE_mono hCB _, g', subalgebra_le_awayE _ _ hg'B, hg'Q', ?_⟩
      have hAC2 : IsEtaleOver (awayE (fixedSubalgebra K B S0) g) (awayE (awayE (awayE B g) (h₁ * c)) g') := by
        rw [CentreLocus.awayE_comm]
        exact isEtaleOver_trans hetg (isEtaleOver_awayE _ _ (subalgebra_le_awayE _ g' hhB) hh0)
      exact isEtaleOver_right_cancel hEtCh hAC2 ((CentreLocus.awayE_mono hCB _).trans (subalgebra_le_awayE _ g'))

theorem quotientChartAtZ_of_quotientChartAtClosedPoints (Good : CoverGoodness k E) (hC : QuotientChartAtClosedPoints Good) : QuotientChartAtZ Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch x hx _hoff
  haveI := hk
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  obtain ⟨W, hWm, hYW⟩ := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl
  have hv : IsNormalVariety (S.coarseSpace S.length) := FieldCriterion.isNormalVariety_of_openIn_model hcov.2.1 hWm hYW ⟨x, hx⟩
  obtain ⟨x0, ⟨hx0Y, hx0c⟩, hx0x⟩ := FieldCriterion.hasClosedPointBelow_of_isNormalVariety K hv x hx
  obtain ⟨B, S0, hEt, hst, ⟨Q0, ⟨hQ0, hlo0⟩, -⟩, hinv, hadm⟩ :=
    hC hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch x0 hx0Y hx0c
  exact exists_quotientChart_of_specialization hk hk0 hE K hKE X π hv _ hEt hst hinv hadm hx0Y hx hx0x hQ0 hlo0

end Foliation.AllRanks.Global.Stages.QuotientChart

namespace Foliation.AllRanks.Global.Stages

universe u

theorem quotientChartAtZ_of_quotientChartAtClosedPoints {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) (hC : QuotientChartAtClosedPoints Good) :
    QuotientChartAtZ Good :=
  QuotientChart.quotientChartAtZ_of_quotientChartAtClosedPoints Good hC

end Foliation.AllRanks.Global.Stages

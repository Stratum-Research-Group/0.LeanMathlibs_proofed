import Foliation.AllRanks.Local.Uniformization.ChartPlaces
import Foliation.Statement.LocalUniformizationUpToKummerCovers

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Slicing Assembly

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] {K : IntermediateField k E}

omit [CharZero k] in
theorem mem_toE {S : Subalgebra k K} {x : E} : x ∈ Statement.mapToExtension K S ↔ ∃ h : x ∈ K, (⟨x, h⟩ : K) ∈ S :=
  ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun ⟨_, hx⟩ => ⟨_, hx, rfl⟩⟩

noncomputable def inclusionToOverring {A R : Subalgebra k K} (h : A ≤ R) : Statement.mapToExtension K A →ₐ[k] R :=
  (Subalgebra.inclusion h).comp (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).symm.toAlgHom

omit [CharZero k] in
theorem inclusionToOverring_coe {A R : Subalgebra k K} (h : A ≤ R) (a : Statement.mapToExtension K A) : (((inclusionToOverring h a : R) : K) : E) = a := by
  obtain ⟨a, rfl⟩ := (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).surjective a
  show ((((A.equivMapOfInjective K.val Subtype.val_injective).symm
    ((A.equivMapOfInjective K.val Subtype.val_injective) a) : A) : K) : E) = _
  rw [AlgEquiv.symm_apply_apply]; rfl

omit [CharZero k] in
theorem inclusionToOverring_mem {A R : Subalgebra k K} (h : A ≤ R) (a : Statement.mapToExtension K A) : ((inclusionToOverring h a : R) : K) ∈ A :=
  ((Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).symm a).2

omit [CharZero k] in
theorem inclusionToOverring_mk {A R : Subalgebra k K} (h : A ≤ R) (a : K) (ha : a ∈ A) :
    inclusionToOverring h ⟨a, a, ha, rfl⟩ = ⟨a, h ha⟩ := Subtype.ext (Subtype.ext (inclusionToOverring_coe h _))

omit [CharZero k] in
theorem locAt_toE {A R : Subalgebra k K} (h : IsLocalizationOf A R) (p : Ideal (Statement.mapToExtension K A)) (hp : p.IsPrime)
    (hm : ∀ a, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R (inclusionToOverring h.1 a)) : Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p = Statement.mapToExtension K R := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff _ p hp _).1 hx
    have hu := not_not.1 ((hm b).not.1 hb)
    refine ⟨(inclusionToOverring h.1 a : K) * (inclusionToOverring h.1 b : K)⁻¹, mul_mem (inclusionToOverring h.1 a).2 hu.2.2, ?_⟩
    show ((inclusionToOverring h.1 a : K) : E) * ((inclusionToOverring h.1 b : K) : E)⁻¹ = _
    rw [inclusionToOverring_coe, inclusionToOverring_coe, div_eq_mul_inv]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 x hx
    exact (mem_localizationAt_iff _ p hp _).2 ⟨⟨a, a, ha, rfl⟩, ⟨b, b, hb, rfl⟩,
      fun hb' => (hm _).1 hb' (by rw [inclusionToOverring_mk h.1 b hb]; exact hu), rfl⟩

omit [CharZero k] in
theorem toE_fg_isIntegrallyClosed_of_isChart {A : Subalgebra k K} (hA : IsAffineChart A) : ((Statement.mapToExtension K A : Set E) ⊆ K) ∧ (Statement.mapToExtension K A).FG ∧
    (∀ x ∈ K, ∃ a ∈ Statement.mapToExtension K A, ∃ b ∈ Statement.mapToExtension K A, b ≠ 0 ∧ x = a / b) ∧ IsIntegrallyClosed (Statement.mapToExtension K A) := by
  haveI := ((subalgebraSpectrumProperties k).chart hA).2.2.1
  refine ⟨fun x hx => (mem_toE.1 hx).1, hA.1.map _, fun x hx => ?_,
    IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).toRingEquiv⟩
  obtain ⟨a, ha, b, hb, hb0, e⟩ := hA.2.1 ⟨x, hx⟩
  exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, fun h => hb0 (Subtype.ext h), congrArg Subtype.val e⟩

def HasWeakVGData (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) : Prop :=
  ∃ (r m : ℕ) (G n : Fin r → E), IsWeaklyVeryGood K F (Statement.mapToExtension K R) G n m

set_option maxHeartbeats 1000000 in

theorem exists_point_hasWeakVGData_ringKrullDim_lt [IsAlgClosed E] [Algebra.IsAlgebraic K E] {N : ℕ} (hN : Algebra.trdeg k K = N)
    {F : Submodule K (Derivation k K K)} (hF : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) {A R V : Subalgebra k K} (hA : IsAffineChart A)
    (hR : R ∈ spec A) (hV : IsValuationSubalgebra V) (hAV : A ≤ V) (hm : nonUnits R ⊆ nonUnits V) (hnd : ∃ a ∈ A, a ∈ nonUnits V ∧ Desingularization.LogRegularModels.IsUnitIn R a)
    (hW : HasWeakVGData F R) : ∃ y, IsPoint y ∧ A ≤ y ∧ nonUnits y ⊆ nonUnits V ∧ HasWeakVGData F y ∧ ringKrullDim R < ringKrullDim y := by
  classical
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hB := subalgebraSpectrumProperties k
  obtain ⟨hloc, hlo⟩ := hB.spec_iff.1 hR
  have hAR := hlo.1
  obtain ⟨Ω, _, _, _, φ, hφ0, hφ1, hφV, hS⟩ := exists_ultrametric_place_of_mem_spec hA hR hV hAV hm hnd
  let ρ : Statement.mapToExtension K A →ₐ[k] Ω := φ.comp (inclusionToOverring hAR)
  have hp : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime _
  have hO := locAt_toE hlo (RingHom.ker ρ) hp fun a => hφ0 _
  obtain ⟨hAK, hfg, hfr, hno⟩ := toE_fg_isIntegrallyClosed_of_isChart hA
  obtain ⟨r, m, G, n, hVG⟩ := hW
  rw [← hO] at hVG
  obtain ⟨ups, n', h1, h2, h3, h4⟩ := existsNormalizedWeakKummerData k E K _ _ inferInstance inferInstance hAK hfg hno hfr hp
    r m G n hVG.1
  have h5 := stronglyGoodRenaming E K F _ _ inferInstance inferInstance hAK hfg hno hfr hp r m G n ups n' hVG h1
    h2 h3
  have hrange : Set.range ρ = φ '' {x | (x : K) ∈ A} := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨_, inclusionToOverring_mem hAR a, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨(x : K), x, hx, rfl⟩, congrArg φ (inclusionToOverring_mk hAR _ hx)⟩
  rw [← hrange] at hS
  have hKfg : K.FG := by
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s, le_antisymm (IntermediateField.adjoin_le_iff.2 fun x hx => hAK (hs ▸ Algebra.subset_adjoin hx)) fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x hx
    rw [← hs] at ha hb
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ ha) (IntermediateField.algebra_adjoin_le_adjoin k _ hb)
  let D0 : UniformizationData k Ω E := ⟨K, F, Statement.mapToExtension K A, RingHom.ker ρ, r, m, fun i => n' i ^ m, n', ρ, ∅, ∅, ∅⟩
  have hb0 : D0.IsValidWithoutGoodOrDensity N (Module.finrank K F) :=
    ⟨inferInstance, ‹Algebra.IsAlgebraic K E›, hKfg, hN, rfl, hF, hAK, hfg, hfr, hno, hp, h3, h4, rfl,
      fun a => hφ1 _ (hAV (inclusionToOverring_mem hAR a)), hS.norm_algebraMap_eq_one, hS.exists_norm_ne_one, hS.isAlgClosed, hS.completeSpace,
      fun a ha => absurd ha (Finset.notMem_empty _), fun a ha => absurd ha (Finset.notMem_empty _),
      fun a ha => absurd ha (Finset.notMem_empty _)⟩
  choose s hs1 hs2 using exists_mul_root_isIntegral hb0
  obtain ⟨g, hg1, hg2⟩ := exists_norm_rho_lt_one hb0
  let D := D0.withLists (insert g (Finset.univ.image s)) {D0.residueValue g} ∅
  have hb : D.IsValidWithoutGoodOrDensity N (Module.finrank K F) :=
    { hb0 with
      monomials_not_mem_supportPrime := fun a ha => by
        rcases Finset.mem_insert.1 ha with h | ha
        · rw [h]; exact hg1
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hs1 i
      positiveValues_mem_divisibleValueGroup := fun γ hγ => by
        rw [Finset.mem_singleton.1 hγ]; exact ⟨w_mem_divisibleValueGroup_of_not_mem_supportPrime hb0 hg1, w_pos_of_norm_rho_lt_one hb0 hg1 hg2⟩
      divisorEquations_mem_supportPrime := fun a ha => absurd ha (Finset.notMem_empty _) }
  have hv : D.IsValid N (Module.finrank K F) := ⟨⟨hb, h5⟩, hS⟩
  have hc : D.StandingConventions := ⟨fun i => ⟨s i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hs2 i⟩,
    g, Finset.mem_insert_self _ _, hg2, Finset.mem_singleton_self _⟩
  obtain ⟨C, hC, hGG⟩ := rationalChartsExistAllDims_holds N _ k Ω E D hv hc
  let w : SeminormPoint k K :=
    { R := R, v := fun x => if h : x ∈ R then ‖φ ⟨x, h⟩‖ else 0
      junk := fun x hx => dif_neg hx
      nonneg := fun x => by split_ifs; exacts [norm_nonneg _, le_rfl]
      one := by rw [dif_pos R.one_mem]; exact (congrArg norm (map_one φ)).trans norm_one
      mul := fun x hx y hy => by
        rw [dif_pos hx, dif_pos hy, dif_pos (R.mul_mem hx hy), ← norm_mul, ← map_mul]; rfl
      add := fun x hx y hy => by
        rw [dif_pos hx, dif_pos hy, dif_pos (R.add_mem hx hy)]
        exact (congrArg norm (map_add φ ⟨x, hx⟩ ⟨y, hy⟩)).trans_le (IsUltrametricDist.norm_add_le_max _ _)
      triv := fun c => by rw [dif_pos (R.algebraMap_mem c)]; exact hφ1 _ (V.algebraMap_mem c)
      supp := fun x hx => by rw [dif_pos hx, norm_eq_zero]; exact hφ0 ⟨x, hx⟩ }
  have hwv : ∀ x (h : x ∈ R), w.v x = ‖φ ⟨x, h⟩‖ := fun x h => dif_pos h
  have hAw : A ≤ localRingOfPoint w := fun a ha => ⟨hAR ha, by rw [hwv a (hAR ha)]; exact hφ1 _ (hAV ha)⟩
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre (isLocalSubalgebra_localRingOfPoint w) hAw
  have hcen : w.HasCenter R₀ := by
    refine ⟨fun f hf => (hdom.1 hf).1, fun f hf => ⟨(hdom.1 hf).2, fun hlt hu => ?_, fun hnu => ?_⟩⟩
    · have e := v_mul_v_inv_of_isUnitIn (w := w) ⟨(hdom.1 hf).1, hu.2.1, (hdom.1 hu.2.2).1⟩
      nlinarith [(hdom.1 hu.2.2).2, w.nonneg f, w.nonneg f⁻¹]
    · refine lt_of_le_of_ne (hdom.1 hf).2 fun h1 => (hdom.2 ⟨hf, hnu⟩).2 ?_
      have hu : Desingularization.LogRegularModels.IsUnitIn R f := not_not.1 fun h => one_ne_zero (h1.symm.trans ((w.supp f (hdom.1 hf).1).2 h))
      have e := v_mul_v_inv_of_isUnitIn (w := w) hu
      rw [h1, one_mul] at e
      exact ⟨hdom.1 hf, hu.2.1, hu.2.2, e.le⟩
  have hL : IsLinkedToModel D (spec A) A w := ⟨hA, subset_rfl, ⟨R₀, hR₀, hcen⟩, rfl, hO, fun a h => by
    have e : (⟨a, h⟩ : K) = inclusionToOverring hAR a := Subtype.ext (inclusionToOverring_coe hAR a).symm
    show ‖φ (inclusionToOverring hAR a)‖ = w.v ⟨a, h⟩
    rw [e, hwv _ (inclusionToOverring hAR a).2]⟩
  have hP := TowerCharts.rationalChartBlowupNoFrame N _ k Ω E D hb hc C hC A w hL
  obtain ⟨W₁, ⟨J, hJ, rfl⟩, y, hy, hcy, hSy, -⟩ := hP.blowup
  have hpt : IsPoint y := by
    obtain ⟨A₁, h1, h2, -⟩ := (ChartProperties.normalVarietyProperties k).pt ((ChartProperties.normalizedBlowupChartDescription k).var (LogOrder.isNormalVariety_spec hB hA) hJ).1 hy
    exact ⟨A₁, h1, h2⟩
  have hAy : ∀ x : K, x ∈ A → x ∈ y := by
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hy
    exact fun x hx => hd.1 ((hB.spec_iff.1 hR').2.1 hx)
  have hmy : nonUnits (k := k) (K := K) y ⊆ nonUnits V := fun f hf => hφV ⟨f, hcy.1 hf.1⟩
    ((hwv f (hcy.1 hf.1)).symm.trans_lt ((hcy.2 f hf.1).2.2 hf.2))
  refine ⟨y, hpt, hAy, hmy, ⟨_, _, _, _, (hP.Sn_isWeakKummerData y hcy hSy).2.2.2.2,
    goodAtNormalisationOfVarietyCentre N _ k Ω E D hv hc C hC hGG _ A w _ hP y hpt hcy hSy⟩, ?_⟩
  have hgy := hAy _ (inclusionToOverring_mem hAR g)
  exact ringKrullDim_lt_of_mem_spec_of_isUnitIn hpt (hB.mid hR hAy hcy.1) (g := inclusionToOverring hAR g)
    ⟨hgy, (hcy.2 _ hgy).2.1 (by rw [hwv _ (inclusionToOverring hAR g).2]; exact hg2)⟩ (not_not.1 fun h => hg1 ((hφ0 _).2 h))

theorem hasWeakVGData_top {F : Submodule K (Derivation k K K)} {A : Subalgebra k K} (hA : IsAffineChart A) : HasWeakVGData F ⊤ := by
  have hB := subalgebraSpectrumProperties k
  have hO : ∀ x, x ∈ Statement.mapToExtension K ⊤ ↔ x ∈ K := fun x => ⟨fun h => (mem_toE.1 h).1, fun h => mem_toE.2 ⟨h, trivial⟩⟩
  haveI := (toE_localNoetherianNormal_of_isPoint K ⊤ ⟨A, hA, hB.top hA.2.1⟩).2.2.2.1
  have hN : ∀ x, x ∈ Statement.RationalCharts.kummerNormalization K (Statement.mapToExtension K ⊤) (Fin.elim0 : Fin 0 → E) 1 ↔ x ∈ K := fun x => by
    refine ⟨fun h => ?_, fun h => ⟨isIntegral_algebraMap (x := (⟨x, (hO x).2 h⟩ : Statement.mapToExtension K ⊤)),
      (IntermediateField.adjoin K _).algebraMap_mem ⟨x, h⟩⟩⟩
    have : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → E) ∪ {z : E | z ^ 1 = 1}) ≤ ⊥ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro z (⟨i, -⟩ | hz)
        · exact i.elim0
        · rw [show z = 1 by simpa using hz]; exact one_mem _)
    obtain ⟨y, rfl⟩ := this h.2
    exact y.2
  have hL : ∀ M : Ideal (Statement.RationalCharts.kummerNormalization K (Statement.mapToExtension K ⊤) (Fin.elim0 : Fin 0 → E) 1), M.IsMaximal →
      ∀ x, x ∈ Statement.RationalCharts.localizationAt _ M ↔ x ∈ K :=
    fun M hM x => ⟨mem_of_mem_localizationAt_of_subset K _ M (fun z hz => (hN z).1 hz) x, fun h => le_localizationAt _ M hM.isPrime ((hN x).2 h)⟩
  refine ⟨0, 1, Fin.elim0, Fin.elim0, ⟨one_pos, fun i => i.elim0, fun i => i.elim0, fun M hM => ?_⟩,
    fun M hM => ⟨Fin.elim0, fun i => i.elim0, ?_⟩⟩
  · have hf := isField_of_mem_iff_intermediateField (hL M hM)
    exact ⟨isRegularLocalRing_of_isField hf, Fin.elim0, fun i => i.elim0, @isPartOfRegularSystem_empty_of_isField _ _ (isRegularLocalRing_of_isField hf).toIsLocalRing hf _⟩
  · have e : Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization K (Statement.mapToExtension K ⊤) (Fin.elim0 : Fin 0 → E) 1) M = Statement.mapToExtension K ⊤ :=
      Subalgebra.ext fun x => (hL M hM x).trans (hO x).symm
    haveI : Algebra.EssFiniteType k (Statement.RationalCharts.localizationAt (Statement.RationalCharts.kummerNormalization K (Statement.mapToExtension K ⊤) (Fin.elim0 : Fin 0 → E) 1) M) := by
      rw [e]; infer_instance
    exact isFreeStronglyGoodAt_empty_of_isField F (isField_of_mem_iff_intermediateField (hL M hM)) _

theorem exists_chart_hasWeakVGData_at_centre [IsAlgClosed E] [Algebra.IsAlgebraic K E] {N : ℕ} (hN : Algebra.trdeg k K = N)
    {F : Submodule K (Derivation k K K)} (hF : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) {V : Subalgebra k K} (hV : IsValuationSubalgebra V) :
    ∀ (d : ℕ) (A R : Subalgebra k K), IsAffineChart A → R ∈ spec A → A ≤ V → nonUnits R ⊆ nonUnits V → HasWeakVGData F R →
      (N : WithBot ℕ∞) < ringKrullDim R + d →
      ∃ A' R', IsAffineChart A' ∧ R' ∈ spec A' ∧ A ≤ A' ∧ A' ≤ V ∧ nonUnits R' ⊆ nonUnits V ∧ HasWeakVGData F R' ∧
        ∀ a ∈ A', a ∈ nonUnits V → ¬ Desingularization.LogRegularModels.IsUnitIn R' a := by
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hB := subalgebraSpectrumProperties k
  have hdim : ∀ R : Subalgebra k K, IsPoint R → ∃ h : ℕ, ringKrullDim R = h ∧ h ≤ N := fun R hR => by
    haveI : IsLocalRing R := hB.loc_iff.1 (hB.pt hR).1
    obtain ⟨h, d, h1, -, h2⟩ := LogCharts.LogChartProperties.dimensionFormulaAtPoint k K R N hR hN
    exact ⟨h, h1, by omega⟩
  intro d
  induction d with
  | zero =>
    intro A R hA hR _ _ _ hlt
    obtain ⟨h, e, hle⟩ := hdim R ⟨A, hA, hR⟩
    rw [e, Nat.cast_zero, add_zero] at hlt
    exact absurd (by exact_mod_cast hlt : N < h) (not_lt.2 hle)
  | succ d ih =>
    intro A R hA hR hAV hm hW hlt
    by_cases hnd : ∃ a ∈ A, a ∈ nonUnits V ∧ Desingularization.LogRegularModels.IsUnitIn R a
    · obtain ⟨y, hy, hAy, hmy, hWy, hd⟩ := exists_point_hasWeakVGData_ringKrullDim_lt hN hF hA hR hV hAV hm hnd hW
      obtain ⟨A₁, hA₁, h1, h2, h3⟩ := exists_chart_of_nonUnits_subset hA hy hV hAV hAy hmy
      obtain ⟨h, e, -⟩ := hdim R ⟨A, hA, hR⟩
      obtain ⟨h', e', -⟩ := hdim y hy
      rw [e, e'] at hd
      rw [e] at hlt
      have h4 : h < h' := by exact_mod_cast hd
      have h5 : N < h + (d + 1) := by exact_mod_cast hlt
      obtain ⟨A', R', g1, g2, g3, g4⟩ := ih A₁ y hA₁ h3 h2 hmy hWy (by
        rw [e']; exact_mod_cast (by omega : N < h' + d))
      exact ⟨A', R', g1, g2, h1.trans g3, g4⟩
    · exact ⟨A, R, hA, hR, le_rfl, hAV, hm, hW, fun a ha hv hu => hnd ⟨a, ha, hv, hu⟩⟩

theorem localUniformizationUpToKummerCovers_everyValuation : Statement.LocalUniformizationUpToKummerCovers.{u} := by
  intro k E _ _ _ _ K _ _ F hF V hVK hV A₀ hfg hAV hfr
  classical
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hB := subalgebraSpectrumProperties k
  let VK : Subalgebra k K := V.comap K.val
  have hVv : IsValuationSubalgebra VK := fun x => hV x x.2
  let B : Subalgebra k K := A₀.comap K.val
  have hBE : Statement.mapToExtension K B = A₀ := le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    fun x hx => mem_toE.2 ⟨hVK x (hAV hx), hx⟩
  have hBfg : B.FG := Subalgebra.fg_of_fg_map B K.val Subtype.val_injective (show (Statement.mapToExtension K B).FG from hBE ▸ hfg)
  have hBfr : SpansFractionField B := fun x => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x x.2
    exact ⟨⟨a, hVK a (hAV ha)⟩, ha, ⟨b, hVK b (hAV hb)⟩, hb, fun h => hb0 (congrArg Subtype.val h), Subtype.ext e⟩
  have hch := (normalizationFinite k hBfg hBfr).1
  have hBn : B ≤ normalization B := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))
  have hnV : normalization B ≤ VK := Algebra.adjoin_le fun x hx => hB.normal_val.1 hx VK hVv fun y hy => hAV hy
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Algebra.trdeg k K = N := by
    obtain ⟨-, hf, -, hft⟩ := hB.chart hch
    haveI : FaithfulSMul k (normalization B) :=
      (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k (normalization B)).injective
    have h1 := trdeg_add_eq k (normalization B) (A := K)
    haveI := IsLocalization.isAlgebraic K (nonZeroDivisors (normalization B))
    rw [trdeg_eq_zero (R := normalization B) (A := K), add_zero] at h1
    exact Cardinal.lt_aleph0.1 (h1 ▸ trdeg_lt_aleph0_of_finiteType (R := k) (S := normalization B))
  obtain ⟨A, R, hA, hR, h1, h2, hm, hW, hdone⟩ := exists_chart_hasWeakVGData_at_centre hN hF hVv (N + 1) _ ⊤ hch (hB.top hch.2.1) hnV
    (fun x hx => by
      have : x = 0 := by by_contra h; exact hx.2 ⟨trivial, h, trivial⟩
      subst this
      exact ⟨zero_mem _, fun h => h.2.1 rfl⟩) (hasWeakVGData_top hch)
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self N) (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial))
  obtain ⟨hloc, hlo⟩ := hB.spec_iff.1 hR
  haveI : IsLocalRing R := hB.loc_iff.1 hloc
  let p : Ideal (Statement.mapToExtension K A) := (maximalIdeal R).comap (inclusionToOverring hlo.1)
  have hp : ∀ a, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R (inclusionToOverring hlo.1 a) := fun a => not_congr (hB.isU_iff _).symm
  obtain ⟨-, g1, -, g2⟩ := toE_fg_isIntegrallyClosed_of_isChart hA
  refine ⟨Statement.mapToExtension K A, p, g1, g2, hBE ▸ Subalgebra.map_mono (hBn.trans h1), by rintro _ ⟨x, hx, rfl⟩; exact h2 hx,
    fun a => (hp a).trans ?_, by rw [locAt_toE hlo p (Ideal.comap_isPrime _ _) hp]; exact hW⟩
  have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn VK (inclusionToOverring hlo.1 a) ↔ (a : E) = 0 ∨ (a : E)⁻¹ ∉ V := by
    rw [← inclusionToOverring_coe hlo.1 a]
    refine ⟨fun h => or_iff_not_imp_left.2 fun h0 hi => h ⟨h2 (inclusionToOverring_mem _ a), fun e => h0 (congrArg Subtype.val e), hi⟩,
      fun h hu => h.elim (fun h0 => hu.2.1 (Subtype.ext h0)) fun hi => hi hu.2.2⟩
  exact ⟨fun h => hnu.1 (hm ⟨(inclusionToOverring hlo.1 a).2, h⟩).2,
    fun h => hdone _ (inclusionToOverring_mem _ a) ⟨h2 (inclusionToOverring_mem _ a), hnu.2 h⟩⟩

end Foliation.AllRanks.Local.Uniformization

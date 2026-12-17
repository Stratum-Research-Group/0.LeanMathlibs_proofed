import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartStructure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (toricChartStructure SubalgebraToricChart ToricChartBaseChange ToricChartIsLogRegular ToricChartMonomialProperties ToricChartFaceIdealIsPrime ToricChartComponentsAreFacets)
universe u

theorem eq_of_prime_of_not_isUnit_natCast {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) {p' : ℕ} (hp' : p'.Prime) (hu : ¬ IsUnit (p' : Λ)) : p' = p := by
  have h1 : (p' : Λ) ∈ IsLocalRing.maximalIdeal Λ := (IsLocalRing.mem_maximalIdeal _).2 hu
  rw [← hB.red_ker, RingHom.mem_ker, map_natCast] at h1
  have h2 : p ∣ p' := (CharP.cast_eq_zero_iff κ p p').1 h1
  exact ((Nat.prime_dvd_prime_iff_eq hp.out hp').1 h2).symm

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}

theorem chartAxioms_of_frobeniusLiftBase (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) : ChartAxioms Λ :=
  haveI := hB.noeth; chartAxioms_of_isNoetherianRing Λ

theorem nonempty_subalgebraToricChart_of_isEtaleChart (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) {K : Type u} [Field K] [Algebra Λ K] {π : IdealSheaf Λ K}
    {A : Subalgebra Λ K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (h : (toricChartStructure Λ).ok π A e Q y W a₀) : ¬ IsUnit (p : Λ) ∧ Nonempty (SubalgebraToricChart p A Q e a₀) := by
  obtain ⟨p', hp', hpu, hT⟩ := h
  obtain rfl := eq_of_prime_of_not_isUnit_natCast hB hp' hpu
  exact ⟨hpu, hT⟩

theorem logChartSaturatedBaseChange_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hToricBaseChange : ToricChartBaseChange Λ) :
    LogChartSaturatedBaseChange Λ (toricChartStructure Λ) := by
  intro K _ _ _ π π' A r c d e Q Q' y W a₀ hL hQQ' hFG hsat hrad'
  obtain ⟨hA, -, -, hgen, hok, -, ha₀, hord, -⟩ := hL
  obtain ⟨hpu, ⟨T⟩⟩ := nonempty_subalgebraToricChart_of_isEtaleChart hB hok
  have hint : IsInterior Q' a₀ := isInterior_of_le hgen hQQ' ha₀ hord
  have hgen' := closure_eq_top_of_le hgen hQQ'
  obtain ⟨hA'c, hT', -⟩ := hToricBaseChange p κ red ee m sb t ph hB K A Q e a₀ hpu hA T 0 K (Fin.elim0 : Fin 0 → Kˣ)
    (algebraicIndependent_empty_type)
    (by
      rw [eq_top_iff]; intro x _
      simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
        ((Fin.elim0 i : Kˣ) : K))) x)
    Q' ⟨hFG, hsat, hgen'⟩ (fun q hq => by rw [fin_append_zero]; exact hQQ' hq) (by rw [fin_append_zero]; exact hint)
    e (by rw [fin_append_zero, units_map_algebraMap_self])
    (Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ a ∈ Q', f = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e a}))
    (by rw [coe_mapToExtensionField_self]; rfl)
  rw [fin_append_zero] at hT'
  exact ⟨hA'c.2.2, hA'c, hFG, hsat, hgen', ⟨p, Fact.out, hpu, hT'⟩,
    fun a ha => Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩), hint.1, hint.2, hrad'⟩

theorem logChartMonomialBlowupChart_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hToricBaseChange : ToricChartBaseChange Λ) :
    LogChartMonomialBlowupChart Λ (toricChartStructure Λ) := by
  intro K _ _ _ π A r c d e Q y W a₀ Γ j hL hΓ hΓQ hj
  obtain ⟨hA, hQfg, -, hgen, hok, hmem, ha₀, hord, -⟩ := hL
  obtain ⟨hpu, ⟨T⟩⟩ := nonempty_subalgebraToricChart_of_isEtaleChart hB hok
  set Q'' := AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ) with hQ''
  have hQQ'' : Q ≤ Q'' := fun q hq => AddSubmonoid.subset_closure (Or.inl hq)
  have hQM : Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' := hQQ''.trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'')
  have hMfg : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'').FG :=
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation Q'' (fg_closure_union_of_finite hQfg (hΓ.image _))
  refine ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', rfl, hMfg, ?_⟩
  obtain ⟨-, -, hnorm⟩ := hToricBaseChange p κ red ee m sb t ph hB K A Q e a₀ hpu hA T 0 K (Fin.elim0 : Fin 0 → Kˣ)
    (algebraicIndependent_empty_type)
    (by
      rw [eq_top_iff]; intro x _
      simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
        ((Fin.elim0 i : Kˣ) : K))) x)
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') ⟨hMfg, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, closure_eq_top_of_le hgen hQM⟩
    (fun q hq => by rw [fin_append_zero]; exact hQM hq)
    (by rw [fin_append_zero]; exact isInterior_of_le hgen hQM ha₀ hord)
    e (by rw [fin_append_zero, units_map_algebraMap_self])
    (Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e a}))
    (by rw [coe_mapToExtensionField_self]; rfl)
  have h2 := hnorm Q'' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'') (fun q hq => (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq))
  rw [coe_mapToExtensionField_self] at h2
  unfold normalizedBlowupChart
  rw [h2]
  exact congrArg _ (adjoin_union_div_unitMonomial_eq hmem Γ j)

theorem logChartComponentsAreFacets_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hC : ToricChartComponentsAreFacets Λ) :
    LogChartComponentsAreFacets Λ (toricChartStructure Λ) := by
  intro K _ _ _ π V A r c d e Q y W a₀ hV hL hAV R hR
  obtain ⟨hA, -, -, -, hok, -, -, -, hrad⟩ := hL
  obtain ⟨hpu, ⟨T⟩⟩ := nonempty_subalgebraToricChart_of_isEtaleChart hB hok
  exact hC p κ red ee m sb t ph hB K π V A Q e a₀ hpu hV hA T hrad hAV R hR

theorem logChartFaceIsUnitFace_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hF : ToricChartFaceIdealIsPrime Λ) (hM : ToricChartMonomialProperties Λ) :
    LogChartFaceIsUnitFace Λ (toricChartStructure Λ) := by
  intro K _ _ _ π A r c d e Q F y W a₀ hL hFQ hface R hR hunit
  obtain ⟨-, -, -, -, hok, hmemA, -, -, -⟩ := hL
  obtain ⟨hpu, ⟨T⟩⟩ := nonempty_subalgebraToricChart_of_isEtaleChart hB hok
  have hBa := chartAxioms_of_frobeniusLiftBase hB
  have hAR : A ≤ R := (hBa.spec_iff.1 hR).2.1
  have hP := hF p κ red ee m sb t ph hB K A Q e a₀ hpu T R hR F hFQ hface hunit
  set P := Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a} with hPdef
  obtain ⟨-, -, -, hd, -⟩ := hM p κ red ee m sb t ph hB K A Q e a₀ hpu T R hR
  refine ⟨localizationAt R P, hBa.trans hR ⟨P, hP, rfl⟩, fun x hx => Algebra.subset_adjoin (Or.inl hx), fun a ha => ?_⟩
  have hxR : unitMonomial e a ∈ R := hAR (hmemA a ha)
  change IsUnitIn (localizationAt R P) ((⟨unitMonomial e a, hxR⟩ : R) : K) ↔ a ∈ F
  rw [AwayLocalization.isUnitIn_localizationAt_iff hP]
  constructor
  · intro hnot
    by_contra haF
    exact hnot (Ideal.subset_span ⟨a, ha, haF, rfl⟩)
  · intro haF hmem
    let E : Set (Fin r → ℤ) := {b | b ∈ Q ∧ b ∉ F}
    have hE : IsMonoidIdeal Q E := ⟨fun b hb => hb.1, fun b hb c hc =>
      ⟨Q.add_mem hb.1 hc, fun h => hb.2 (hface b hb.1 c hc h)⟩⟩
    have hin : unitMonomial e a ∈ monomialSpanOfSet R e E := by
      have h1 : ∀ y : R, (∃ b ∈ Q, b ∉ F ∧ (y : K) = unitMonomial e b) →
          (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial e q} := fun y ⟨b, hb, hbF, hy⟩ => ⟨b, ⟨hb, hbF⟩, hy⟩
      have hmem' : (⟨unitMonomial e a, hxR⟩ : R) ∈ Ideal.span {y : R | (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial e q}} :=
        Ideal.span_mono (fun y hy => h1 y hy) hmem
      exact coe_mem_spanIn_of_mem_ideal_span hmem'
    obtain ⟨b, hb, hbU, hab⟩ := ((hd E hE a ha).1 hin)
    exact hab.2 (F.add_mem haF (hunit b hb hbU))

theorem existsLogCoordOfLogChart_toricChartStructure (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph) (hTG : ToricChartIsLogRegular Λ) :
    ExistsLogCoordOfLogChart Λ (toricChartStructure Λ) := by
  intro K _ _ _ π A r c d e Q y W a₀ hL R hR h1
  obtain ⟨-, -, -, hgen, hok, hmemA, ha₀, hord, hrad⟩ := hL
  obtain ⟨hpu, ⟨T⟩⟩ := nonempty_subalgebraToricChart_of_isEtaleChart hB hok
  have hBa := chartAxioms_of_frobeniusLiftBase hB
  have hAR : A ≤ R := (hBa.spec_iff.1 hR).2.1
  replace hrad : ∀ R' ∈ spec A, radicalIn R' (π R') = radicalIn R' {unitMonomial e a₀} := hrad
  have hmem : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => hAR (hmemA a ha)
  have hnon : unitMonomial e a₀ ∈ nonUnitsIn R := by
    refine ⟨hmem a₀ ha₀, fun hU => h1 ?_⟩
    have h1r : (1 : K) ∈ radicalIn R {unitMonomial e a₀} := by
      refine ⟨R.one_mem, 1, ?_⟩
      have e1 : (1 : K) ^ 1 = (⟨(unitMonomial e a₀)⁻¹, hU.2.2⟩ : R) • unitMonomial e a₀ := by
        show (1 : K) ^ 1 = (unitMonomial e a₀)⁻¹ * unitMonomial e a₀; rw [pow_one, inv_mul_cancel₀ hU.2.1]
      rw [e1]; unfold spanIn; rw [SetLike.mem_coe]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [← hrad R hR] at h1r
    obtain ⟨-, n, hn⟩ := h1r
    rwa [one_pow] at hn
  obtain ⟨C₁, hC₁⟩ := hTG p κ red ee m sb t ph hB K (fun R' => radicalIn R' (π R')) A Q e a₀ hpu T
    (fun R' hR' => by show radicalIn R' (radicalIn R' (π R')) = _; rw [radicalIn_idem]; exact hrad R' hR') R hR hnon
  have hkey := exists_unitMonomial_eq_isUnitIn_mul_of_radicalIn_subset C₁ e Q a₀ hmem hord (fun x hx => by
    have hx' : x ∈ radicalIn R (π R) := hx
    rwa [hrad R hR] at hx')
  choose bq hbq uq huq heq using hkey
  have hδ : ∀ i : Fin r, ∃ v : Fin C₁.r → ℤ, IsUnitIn R ((e i : K) / unitMonomial C₁.e v) := by
    intro i
    obtain ⟨q₁, h₁, q₂, h₂, hq⟩ := exists_eq_sub_of_closure_eq_top hgen (Pi.single i 1)
    refine ⟨bq q₁ h₁ - bq q₂ h₂, ?_⟩
    have e1 : (e i : K) / unitMonomial C₁.e (bq q₁ h₁ - bq q₂ h₂) = uq q₁ h₁ / uq q₂ h₂ := by
      rw [← unitMonomial_single e i, hq, unitMonomial_sub, unitMonomial_sub, heq q₁ h₁, heq q₂ h₂]
      have := (huq q₂ h₂).2.1
      have := unitMonomial_ne_zero C₁.e (bq q₁ h₁)
      have := unitMonomial_ne_zero C₁.e (bq q₂ h₂)
      field_simp
    rw [e1]; exact isUnitIn_div (huq q₁ h₁) (huq q₂ h₂)
  choose v hv using hδ
  let φ : (Fin r → ℤ) →+ (Fin C₁.r → ℤ) :=
    { toFun := fun x => ∑ i, x i • v i
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib] }
  have hφ : ∀ x, φ x = ∑ i, x i • v i := fun x => rfl
  have hratio : ∀ x, IsUnitIn R (unitMonomial e x / unitMonomial C₁.e (φ x)) := by
    intro x
    have e1 : unitMonomial e x / unitMonomial C₁.e (φ x) = ∏ i, ((e i : K) / unitMonomial C₁.e (v i)) ^ (x i) := by
      rw [unitMonomial_eq_prod e x, hφ, unitMonomial_sum, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [unitMonomial_zsmul, div_zpow]
    rw [e1]; exact isUnitIn_prod _ _ fun i _ => isUnitIn_zpow (hv i) _
  have hlat : ∀ c (q : Fin r → ℤ) (u : K), IsUnitIn R u → unitMonomial C₁.e c = u * unitMonomial e q → c = φ q := by
    intro c q u hu hc
    refine sub_eq_zero.1 (eq_zero_of_isUnitIn_unitMonomial C₁ _ ?_)
    have e1 : unitMonomial C₁.e (c - φ q) = u * (unitMonomial e q / unitMonomial C₁.e (φ q)) := by
      rw [unitMonomial_sub, hc, mul_div_assoc]
    rw [e1]; exact isUnitIn_mul hu (hratio q)
  have hφQ : ∀ a (ha : a ∈ Q), φ a = bq a ha := by
    intro a ha
    refine (hlat (bq a ha) a (uq a ha)⁻¹ (isUnitIn_inv (huq a ha)) ?_).symm
    rw [heq a ha, ← mul_assoc, inv_mul_cancel₀ (huq a ha).2.1, one_mul]
  have hQeq : C₁.Q = Q.map φ := by
    ext c; constructor
    · intro hc
      obtain ⟨q, hq, u, hu, hcu⟩ := hC₁ c hc
      exact ⟨q, hq, (hlat c q u hu hcu).symm⟩
    · rintro ⟨a, ha, rfl⟩
      show φ a ∈ C₁.Q
      rw [hφQ a ha]; exact hbq a ha
  refine ⟨logCoordOfRadicalEq radicalIn_subset (radicalIn_idem R (π R)) C₁, φ, fun c => ?_, hQeq, fun a ha => ?_, hratio⟩
  · obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_eq_sub_of_closure_eq_top C₁.gen c
    rw [hQeq] at hc₁ hc₂
    obtain ⟨q₁, -, rfl⟩ := hc₁
    obtain ⟨q₂, -, rfl⟩ := hc₂
    exact ⟨q₁ - q₂, map_sub φ q₁ q₂⟩
  · constructor
    · intro h0
      have h0' : φ a = 0 := h0
      have := hratio a
      rw [h0', unitMonomial_zero, div_one] at this
      exact this
    · intro hU
      have hU' : IsUnitIn R (unitMonomial e a) := hU
      have e1 : unitMonomial C₁.e (φ a) = unitMonomial e a / (unitMonomial e a / unitMonomial C₁.e (φ a)) := by
        have := unitMonomial_ne_zero e a
        have := unitMonomial_ne_zero C₁.e (φ a)
        field_simp
      have hh : IsUnitIn R (unitMonomial C₁.e (φ a)) := by rw [e1]; exact isUnitIn_div hU' (hratio a)
      exact eq_zero_of_isUnitIn_unitMonomial C₁ _ hh

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure

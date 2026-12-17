import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialExponents
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogBlowupPoints
universe u

theorem isMonomialLocalizationOver_of_mem_spec_normalization {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k)
    (π : IdealSheaf k K) (R S : Subalgebra k K) (hRpt : IsPoint R) (hSpt : IsPoint S) (hπR : π R ⊆ R) (hπRS : ∀ f ∈ π R, f ∈ π S)
    (hπSR : π S ⊆ spanIn S (π R)) (C : LogCoordinates R (π R)) (Γ : Set (Fin C.r → ℤ)) (hfin : Γ.Finite)
    (hS : S ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' Γ)))) : IsMonomialLocalizationOver π R S := by
  have hfrac : ∀ a : Fin C.r → ℤ, ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, laurentMonomial C.e a = n / n' := by
    intro a
    have ha : a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by rw [C.gen]; trivial
    have : ∃ q ∈ C.Q, ∃ q' ∈ C.Q, a + q' = q := by
      induction ha using AddSubgroup.closure_induction with
      | mem x hx => exact ⟨x, hx, 0, zero_mem _, add_zero x⟩
      | zero => exact ⟨0, zero_mem _, 0, zero_mem _, add_zero 0⟩
      | add x y _ _ hx hy =>
        obtain ⟨q, hq, q', hq', e⟩ := hx
        obtain ⟨t, ht, t', ht', e'⟩ := hy
        exact ⟨q + t, add_mem hq ht, q' + t', add_mem hq' ht', by rw [← e, ← e']; abel⟩
      | neg x _ hx =>
        obtain ⟨q, hq, q', hq', e⟩ := hx
        exact ⟨q', hq', q, hq, by rw [← e]; abel⟩
    obtain ⟨q, hq, q', hq', e⟩ := this
    refine ⟨_, (hMonomialsMemMono K π R hRpt hπR C q hq).1, _, (hMonomialsMemMono K π R hRpt hπR C q' hq').1, ?_⟩
    rw [← e, laurentMonomial_add, mul_div_cancel_right₀ _ (hMonomialsMemMono K π R hRpt hπR C q' hq').1.2.1]
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have hmR : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀Q
  have hrad1 : radicalIn R (π R) = radicalIn R {laurentMonomial C.e a₀} := hrad
  let π₀ : IdealSheaf k K := fun R'' => spanIn R'' {laurentMonomial C.e a₀}
  have hrad0 : radicalIn R (π R) = radicalIn R (π₀ R) := hrad1.trans (radicalIn_spanIn R {laurentMonomial C.e a₀}).symm
  let C₀ : LogCoordinates R (π₀ R) := ofRadicalEq C hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (laurentMonomial C.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : R ∈ spec (localizationAway A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : IsGeneratedOn (localizationAway A₀ f) π₀ {laurentMonomial C.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, a₀', hLC⟩ :=
    hGC K π₀ (localizationAway A₀ f) R hA₁.1 hRA₁ ⟨{laurentMonomial C.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : R ∈ spec (localizationAway (localizationAway A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hAR : localizationAway (localizationAway A₀ f) s ≤ R := le_of_mem_spec hB hRA
  have hLCc := hLC
  obtain ⟨-, -, -, -, -, -, ha₀'Q, -, hradA⟩ := hLCc
  have hm'R : laurentMonomial C.e a₀' ∈ R := laurentMonomial_mem C ha₀'Q
  have hradR : radicalIn R (π R) = radicalIn R {laurentMonomial C.e a₀'} := hrad0.trans (hradA R hRA)
  let M : AddSubmonoid (Fin C.r → ℤ) := C.Q ⊔ AddSubmonoid.closure Γ
  have hMfg : M.FG := C.fg.sup ((AddSubmonoid.fg_iff _).2 ⟨_, rfl, hfin⟩)
  have hQQ' : C.Q ≤ saturation M := le_sup_left.trans (le_saturation M)
  have hgen : ∀ i ∈ Γ, i ∈ saturation M := fun i hi =>
    le_saturation M (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure hi))
  let π' : IdealSheaf k K := fun _ => {laurentMonomial C.e a₀'}
  obtain ⟨-, hLC'⟩ := hCS K π₀ π' (localizationAway (localizationAway A₀ f) s) C.r C.c C.d C.e C.Q (saturation M) C.y C.W a₀' hLC hQQ'
    (saturation_fg M hMfg) (mem_saturation_of_nsmul_mem_saturation M) (fun _ _ => rfl)
  have hLCc' := hLC'
  obtain ⟨hA'ch, -⟩ := hLCc'
  have hLeAdjoin : R ≤ Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' Γ) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hMD : M ≤ monomialExponents C.e (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' Γ)) := by
    refine sup_le ?_ ?_
    · intro a ha
      exact mem_monomialExponents_iff.2 (hLeAdjoin (laurentMonomial_mem C ha))
    · rw [AddSubmonoid.closure_le]
      intro i hi
      exact SetLike.mem_coe.2 (mem_monomialExponents_iff.2 (Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)))
  have hA'B : Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) ≤
      GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' Γ)) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact le_normalization _ (hLeAdjoin (hAR hx))
    · exact Algebra.subset_adjoin (isIntegral_laurentMonomial_of_mem_saturation hMD ha)
  have hRS : R ≤ S := hLeAdjoin.trans ((le_normalization _).trans (le_of_mem_spec hB hS))
  have hSA' : S ∈ spec (Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a})) := by
    apply mem_spec_of_mem_spec_normalization hB hA'ch hS hA'B
    intro R' hR'A' hdom
    have hA'R' := le_of_mem_spec hB hR'A'
    have hAA' : localizationAway (localizationAway A₀ f) s ≤
        Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hRR' : R ≤ R' := le_of_mem_spec_of_dominates hB hRA (hAA'.trans hA'R') hRS hdom
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact hRR' hx
    · exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hgen i hi, rfl⟩))
  obtain ⟨C'', φ, hφ, -, -, hφu, -⟩ := hCG K π' _ C.r C.c C.d C.e (saturation M) C.y C.W a₀' hLC' S hSA'
  have hradS : radicalIn S (π' S) = radicalIn S (π S) := (radicalIn_eq_radicalIn_singleton_of_le hRS hπR hπRS hπSR hm'R hradR).symm
  obtain ⟨hle, hloc⟩ := (hB.spec_iff.1 hSA').2
  have hsub : Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) ≤
      Algebra.adjoin k ((R : Set K) ∪ {x | x ∈ S ∧ ∃ n ∈ monomials π R, ∃ n' ∈ monomials π R, x = n / n'}) :=
    Algebra.adjoin_mono (by
      rintro x (hx | ⟨a, ha, rfl⟩)
      · exact Or.inl (hAR hx)
      · exact Or.inr ⟨hle (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)), hfrac a⟩)
  refine ⟨fun x hx => ?_, fun m hm => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    exact ⟨a, hsub ha, b, hsub hb, hu.2.2, rfl⟩
  · obtain ⟨a'', -, hu⟩ := hMonomialDivisorEqUnitMulMonomial K π S hSpt (ofRadicalEq C'' hradS) m hm
    obtain ⟨a, rfl⟩ := hφ a''
    obtain ⟨n, hn, n', hn', e⟩ := hfrac a
    refine ⟨n, hn, n', hn', ?_⟩
    have h2 := hφu a
    have h0 : laurentMonomial C''.e (φ a) ≠ 0 := Units.ne_zero _
    have h0' : laurentMonomial C.e a ≠ 0 := Units.ne_zero _
    have e2 : m / laurentMonomial C.e a = m / laurentMonomial C''.e (φ a) * (laurentMonomial C.e a / laurentMonomial C''.e (φ a))⁻¹ := by field_simp
    rw [← e, e2]
    exact BallFamilies.RationalScaling.isUnitIn_mul hu (BallFamilies.RationalScaling.isUnitIn_inv h2)

theorem monomialOverNormalizedChart_of_logChart (k : Type u) [Field k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k)
    (hCS : LogChartSaturatedBaseChange k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) : BallFamilies.MonomialOverNormalizedChart k := by
  rintro K _ _ π R S hR hS h1 h2 h3 ⟨C⟩ E hE hEm hsp
  have hx : ∀ e ∈ E, ∃ a : Fin C.r → ℤ, IsUnitIn R (e / laurentMonomial C.e a) := by
    intro e he
    obtain ⟨n, hn, n', hn', rfl⟩ := hEm e he
    obtain ⟨a, -, ha⟩ := hMonomialDivisorEqUnitMulMonomial K π R hR C n hn
    obtain ⟨a', -, ha'⟩ := hMonomialDivisorEqUnitMulMonomial K π R hR C n' hn'
    refine ⟨a - a', ?_⟩
    have h0 : laurentMonomial C.e a' ≠ 0 := Units.ne_zero _
    have h0' : laurentMonomial C.e (a - a') ≠ 0 := Units.ne_zero _
    have e1 : laurentMonomial C.e a = laurentMonomial C.e (a - a') * laurentMonomial C.e a' := by rw [← laurentMonomial_add, sub_add_cancel]
    have e2 : n / n' / laurentMonomial C.e (a - a') = n / laurentMonomial C.e a * (n' / laurentMonomial C.e a')⁻¹ := by
      have := hn'.2.1
      rw [e1]; field_simp
    rw [e2]; exact BallFamilies.RationalScaling.isUnitIn_mul ha (BallFamilies.RationalScaling.isUnitIn_inv ha')
  choose! af haf using hx
  refine isMonomialLocalizationOver_of_mem_spec_normalization hB hGC hCG hCS hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono π R S hR hS h1 h2 h3 C (af '' E) (hE.image _) ?_
  have e : Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' (af '' E)) = Algebra.adjoin k ((R : Set K) ∪ E) := by
    apply le_antisymm <;> apply Algebra.adjoin_le
    · rintro x (hx | ⟨_, ⟨e, he, rfl⟩, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · have hu := haf e he
        have he0 : e ≠ 0 := fun h => hu.2.1 (by rw [h, zero_div])
        have h0 : laurentMonomial C.e (af e) ≠ 0 := Units.ne_zero _
        have : laurentMonomial C.e (af e) = (e / laurentMonomial C.e (af e))⁻¹ * e := by field_simp
        rw [this]
        exact mul_mem (Algebra.subset_adjoin (Or.inl hu.2.2)) (Algebra.subset_adjoin (Or.inr he))
    · rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · have h0 : laurentMonomial C.e (af x) ≠ 0 := Units.ne_zero _
        have : x = x / laurentMonomial C.e (af x) * laurentMonomial C.e (af x) := (div_mul_cancel₀ _ h0).symm
        rw [this]
        exact mul_mem (Algebra.subset_adjoin (Or.inl (haf x hx).1))
          (Algebra.subset_adjoin (Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩))
  rw [e]; exact hsp

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

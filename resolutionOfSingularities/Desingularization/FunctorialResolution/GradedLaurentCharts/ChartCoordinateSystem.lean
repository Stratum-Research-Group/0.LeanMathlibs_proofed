import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupChartHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAtPrimeEquiv
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitMultipleSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitSummand
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ChartParameterExtension
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateSystem
universe u

section

open IsLocalRing

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters {A U : Type*} [CommRing A] [CommRing U] (ψ : A →+* U) {d : ℕ} (y : Fin d → A)
    (O : Finset (Fin d)) (zh : U) (t : Fin d → U) : Option (Fin d) → U :=
  fun j => Option.elim j zh (fun j => if j ∈ O then t j else ψ (y j))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isUnit_iff_notMem_maximalIdeal {U : Type*} [CommRing U] [IsLocalRing U] (x : U) :
    IsUnit x ↔ x ∉ maximalIdeal U := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

section
variable {A U : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing U] [IsDomain U] [IsLocalRing U] [IsNoetherianRing U]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_span_maximalIdeal (ψ : A →+* U) (hψ : Function.Injective ψ)
    (hψm : (maximalIdeal U).comap ψ = maximalIdeal A)
    {d : ℕ} (y : Fin d → A) (hspan : Ideal.span (Set.range y) = maximalIdeal A) (hdim : ringKrullDim A = d)
    (O : Finset (Fin d)) (zh : U) (hzh : zh ≠ 0) (hzI : ∃ z ∈ Ideal.span (y '' O), ψ z = zh)
    (t : Fin d → U) (ht : ∀ j ∈ O, ψ (y j) = zh * t j)
    (i₀ : Fin d) (hi₀ : i₀ ∈ O) (hu : IsUnit (t i₀))
    (hS : ∀ w : U, ∃ a ∈ Subring.closure (Set.range ψ ∪ t '' O), ∃ b ∈ Subring.closure (Set.range ψ ∪ t '' O),
      IsUnit b ∧ w * b = a) :
    IsRegularLocalRing U ∧ ∃ (p : ℕ) (w : Fin p → U)
      (ι : {j : Option (Fin d) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t j ∈ maximalIdeal U} → Fin p),
      Ideal.span (Set.range w) = maximalIdeal U ∧ ringKrullDim U = p ∧ Function.Injective ι ∧
        ∀ j, w (ι j) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t j.1 := by
  classical
  obtain ⟨π, n0, hn0, hπ⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_perm_to_front d (fun j => j ∈ O)
  set zA : Fin d → A := fun j => y (π j) with hzA
  have hspan' : Ideal.span (Set.range zA) = maximalIdeal A := by
    rw [← hspan]; congr 1; ext x; simp only [Set.mem_range, zA]
    exact ⟨fun ⟨j, hj⟩ => ⟨π j, hj⟩, fun ⟨j, hj⟩ => ⟨π.symm j, by simpa using hj⟩⟩
  set i := π.symm i₀ with hidef
  have hπi : π i = i₀ := by simp [i]
  have hi : i.val < n0 := (hπ i).mp (hπi ▸ hi₀)
  have hIeq : Ideal.span (zA '' {j | j.val < n0}) = Ideal.span (y '' O) := by
    congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, zA]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨π j, (hπ j).mpr hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨π.symm j, (hπ _).mp (by simpa using hj), by simp⟩
  set IB := Ideal.span (zA '' {j | j.val < n0}) with hIB
  set b := zA i with hbdef
  have hb : b = y i₀ := by simp [b, zA, hπi]
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have hψb : ψ b = zh * t i₀ := by rw [hb]; exact ht i₀ hi₀
  have hgen : ∀ a ∈ IB, ∃ x, ψ a = ψ b * x := by
    intro a ha
    rw [hIeq] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨u' * t j, ?_⟩
      rw [ht j hj, hψb]
      linear_combination (-(zh * t j)) * hu'
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩
    | smul a x _ hx =>
      obtain ⟨t, ht⟩ := hx
      exact ⟨ψ a * t, by rw [smul_eq_mul, map_mul, ht]; ring⟩
  have hb0 : b ≠ 0 := by
    intro h; rw [h, map_zero] at hψb; exact mul_ne_zero hzh hu.ne_zero hψb.symm
  obtain ⟨β, hβi, hβA, hβg⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_blowupChart_hom ψ hψ IB b hb0 hgen
  have hmemB : ∀ a ∈ IB, algebraMap A (Localization.Away b) a * IsLocalization.Away.invSelf b ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b :=
    fun a ha => Algebra.subset_adjoin ⟨a, ha, rfl⟩
  obtain ⟨z, hzmem, hzz⟩ := hzI
  have hzmem' : z ∈ IB := by rw [hIeq]; exact hzmem
  set gz : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b := ⟨_, hmemB z hzmem'⟩ with hgzdef
  have hψbne : ψ b ≠ 0 := by rw [hψb]; exact mul_ne_zero hzh hu.ne_zero
  have hgz : t i₀ * β gz = 1 := by
    have h1 := hβg z (hmemB z hzmem')
    rw [hψb, hzz] at h1
    apply mul_left_cancel₀ hzh
    rw [← mul_assoc, h1, mul_one]
  have hgzu : IsUnit (β gz) := ⟨⟨β gz, t i₀, by rw [mul_comm]; exact hgz, hgz⟩, rfl⟩
  have hgj : ∀ j ∈ O, ∃ g : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b, t j * β gz = β g := by
    intro j hj
    have hyj : y j ∈ IB := by rw [hIeq]; exact Ideal.subset_span ⟨j, hj, rfl⟩
    refine ⟨⟨_, hmemB _ hyj⟩, ?_⟩
    apply mul_left_cancel₀ hψbne
    rw [hβg, ht j hj, ← mul_assoc, mul_comm (ψ b), mul_assoc, hβg, hzz, mul_comm]
  have hclos : ∀ a ∈ Subring.closure (Set.range ψ ∪ t '' O), ∃ (x : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b) (N : ℕ),
      a * β gz ^ N = β x := by
    intro a ha
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a', rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨algebraMap A _ a', 0, by rw [pow_zero, mul_one, hβA]⟩
      · obtain ⟨g, hg⟩ := hgj j hj
        exact ⟨g, 1, by rw [pow_one, hg]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x1, N1, h1⟩ := hx; obtain ⟨x2, N2, h2⟩ := hy
      refine ⟨x1 * gz ^ N2 + x2 * gz ^ N1, N1 + N2, ?_⟩
      rw [RingHom.map_add, map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]; ring
    | neg x _ hx =>
      obtain ⟨x1, N1, h1⟩ := hx
      exact ⟨-x1, N1, by rw [map_neg, ← h1]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x1, N1, h1⟩ := hx; obtain ⟨x2, N2, h2⟩ := hy
      refine ⟨x1 * x2, N1 + N2, ?_⟩
      rw [map_mul, ← h1, ← h2]; ring
  have hsurj : ∀ w : U, ∃ x s, β s ∉ maximalIdeal U ∧ w * β s = β x := by
    intro w
    obtain ⟨a, ha, b', hb', hb'u, hw⟩ := hS w
    obtain ⟨xa, Na, hxa⟩ := hclos a ha
    obtain ⟨xb, Nb, hxb⟩ := hclos b' hb'
    refine ⟨xa * gz ^ Nb, xb * gz ^ Na, ?_, ?_⟩
    · rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isUnit_iff_notMem_maximalIdeal, map_mul, map_pow, ← hxb]
      exact (hb'u.mul (hgzu.pow _)).mul (hgzu.pow _)
    · rw [map_mul, map_mul, map_pow, map_pow, ← hxa, ← hxb, ← hw]; ring
  obtain ⟨e, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_localizationAtPrime_equiv β hβi hsurj
  let Qb : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b) := ⟨(maximalIdeal U).comap β, inferInstance⟩
  have hQb : Qb.asIdeal.comap (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b)) = maximalIdeal A := by
    change ((maximalIdeal U).comap β).comap (algebraMap A _) = _
    rw [Ideal.comap_comap]
    have : β.comp (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b)) = ψ := RingHom.ext hβA
    rw [this, hψm]
  have hCC := _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.blowupChartParameters_extend A d zA hspan' hdim n0 i hi hn0 Qb hQb
  extract_lets B F at hCC
  obtain ⟨p, w0, ι0, hw0, hpd, hι0, hF⟩ := hCC
  have hFpos : ∀ j (h : j.val < n0 ∧ j ≠ i), t i₀ * e (F j) = t (π j) := by
    intro j h
    have hj : π j ∈ O := (hπ j).mpr h.1
    simp only [F, dif_pos h]
    rw [he]
    apply mul_left_cancel₀ hzh
    rw [← mul_assoc, ← hψb]
    have hjI : zA j ∈ IB := Ideal.subset_span ⟨j, h.1, rfl⟩
    exact (hβg (zA j) (hmemB _ hjI)).trans (ht _ hj)
  have hFneg : ∀ j, ¬ (j.val < n0 ∧ j ≠ i) → e (F j) = ψ (zA j) := by
    intro j h
    simp only [F, dif_neg h]
    rw [IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart IB b), he, hβA]
  have hu'u : IsUnit u' := ⟨⟨u', t i₀, by rw [mul_comm]; exact hu', hu'⟩, rfl⟩
  let κ' : Option (Fin d) → Fin d := fun jo => Option.elim jo i (fun j' => π.symm j')
  have hv : ∀ jo : Option (Fin d), jo ≠ some i₀ →
      ∃ v, IsUnit v ∧ e (F (κ' jo)) = v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t jo := by
    intro jo hjo
    cases jo with
    | none =>
      refine ⟨t i₀, hu, ?_⟩
      have : ¬ ((i : Fin d).val < n0 ∧ i ≠ i) := fun h => h.2 rfl
      change e (F i) = t i₀ * zh
      rw [hFneg i this, show zA i = b from rfl, hψb, mul_comm]
    | some j' =>
      have hj'' : j' ≠ i₀ := fun h => hjo (by rw [h])
      have hκ : κ' (some j') = π.symm j' := rfl
      have hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t (some j') = if j' ∈ O then t j' else ψ (y j') := rfl
      rw [hκ, hG]
      by_cases hj' : j' ∈ O
      · have hlt : (π.symm j').val < n0 ∧ π.symm j' ≠ i := ⟨(hπ _).mp (by simpa using hj'), fun h => hj'' (by
            have := congrArg π h; simpa [hπi] using this)⟩
        have h1 := hFpos _ hlt
        rw [Equiv.apply_symm_apply] at h1
        refine ⟨u', hu'u, ?_⟩
        rw [if_pos hj', ← h1, ← mul_assoc, mul_comm u', hu', one_mul]
      · have hnlt : ¬ ((π.symm j').val < n0 ∧ π.symm j' ≠ i) := fun h => hj' (by
            have := (hπ _).mpr h.1; simpa using this)
        refine ⟨1, isUnit_one, ?_⟩
        rw [if_neg hj', one_mul, hFneg _ hnlt]
        simp [zA]
  have hmem : ∀ x, x ∈ maximalIdeal (Localization.AtPrime Qb.asIdeal) ↔ e x ∈ maximalIdeal U := fun x => by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hne : ∀ jo : {j // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t j ∈ maximalIdeal U}, jo.1 ≠ some i₀ := by
    rintro ⟨jo, hjo⟩ rfl
    change (if i₀ ∈ O then t i₀ else ψ (y i₀)) ∈ maximalIdeal U at hjo
    rw [if_pos hi₀] at hjo
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isUnit_iff_notMem_maximalIdeal _).mp hu hjo
  have hFmax : ∀ jo : {j // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t j ∈ maximalIdeal U},
      F (κ' jo.1) ∈ maximalIdeal (Localization.AtPrime Qb.asIdeal) := by
    intro jo
    obtain ⟨v, -, hv2⟩ := hv jo.1 (hne jo)
    rw [hmem, hv2]; exact Ideal.mul_mem_left _ _ jo.2
  let ι : {j : Option (Fin d) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t j ∈ maximalIdeal U} → Fin p :=
    fun jo => ι0 ⟨κ' jo.1, hFmax jo⟩
  have hιi : Function.Injective ι := by
    intro j1 j2 h12
    have h := congrArg Subtype.val (hι0 h12)
    change κ' j1.1 = κ' j2.1 at h
    apply Subtype.ext
    have n1 := hne j1; have n2 := hne j2
    revert h n1 n2
    rcases j1 with ⟨_ | a1, _⟩ <;> rcases j2 with ⟨_ | a2, _⟩ <;> intro h n1 n2
    · rfl
    · exfalso; apply n2; change i = π.symm a2 at h
      have := congrArg π h; simp [hπi] at this; show some a2 = some i₀; rw [this]
    · exfalso; apply n1; change π.symm a1 = i at h
      have := congrArg π h; simp [hπi] at this; show some a1 = some i₀; rw [this]
    · change π.symm a1 = π.symm a2 at h
      simp only at h ⊢; rw [π.symm.injective h]
  let w : Fin p → U := fun l => if h : ∃ jo, ι jo = l then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t h.choose.1 else e (w0 l)
  have hwι : ∀ jo, w (ι jo) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters ψ y O zh t jo.1 := by
    intro jo
    have h : ∃ jo', ι jo' = ι jo := ⟨jo, rfl⟩
    simp only [w, dif_pos h]
    rw [hιi h.choose_spec]
  have hwv : ∀ l, ∃ v, IsUnit v ∧ w l = v * e (w0 l) := by
    intro l
    by_cases h : ∃ jo, ι jo = l
    · obtain ⟨jo, rfl⟩ := h
      obtain ⟨v, hv1, hv2⟩ := hv jo.1 (hne jo)
      obtain ⟨vi, hvi⟩ := hv1.exists_left_inv
      refine ⟨vi, ⟨⟨vi, v, hvi, by rw [mul_comm]; exact hvi⟩, rfl⟩, ?_⟩
      rw [hwι]
      change _ = vi * e (w0 (ι0 ⟨κ' jo.1, hFmax jo⟩))
      rw [← hF, hv2, ← mul_assoc, hvi, one_mul]
    · exact ⟨1, isUnit_one, by simp only [w, dif_neg h, one_mul]⟩
  choose v hv1 hv2 using hwv
  have hspanw : Ideal.span (Set.range w) = maximalIdeal U := by
    rw [show w = fun l => v l * e (w0 l) from funext hv2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.span_range_units_mul _ v hv1,
      show (Set.range fun l => e (w0 l)) = e '' Set.range w0 by rw [← Set.range_comp]; rfl,
      ← Ideal.map_span, hw0, map_ringEquiv_maximalIdeal]
  have hdimU : ringKrullDim U = p := by rw [← hpd]; exact (ringKrullDim_eq_of_ringEquiv e).symm
  refine ⟨?_, p, w, ι, hspanw, hdimU, hιi, hwι⟩
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hspanw, hdimU]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := U) (Set.finite_range w)
  have h2 : (Set.range w).ncard ≤ p := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  exact_mod_cast h1.trans h2

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateSystem

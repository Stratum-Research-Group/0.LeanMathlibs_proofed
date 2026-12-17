import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
section
universe u

section

variable {S' : Type u} [CommRing S'] (a : S') (z : Ideal S') [hz : (z.map (Ideal.Quotient.mk (Ideal.span {a}))).IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff (haz : a ∈ z) (m : S') :
    Ideal.Quotient.mk (Ideal.span {a}) m ∈ z.map (Ideal.Quotient.mk (Ideal.span {a})) ↔ m ∈ z :=
  Ideal.mem_quotient_iff_mem (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact haz)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient (haz : a ∈ z) (m : S') (hm : m ∉ z) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z m) := by
  have hm' : Ideal.Quotient.mk (Ideal.span {a}) m ∈ (z.map (Ideal.Quotient.mk (Ideal.span {a}))).primeCompl :=
    fun h => hm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff a z haz m).1 h)
  exact IsLocalization.map_units (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {a})))) ⟨_, hm'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq (haz : a ∈ z) (b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {a})))) :
    ∃ y m : S', m ∉ z ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z m * b = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z y := by
  obtain ⟨⟨x, ⟨c, hc⟩⟩, h⟩ := IsLocalization.surj (z.map (Ideal.Quotient.mk (Ideal.span {a}))).primeCompl b
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨y, m, fun hm => hc ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff a z haz m).2 hm), ?_⟩
  rw [mul_comm]
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff (haz : a ∈ z) (y : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z y = 0 ↔ ∃ m : S', m ∉ z ∧ m * y ∈ Ideal.span {a} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, IsLocalization.map_eq_zero_iff (z.map (Ideal.Quotient.mk (Ideal.span {a}))).primeCompl]
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨m, fun hm => hc ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff a z haz m).2 hm), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact h
  · rintro ⟨m, hm, h⟩
    refine ⟨⟨Ideal.Quotient.mk _ m, fun h' => hm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff a z haz m).1 h')⟩, ?_⟩
    change Ideal.Quotient.mk _ m * Ideal.Quotient.mk _ y = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isPrime_map_span (haz : a ∈ z) [hzp : z.IsPrime]
    [IsDomain (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {a}))))] :
    ((Ideal.span {a}).map (algebraMap S' (Localization.AtPrime z))).IsPrime := by
  set J := (Ideal.span {a}).map (algebraMap S' (Localization.AtPrime z))
  have hu : ∀ s : z.primeCompl, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z s) := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient a z haz s s.2
  set ψ := IsLocalization.lift (M := z.primeCompl) (S := Localization.AtPrime z) hu
  have hψ : ∀ r : S', ψ (algebraMap S' _ r) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z r := fun r => IsLocalization.lift_eq hu r
  have hJ : J = RingHom.ker ψ := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
      change ψ (algebraMap S' _ a) = 0
      rw [hψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff a z haz]
      exact ⟨1, fun h => hzp.ne_top ((Ideal.eq_top_iff_one z).2 h), by
        rw [one_mul]; exact Ideal.subset_span rfl⟩
    · intro x hx
      rw [RingHom.mem_ker] at hx
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl x
      have hspec := IsLocalization.mk'_spec (Localization.AtPrime z) r s
      have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z r = 0 := by
        rw [← hψ, ← hspec, map_mul, hx, zero_mul]
      obtain ⟨m, hm, hmr⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff a z haz r).1 hr
      have h1 : algebraMap S' (Localization.AtPrime z) (m * r) ∈ J := Ideal.mem_map_of_mem _ hmr
      rw [map_mul] at h1
      have h2 : algebraMap S' (Localization.AtPrime z) r ∈ J :=
        (Ideal.unit_mul_mem_iff_mem J (IsLocalization.map_units (Localization.AtPrime z)
          (⟨m, hm⟩ : z.primeCompl))).1 h1
      rw [← hspec] at h2
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (Localization.AtPrime z) s).exists_right_inv
      have h3 := J.mul_mem_right w h2
      rwa [mul_assoc, hw, mul_one] at h3
  rw [hJ]
  exact RingHom.ker_isPrime ψ

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap

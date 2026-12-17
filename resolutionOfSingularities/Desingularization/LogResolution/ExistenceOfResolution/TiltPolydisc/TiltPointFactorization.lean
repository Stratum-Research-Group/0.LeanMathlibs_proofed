import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointFactorization
section
universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltEmbeddingUnique.exists_factor_of_forall_mem_range [IsDomain O] {S' : Type u} [CommRing S'] (f : S' →+* FractionRing O)
    (h : ∀ s, ∃ x : O, f s = algebraMap O (FractionRing O) x) :
    ∃ τ : S' →+* O, ∀ s, algebraMap O (FractionRing O) (τ s) = f s := by
  have hinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O _
  let e := RingEquiv.ofBijective (algebraMap O (FractionRing O)).rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), RingHom.rangeRestrict_surjective _⟩
  let g : S' →+* (algebraMap O (FractionRing O)).range :=
    f.codRestrict _ (fun s => by obtain ⟨x, hx⟩ := h s; exact ⟨x, hx.symm⟩)
  refine ⟨e.symm.toRingHom.comp g, fun s => ?_⟩
  have h1 : e (e.symm (g s)) = g s := e.apply_symm_apply _
  have h2 := congrArg Subtype.val h1
  exact h2

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltPointFactorization_of_isDomain (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltEmbeddingUnique V := by
  intro _hAC n S S' B K L _ _ _ _ _ _ _ _ _ _ C' Φ β ρ q VC _hq hVC hval hΦρ hloc hxq hx0 hOne sg₁ sg₂
    h1 h1q h2 h2q
  classical
  have hinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O _
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  obtain ⟨τ₁, hτ₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltEmbeddingUnique.exists_factor_of_forall_mem_range ((sg₁.toRingHom.comp (algebraMap B L)).comp β)
    (fun s => (hVC _).1 (h1 (β s)))
  obtain ⟨τ₂, hτ₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltEmbeddingUnique.exists_factor_of_forall_mem_range ((sg₂.toRingHom.comp (algebraMap B L)).comp β)
    (fun s => (hVC _).1 (h2 (β s)))
  have hxal : ∀ τ : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ = τ (∏ l, C'.coord l ^ C'.α l) := fun τ => by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  have htilt : ∀ (sg : L →ₐ[K] FractionRing O) (τ : S' →+* O),
      (∀ s, algebraMap O (FractionRing O) (τ s) = sg (algebraMap B L (β s))) →
      (∀ b ∈ q, VC.valuation (sg (algebraMap B L b)) < 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ := by
    intro sg τ hτ hq'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint, hxal]
    refine ⟨fun h0 => hx0 ?_, ?_⟩
    · have : sg (algebraMap B L (β (∏ l, C'.coord l ^ C'.α l))) = 0 := by rw [← hτ, h0, map_zero]
      exact hBL (by rw [map_zero]; exact sg.toRingHom.injective (by rw [map_zero]; exact this))
    · rw [← hval, hτ]; exact hq' _ hxq
  have ht₁ := htilt sg₁ τ₁ hτ₁ h1q
  have ht₂ := htilt sg₂ τ₂ hτ₂ h2q
  obtain ⟨j₁, hj₁, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₁
  obtain ⟨j₂, hj₂, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂
  obtain ⟨hL₁, hD₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₁ j₁ ht₁ hj₁
  obtain ⟨hL₂, hD₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ₂ j₂ ht₂ hj₂
  have hFF : ∀ j : S' →+* WittVector p O, j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p) = (p : WittVector p O) :=
    fun j => by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_natCast, map_mul]
    rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').g = 0 from rfl, map_zero, mul_zero, sub_zero]
  have hcc : ∀ (j : S' →+* WittVector p O) (τ : S' →+* O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') τ j →
      ∀ s, WittVector.constantCoeff (j s) = τ s := fun j τ hj s => RingHom.congr_fun hj.1 s
  have hΦ : ∀ s, τ₁ (Φ s) = τ₂ (Φ s) := fun s => hinj (by
    rw [hτ₁, hτ₂]
    show sg₁ (algebraMap B L (β (Φ s))) = sg₂ (algebraMap B L (β (Φ s)))
    rw [hΦρ, sg₁.commutes, sg₂.commutes])
  have hag := hOne j₁ j₂ _ _ hL₁ hL₂ hD₁ (by rw [hFF j₁, hFF j₂]) (fun s => by
    rw [hFF j₁, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, hcc j₁ τ₁ hj₁,
      hcc j₂ τ₂ hj₂, hΦ, sub_self])
  have hτ : ∀ s', τ₁ s' = τ₂ s' := fun s' => by
    have := hag s'
    rw [hFF j₁, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, hcc j₁ τ₁ hj₁,
      hcc j₂ τ₂ hj₂] at this
    exact sub_eq_zero.1 this
  have hβ : ∀ s', sg₁ (algebraMap B L (β s')) = sg₂ (algebraMap B L (β s')) := fun s' => by
    exact (hτ₁ s').symm.trans ((congrArg _ (hτ s')).trans (hτ₂ s'))
  have hB : ∀ b, sg₁ (algebraMap B L b) = sg₂ (algebraMap B L b) := fun b => by
    obtain ⟨y, m, hu, hm⟩ := hloc b
    have hu' : IsUnit (sg₁ (algebraMap B L (β m))) := (hu.map (algebraMap B L)).map sg₁
    apply hu'.mul_left_cancel
    rw [← map_mul, ← map_mul, hm, hβ m, ← map_mul, ← map_mul, hm, hβ y]
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors B)
  ext b
  exact hB b

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointFactorization

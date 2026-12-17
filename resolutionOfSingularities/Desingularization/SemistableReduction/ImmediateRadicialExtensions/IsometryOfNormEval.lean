import Desingularization.SemistableReduction.ImmediateRadicialExtensions.UncountableResidueTranscendence
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.LargeResidueFieldStabilization
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.QuotientFractionFieldValue
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open Cardinal
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.UncountableResidueField
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem mk_le_max_of_isFractionRing {D K : Type u} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] : #K ≤ max #D ℵ₀ := by
  have hs : Function.Surjective (fun q : D × D => algebraMap D K q.1 / algebraMap D K q.2) := by
    intro z
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    exact ⟨(a, b), rfl⟩
  refine (mk_le_of_surjective hs).trans ?_
  rw [mk_prod, lift_id]
  exact (mul_le_max _ _).trans (by simp)

theorem mk_quotient_le {R : Type u} [CommRing R] (I : Ideal R) : #(R ⧸ I) ≤ #R :=
  mk_le_of_surjective Ideal.Quotient.mk_surjective

theorem mk_mvPolynomial_le_max {R : Type u} [CommRing R] : #(MvPolynomial ℕ R) ≤ max #R ℵ₀ := by
  have := MvPolynomial.cardinalMk_le_max_lift (σ := ℕ) (R := R)
  simpa using this

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_isometry_comp_eq_of_norm_eq (hX : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {D : Type u} [CommRing D] [IsDomain D]
    (gA gY : D →+* P) (hA : Function.Injective gA) (hgn : ∀ d, ‖gY d‖ = ‖gA d‖)
    (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hD : #D < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    ∃ g : P ≃+* P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ d, g (gA d) = gY d := by
  have hY : Function.Injective gY := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have := hgn d
    rw [hd, norm_zero, eq_comm, norm_eq_zero] at this
    exact hA (this.trans (map_zero gA).symm)
  let K := FractionRing D
  let lA : K →+* P := IsFractionRing.lift hA
  let lY : K →+* P := IsFractionRing.lift hY
  have hln : ∀ q, ‖lY q‖ = ‖lA q‖ := fun q => by
    obtain ⟨d1, d2, -, rfl⟩ := IsFractionRing.div_surjective (A := D) q
    simp only [map_div₀, lA, lY, IsFractionRing.lift_algebraMap, norm_div, hgn]
  let S := lA.fieldRange
  let e := lA.rangeRestrictFieldEquiv
  let σ : S →+* P := lY.comp e.symm.toRingHom
  have hσ : ∀ s : S, ‖σ s‖ = ‖(s : P)‖ := fun s => by
    simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hln]
    rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
  have hS : #S < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    rw [← mk_congr e.toEquiv]
    exact lt_of_le_of_lt mk_le_max_of_isFractionRing (max_lt hD h0)
  obtain ⟨g, hgi, hgσ⟩ := hX P ⟨hBig.ac, hBig.sph, hBig.onto⟩ S σ hσ (Or.inl ⟨h0, hS⟩)
  refine ⟨g, hgi, fun d => ?_⟩
  have hmem : gA d ∈ S := ⟨algebraMap D K d, IsFractionRing.lift_algebraMap hA d⟩
  have := hgσ ⟨gA d, hmem⟩
  simp only at this
  rw [this]
  simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have he : e.symm ⟨gA d, hmem⟩ = algebraMap D K d := by
    apply (RingHom.injective lA)
    rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
    exact (IsFractionRing.lift_algebraMap hA d).symm
  rw [he]
  exact IsFractionRing.lift_algebraMap hY d

theorem exists_isIsometryFixing_of_norm_eval_eq (hX : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (M : IntermediateField k P)
    (a y : ℕ → P) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hM : #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hy : ∀ F : MvPolynomial ℕ P, (∀ I, F.coeff I ∈ M) →
      ‖MvPolynomial.eval y F‖ = ‖MvPolynomial.eval a F‖) :
    ∃ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h ∧ ∀ j, h (a j) = y j := by
  classical
  let ψ : MvPolynomial ℕ M →+* MvPolynomial ℕ P := MvPolynomial.map (algebraMap M P)
  have hψc : ∀ (F : MvPolynomial ℕ M) I, (ψ F).coeff I ∈ M := fun F I => by
    simp only [ψ, MvPolynomial.coeff_map]; exact (F.coeff I).2
  let evA : MvPolynomial ℕ M →+* P := (MvPolynomial.eval a).comp ψ
  let evY : MvPolynomial ℕ M →+* P := (MvPolynomial.eval y).comp ψ
  have hn : ∀ F, ‖evY F‖ = ‖evA F‖ := fun F => hy (ψ F) (hψc F)
  haveI : (RingHom.ker evA).IsPrime := RingHom.ker_isPrime evA
  have hIY : ∀ F ∈ RingHom.ker evA, evY F = 0 := fun F hF => by
    rw [RingHom.mem_ker] at hF; rw [← norm_eq_zero, hn, norm_eq_zero]; exact hF
  let gA : MvPolynomial ℕ M ⧸ RingHom.ker evA →+* P :=
    Ideal.Quotient.lift (RingHom.ker evA) evA (fun F hF => hF)
  let gY : MvPolynomial ℕ M ⧸ RingHom.ker evA →+* P := Ideal.Quotient.lift _ evY hIY
  have hgn : ∀ d, ‖gY d‖ = ‖gA d‖ := fun d => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact hn r
  have hker : ∀ d, gA d = 0 → d = 0 := by
    intro d hd
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hd
  have hinj : Function.Injective gA := by
    intro a b hab
    apply sub_eq_zero.mp (hker (a - b) ?_)
    rw [gA.map_sub, hab, sub_self]
  have hD : #(MvPolynomial ℕ M ⧸ RingHom.ker evA) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (mk_quotient_le _) (lt_of_le_of_lt mk_mvPolynomial_le_max (max_lt hM h0))
  obtain ⟨g, hgi, key⟩ := exists_isometry_comp_eq_of_norm_eq hX hBig gA gY hinj hgn h0 hD
  have key' : ∀ r, g (evA r) = evY r := fun r => key (Ideal.Quotient.mk _ r)
  have hM' : ∀ m ∈ M, g m = m := fun m hm => by
    have := key' (MvPolynomial.C ⟨m, hm⟩)
    simpa [evA, evY, ψ] using this
  let h : P ≃ₐ[k] P := AlgEquiv.ofRingEquiv (f := g) (fun c => hM' _ (M.algebraMap_mem c))
  refine ⟨h, ⟨fun x => hgi x, fun x hx => hM' x hx⟩, fun j => ?_⟩
  show g (a j) = y j
  have := key' (MvPolynomial.X j)
  simpa [evA, evY, ψ] using this

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.UncountableResidueField

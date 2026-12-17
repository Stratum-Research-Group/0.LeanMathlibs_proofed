import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.TiltSeminormLifting
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.eval₂_map_intCast {N : ℕ} {L : Type*} [CommRing L] (c : ZMod p →+* L) (x : Fin N → L)
    (F : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.eval₂ c x (MvPolynomial.map (Int.castRingHom (ZMod p)) F) =
      MvPolynomial.eval₂ (Int.castRingHom L) x F := by
  rw [MvPolynomial.eval₂_map, RingHom.ext_int (c.comp (Int.castRingHom (ZMod p))) (Int.castRingHom L)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.eq_one_of_mul_eq_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = a * b := h.symm
    _ ≤ a := mul_le_of_le_one_right (zero_le : (0 : ℝ≥0) ≤ a) hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.exists_ringHom_realizing_seminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {S L : Type u} [CommRing S] [CommRing L]
    [CharP L p] [Algebra.EssFiniteType ℤ S] (ν : S →+* L) (μ : L → ℝ≥0) (hμ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm μ)
    (h1 : ∀ s, μ (ν s) ≤ 1) : ∃ τ' : S →+* O, ∀ s, V.v (τ' s) = μ (ν s) := by
  classical
  unfold UntiltLogChart.IsMulUltrametricSeminorm at hμ
  obtain ⟨hμ0, hμ1, hμmul, hμadd⟩ := hμ
  have := Algebra.EssFiniteType.isLocalization ℤ S
  
  let T : Finset S := Algebra.EssFiniteType.finset ℤ S
  let x : Fin T.card → S := fun i => (T.equivFin.symm i : S)
  have hrange : Set.range x = (T : Set S) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).2
    · intro hy
      exact ⟨T.equivFin ⟨y, hy⟩, by simp [x]⟩
  have hA : (MvPolynomial.aeval x).range = Algebra.EssFiniteType.subalgebra ℤ S := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hrange]
  
  let c : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
  let e : MvPolynomial (Fin T.card) (ZMod p) →+* L := MvPolynomial.eval₂Hom c (ν ∘ x)
  have he : ∀ F : MvPolynomial (Fin T.card) ℤ,
      e (MvPolynomial.map (Int.castRingHom (ZMod p)) F) = ν (MvPolynomial.aeval x F) := by
    intro F
    rw [MvPolynomial.coe_eval₂Hom, eval₂_map_intCast, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have hw : UntiltLogChart.IsMulUltrametricSeminorm (fun f => μ (e f)) := by
    unfold UntiltLogChart.IsMulUltrametricSeminorm
    refine ⟨by simp [hμ0], by simp [hμ1], fun f g => by simp [hμmul], fun f g => ?_⟩
    simp only [map_add]
    exact hμadd _ _
  have hw1 : ∀ f, μ (e f) ≤ 1 := by
    intro f
    obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
      (fun b => ZMod.intCast_surjective b) f
    rw [he]
    exact h1 _
  obtain ⟨τ, hτ⟩ := hF1 T.card (fun f => μ (e f)) hw hw1
  have hψ : ∀ F : MvPolynomial (Fin T.card) ℤ,
      V.v (MvPolynomial.eval₂Hom (Int.castRingHom O) τ F) = μ (ν (MvPolynomial.aeval x F)) := by
    intro F
    have hF := hτ (MvPolynomial.map (Int.castRingHom (ZMod p)) F)
    rw [eval₂_map_intCast] at hF
    rw [he] at hF
    rw [MvPolynomial.coe_eval₂Hom, ← hF]
  
  let f : MvPolynomial (Fin T.card) ℤ →ₐ[ℤ] Algebra.EssFiniteType.subalgebra ℤ S :=
    (MvPolynomial.aeval x).codRestrict _ (fun F => hA ▸ AlgHom.mem_range_self _ F)
  have hf : Function.Surjective f.toRingHom := by
    rintro ⟨y, hy⟩
    rw [← hA] at hy
    obtain ⟨F, rfl⟩ := hy
    exact ⟨F, rfl⟩
  have hker : RingHom.ker f.toRingHom ≤
      RingHom.ker (MvPolynomial.eval₂Hom (Int.castRingHom O) τ) := by
    intro F hF
    rw [RingHom.mem_ker] at hF ⊢
    apply V.eq_zero
    rw [hψ]
    have h0 : MvPolynomial.aeval x F = 0 := congrArg Subtype.val hF
    rw [h0, map_zero, hμ0]
  let g : Algebra.EssFiniteType.subalgebra ℤ S →+* O :=
    RingHom.liftOfSurjective f.toRingHom hf ⟨_, hker⟩
  have hg : ∀ a : Algebra.EssFiniteType.subalgebra ℤ S,
      V.v (g a) = μ (ν (algebraMap _ S a)) := by
    intro a
    obtain ⟨F, rfl⟩ := hf a
    simp only [g]
    rw [RingHom.liftOfSurjective_comp_apply]
    exact hψ F
  
  have hone : ∀ m : Algebra.EssFiniteType.submonoid ℤ S,
      μ (ν (algebraMap _ S (m : Algebra.EssFiniteType.subalgebra ℤ S))) = 1 := by
    intro m
    obtain ⟨u, hu⟩ : IsUnit (algebraMap _ S (m : Algebra.EssFiniteType.subalgebra ℤ S)) := m.2
    apply eq_one_of_mul_eq_one (h1 _) (h1 (↑u⁻¹ : S))
    rw [← hμmul, ← map_mul ν, ← hu, Units.mul_inv, map_one, hμ1]
  have hunit : ∀ m : Algebra.EssFiniteType.submonoid ℤ S,
      IsUnit (g (m : Algebra.EssFiniteType.subalgebra ℤ S)) := by
    intro m
    apply isUnit_of_dvd_one
    apply V.dvd_of_le
    rw [V.v.map_one, hg, hone]
  refine ⟨IsLocalization.lift (M := Algebra.EssFiniteType.submonoid ℤ S) (S := S) hunit,
    fun s => ?_⟩
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Algebra.EssFiniteType.submonoid ℤ S) s
  have hsm := IsLocalization.mk'_spec S a m
  have key := congrArg (IsLocalization.lift (M := Algebra.EssFiniteType.submonoid ℤ S) (S := S)
    hunit) hsm
  rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at key
  simp only
  calc V.v (IsLocalization.lift hunit (IsLocalization.mk' S a m))
        = V.v (IsLocalization.lift hunit (IsLocalization.mk' S a m)) * V.v (g m) := by
          rw [hg, hone, mul_one]
    _ = V.v (g a) := by rw [← V.v.map_mul, key]
    _ = μ (ν (algebraMap _ S a)) := hg a
    _ = μ (ν (IsLocalization.mk' S a m)) * μ (ν (algebraMap _ S (m : Algebra.EssFiniteType.subalgebra ℤ S))) := by
          rw [← hμmul, ← map_mul ν, hsm]
    _ = μ (ν (IsLocalization.mk' S a m)) := by rw [hone, mul_one]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.TiltSeminormLifting

import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.EssentialFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.UltrametricSeminormAtPrime
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.seminorm_unit_eq_one {D : Type u} [CommRing D] {w : D → ℝ≥0} (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w) (hw1 : ∀ d, w d ≤ 1) {u : D}
    (hu : IsUnit u) : w u = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h : w u * w ↑u⁻¹ = 1 := by rw [← hw.2.2.1, Units.mul_inv, hw.2.1]
  refine le_antisymm (hw1 _) ?_
  calc (1 : ℝ≥0) = w u * w ↑u⁻¹ := h.symm
    _ ≤ w u * 1 := mul_le_mul_of_nonneg_left (hw1 _) zero_le
    _ = w u := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.exists_ringHom_realizing_seminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {D : Type u} [CommRing D] [Nontrivial D] (σ : Finset D)
    (hσ : ∀ x : D, ∃ t ∈ Algebra.adjoin ℤ (σ : Set D), IsUnit t ∧ x * t ∈ Algebra.adjoin ℤ (σ : Set D))
    (hp : (p : D) = 0) (w : D → ℝ≥0) (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w) (hw1 : ∀ d, w d ≤ 1) :
    ∃ η : D →+* O, ∀ d, V.v (η d) = w d := by
  classical
  have : CharP D p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  let c : ZMod p →+* D := ZMod.castHom (dvd_refl p) D
  let e : Fin σ.card → D := fun i => (σ.equivFin.symm i : D)
  let φ : MvPolynomial (Fin σ.card) (ZMod p) →+* D := MvPolynomial.eval₂Hom c e
  have hadj : ∀ y ∈ Algebra.adjoin ℤ (σ : Set D), y ∈ φ.range := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨MvPolynomial.X (σ.equivFin ⟨x, hx⟩), ?_⟩
      simp [φ, e]
    | algebraMap m =>
      refine ⟨MvPolynomial.C (m : ZMod p), ?_⟩
      simp [φ, c]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨τ, hτ⟩ := hF1 σ.card (fun f => w (φ f))
    ⟨by simp [hw.1], by simp [hw.2.1], fun x y => by simp [hw.2.2.1], fun x y => by simp [hw.2.2.2]⟩
    (fun f => hw1 _)
  let ev : MvPolynomial (Fin σ.card) (ZMod p) →+* O := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) O) τ
  have hev : ∀ f, V.v (ev f) = w (φ f) := fun f => (hτ f).symm
  let B := φ.range
  have hsurj : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have hker : RingHom.ker φ.rangeRestrict ≤ RingHom.ker ev := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    have h0 : φ f = 0 := by
      have := congrArg Subtype.val hf
      simpa using this
    apply V.eq_zero
    rw [hev, h0, hw.1]
  let ψ0 : B →+* O := φ.rangeRestrict.liftOfRightInverse (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨ev, hker⟩
  have hψ0 : ∀ f, ψ0 (φ.rangeRestrict f) = ev f := fun f =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ f
  have hψv : ∀ b : B, V.v (ψ0 b) = w b := by
    intro b
    obtain ⟨f, rfl⟩ := hsurj b
    rw [hψ0, hev]; rfl
  let M : Submonoid B := (IsUnit.submonoid D).comap B.subtype
  have hloc : IsLocalization M D := by
    constructor; constructor
    · intro y; exact y.2
    · intro x
      obtain ⟨t, ht, hu, hxt⟩ := hσ x
      exact ⟨⟨⟨x * t, hadj _ hxt⟩, ⟨⟨t, hadj _ ht⟩, hu⟩⟩, rfl⟩
    · intro x y hxy
      exact ⟨1, by simpa using Subtype.ext hxy⟩
  have hunit : ∀ y : M, IsUnit (ψ0 y) := by
    intro y
    have h1 : V.v (ψ0 y) = 1 := by rw [hψv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.seminorm_unit_eq_one hw hw1 y.2
    have : ψ0 y ∣ 1 := V.dvd_of_le 1 (ψ0 y) (by rw [h1, map_one])
    exact isUnit_of_dvd_one this
  let η : D →+* O := IsLocalization.lift (M := M) (S := D) hunit
  refine ⟨η, fun d => ?_⟩
  obtain ⟨⟨b, m⟩, hbm⟩ := IsLocalization.surj M d
  have h1 : η d * ψ0 m = ψ0 b := by
    have := congrArg η hbm
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  have h2 : V.v (ψ0 m) = 1 := by rw [hψv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.seminorm_unit_eq_one hw hw1 m.2
  have h3 : w d * w (m : D) = w b := by
    rw [← hw.2.2.1]; exact congrArg w hbm
  have h4 : w (m : D) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.seminorm_unit_eq_one hw hw1 m.2
  calc V.v (η d) = V.v (η d) * V.v (ψ0 m) := by rw [h2, mul_one]
    _ = V.v (ψ0 b) := by rw [← map_mul, h1]
    _ = w b := hψv b
    _ = w d := by rw [← h3, h4, mul_one]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointAtPrime.UltrametricSeminormAtPrime

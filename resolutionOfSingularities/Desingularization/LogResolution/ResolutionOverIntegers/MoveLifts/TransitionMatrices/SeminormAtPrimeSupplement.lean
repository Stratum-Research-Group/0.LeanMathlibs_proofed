import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ValuedPointOfDvrLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SeminormAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SeminormAtPrimeSupplement
section

open NNReal IsDiscreteValuationRing

universe u w

section

end

section

section
variable {C : Type w} [CommRing C] [IsDomain C] (q : Ideal C) [q.IsPrime]
  [IsDiscreteValuationRing (Localization.AtPrime q)]

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.dvrPoint_of_perfectCompleteValuation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsValuedPointOfDvrLocalization.{u, w} V := by
  classical
  intro hF C _ _ _ _ q _ hdvr f hfq hfnz
  let σ := Algebra.EssFiniteType.finset (ZMod p) C
  let N := σ.card
  let x : Fin N → C := fun i => (σ.equivFin.symm i : C)
  let ψ := MvPolynomial.aeval (R := ZMod p) x
  let A := Algebra.EssFiniteType.subalgebra (ZMod p) C
  have hx : Set.range x = (σ : Set C) := by
    ext c; constructor
    · rintro ⟨i, rfl⟩; exact (σ.equivFin.symm i).2
    · intro hc; exact ⟨σ.equivFin ⟨c, hc⟩, by simp [x]⟩
  have hrange : ∀ a ∈ A, ∃ P, ψ P = a := by
    intro a ha
    have : a ∈ (MvPolynomial.aeval (R := ZMod p) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, hx]; exact ha
    exact this
  let w : MvPolynomial (Fin N) (ZMod p) → ℝ≥0 := fun P => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime q (ψ P)
  have hsemi : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w := by
    refine ⟨by simp [w, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_zero], by simp [w, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_one],
      fun a b => by simp [w, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_mul], fun a b => by simpa [w] using _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_add_le q _ _⟩
  obtain ⟨τ, hτ⟩ := hF N w hsemi fun P => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_le_one q _
  let φ₀ := MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) O) τ
  have hφ₀ : ∀ P, V.v (φ₀ P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime q (ψ P) := fun P => (hτ P).symm
  have hker : ∀ P Q, ψ P = ψ Q → φ₀ P = φ₀ Q := by
    intro P Q h
    have h0 : V.v (φ₀ (P - Q)) = 0 := by
      rw [hφ₀, map_sub, h, sub_self, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_zero]
    have := V.eq_zero _ h0
    rwa [map_sub, sub_eq_zero] at this
  let pre : A → MvPolynomial (Fin N) (ZMod p) := fun a => Classical.choose (hrange a.1 a.2)
  have hpre : ∀ a : A, ψ (pre a) = a.1 := fun a => Classical.choose_spec (hrange a.1 a.2)
  have hkey : ∀ (a : A) P, ψ P = a.1 → φ₀ (pre a) = φ₀ P := fun a P h => hker _ _ ((hpre a).trans h.symm)
  let α : A →+* O :=
    { toFun := fun a => φ₀ (pre a)
      map_one' := by rw [hkey 1 1 (by simp), map_one]
      map_mul' := fun a b => by
        rw [hkey (a * b) (pre a * pre b) (by simp [hpre]), map_mul]
      map_zero' := by rw [hkey 0 0 (by simp), map_zero]
      map_add' := fun a b => by
        rw [hkey (a + b) (pre a + pre b) (by simp [hpre]), map_add] }
  have hα : ∀ a : A, V.v (α a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime q a.1 := fun a => by
    show V.v (φ₀ (pre a)) = _
    rw [hφ₀, hpre]
  have hunit : ∀ m : Algebra.EssFiniteType.submonoid (ZMod p) C, IsUnit (α m) := by
    intro m
    have hm : IsUnit ((m : A) : C) := m.2
    have h1 : V.v (α m) = 1 := by rw [hα, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_of_isUnit q hm]
    exact isUnit_of_dvd_one (V.dvd_of_le 1 (α m) (by rw [h1, map_one]))
  let φ : C →+* O := IsLocalization.lift (M := Algebra.EssFiniteType.submonoid (ZMod p) C) (S := C) hunit
  have hφ : ∀ c, V.v (φ c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime q c := by
    intro c
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj (Algebra.EssFiniteType.submonoid (ZMod p) C) c
    have hm : IsUnit ((m : A) : C) := m.2
    have h2 := congrArg φ h
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h2
    have h3 := congrArg V.v h2
    rw [map_mul, hα, hα, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_of_isUnit q hm, mul_one] at h3
    rw [h3]
    have h4 : ((a : A) : C) = c * ((m : A) : C) := h.symm
    rw [h4, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_of_isUnit q hm, mul_one]
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hfnz
  refine ⟨φ, fun h => ?_, ?_, fun d => ?_⟩
  · have := hφ f
    rw [h, map_zero, eq_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_eq_zero_iff] at this
    exact hf0 this
  · rw [hφ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_lt_one_of_mem q hfq
  · rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.SeminormAtPrime.seminormAtPrime_le_iff_dvd, ← hφ, ← hφ]
    constructor
    · exact fun h => V.dvd_of_le _ _ h
    · rintro ⟨y, hy⟩
      rw [hy, map_mul]
      exact mul_le_of_le_one_right zero_le (V.le_one y)

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SeminormAtPrimeSupplement

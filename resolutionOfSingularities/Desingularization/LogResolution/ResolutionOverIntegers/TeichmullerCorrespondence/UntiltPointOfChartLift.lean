import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem coe_ne_zero_of_notMem {R : Subalgebra Λ K} {q : Ideal R} {b : R} (hb : b ∉ q) : (b : K) ≠ 0 := by
  intro h0; apply hb; have : b = 0 := Subtype.ext h0
  rw [this]; exact q.zero_mem

theorem le_localizationAt (R : Subalgebra Λ K) (q : Ideal R) : R ≤ localizationAt R q := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt (R : Subalgebra Λ K) (q : Ideal R) {b : R} (hb : b ∉ q) : (b : K)⁻¹ ∈ localizationAt R q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem exists_mul_eq_of_mem_localizationAt (R : Subalgebra Λ K) (q : Ideal R) (hq : q.IsPrime) (z : K) (hz : z ∈ localizationAt R q) :
    ∃ x b : R, b ∉ q ∧ z * (b : K) = x := by
  have h1 : (1 : R) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h)
  unfold localizationAt at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | ⟨b, hb, rfl⟩
    · exact ⟨⟨z, hz⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp [coe_ne_zero_of_notMem hb]⟩
  | algebraMap a => exact ⟨algebraMap Λ R a, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x1, b1, hb1, e1⟩ := hx
    obtain ⟨y1, b2, hb2, e2⟩ := hy
    refine ⟨x1 * b2 + y1 * b1, b1 * b2, hq.mul_notMem hb1 hb2, ?_⟩
    push_cast; rw [← e1, ← e2]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨x1, b1, hb1, e1⟩ := hx
    obtain ⟨y1, b2, hb2, e2⟩ := hy
    refine ⟨x1 * y1, b1 * b2, hq.mul_notMem hb1 hb2, ?_⟩
    push_cast; rw [← e1, ← e2]; ring

noncomputable abbrev algebraLocalizationAt (R : Subalgebra Λ K) (q : Ideal R) : Algebra R (localizationAt R q) :=
  (Subalgebra.inclusion (le_localizationAt R q)).toRingHom.toAlgebra

theorem isLocalization_localizationAt (R : Subalgebra Λ K) (q : Ideal R) (hq : q.IsPrime) :
    @IsLocalization R _ (@Ideal.primeCompl R _ q hq) (localizationAt R q) _ (algebraLocalizationAt R q) := by
  let _ := algebraLocalizationAt R q
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro y
    refine isUnit_iff_exists_inv.mpr ⟨⟨((y : R) : K)⁻¹, inv_mem_localizationAt R q y.2⟩, ?_⟩
    apply Subtype.ext
    show ((y : R) : K) * ((y : R) : K)⁻¹ = 1
    exact mul_inv_cancel₀ (coe_ne_zero_of_notMem y.2)
  · intro z
    obtain ⟨x, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt R q hq z z.2
    exact ⟨⟨x, ⟨b, hb⟩⟩, Subtype.ext e⟩
  · intro x y h
    refine ⟨1, ?_⟩
    have e : ((algebraMap R (localizationAt R q) x : localizationAt R q) : K) = ((algebraMap R (localizationAt R q) y : localizationAt R q) : K) :=
      congrArg Subtype.val h
    have : x = y := Subtype.ext e
    rw [this]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

noncomputable def quotientEquationToUntiltRing (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) :
    D.S ⧸ Ideal.span {D.C.equation p} →+* UntiltRing V (j (D.C.equation p)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (j (c * D.C.equation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem quotientEquationToUntiltRing_mk (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) (s : D.S) :
    quotientEquationToUntiltRing V D j (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := rfl

noncomputable def toUntiltRing (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O) :
    D.R →+* UntiltRing V (j (D.C.equation p)) := (quotientEquationToUntiltRing V D j).comp D.ι

section
variable (V : PerfectCompleteValuation p O) (D : FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (j : D.S →+* WittVector p O)
  [IsDomain (UntiltRing V (j (D.C.equation p)))]

noncomputable abbrev kerToUntiltRing : Ideal D.R := RingHom.ker (toUntiltRing V D j)

instance instIsPrimeKerToUntiltRing : (kerToUntiltRing V D j).IsPrime := RingHom.ker_isPrime _

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift

import Mathlib
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KillingVariables
section

open MvPolynomial

variable {k : ℕ} (T : Set (Fin k)) [DecidablePred (· ∈ T)]

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables (S : Type*) [CommRing S] : MvPolynomial (Fin k) S →ₐ[S] MvPolynomial {l // l ∉ T} S :=
  aeval fun l => if h : l ∈ T then 0 else X ⟨l, h⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_mem (S : Type*) [CommRing S] {l : Fin k} (h : l ∈ T) : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S (X l) = 0 := by
  simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables, h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_not_mem (S : Type*) [CommRing S] {l : Fin k} (h : l ∉ T) : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S (X l) = X ⟨l, h⟩ := by
  simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables, h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_rename (S : Type*) [CommRing S] (g : MvPolynomial {l // l ∉ T} S) :
    _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S (rename Subtype.val g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p l hp => rw [map_mul, map_mul, hp, rename_X, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_not_mem T S l.2]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.sub_rename_killVariables_mem (S : Type*) [CommRing S] (f : MvPolynomial (Fin k) S) :
    f - rename Subtype.val (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S f) ∈ Ideal.span ((X : Fin k → MvPolynomial (Fin k) S) '' T) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables]
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (rename Subtype.val (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S p) + rename Subtype.val (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S q)) =
      (p - rename Subtype.val (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S p)) + (q - rename Subtype.val (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S q)) by ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p l hp =>
    by_cases hl : l ∈ T
    · rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_mem T S hl, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, hl, rfl⟩)
    · rw [map_mul, map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_not_mem T S hl, rename_X, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_killVariables (S : Type*) [CommRing S] :
    RingHom.ker (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S).toRingHom = Ideal.span ((X : Fin k → MvPolynomial (Fin k) S) '' T) := by
  apply le_antisymm
  · intro f hf
    have h0 : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S f = 0 := hf
    have h1 := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.sub_rename_killVariables_mem T S f
    rwa [h0, map_zero, sub_zero] at h1
  · rw [Ideal.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_X_of_mem T S hl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_surjective (S : Type*) [CommRing S] : Function.Surjective (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T S) :=
  fun g => ⟨_, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_rename T S g⟩

variable {R : Type*} [CommRing R] (𝔞 : Ideal R)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables : MvPolynomial (Fin k) R →+* MvPolynomial {l // l ∉ T} (R ⧸ 𝔞) :=
  (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables T (R ⧸ 𝔞)).toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk 𝔞))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables_surjective : Function.Surjective (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables T 𝔞) :=
  (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.killVariables_surjective T _).comp (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_reduceAndKillVariables : RingHom.ker (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables T 𝔞) =
    Ideal.map (C : R →+* MvPolynomial (Fin k) R) 𝔞 ⊔ Ideal.span ((X : Fin k → MvPolynomial (Fin k) R) '' T) := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.reduceAndKillVariables, ← RingHom.comap_ker, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_killVariables]
  have hspan : Ideal.span ((X : Fin k → MvPolynomial (Fin k) (R ⧸ 𝔞)) '' T) =
      Ideal.map (MvPolynomial.map (Ideal.Quotient.mk 𝔞)) (Ideal.span ((X : Fin k → MvPolynomial (Fin k) R) '' T)) := by
    rw [Ideal.map_span, ← Set.image_comp]
    congr 1
    ext; simp
  rw [hspan, Ideal.comap_map_of_surjective (MvPolynomial.map (σ := Fin k) (Ideal.Quotient.mk 𝔞))
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)]
  rw [← RingHom.ker_eq_comap_bot, MvPolynomial.ker_map, Ideal.mk_ker, sup_comm]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_map_C_sup_span_X [𝔞.IsPrime] :
    (Ideal.map (C : R →+* MvPolynomial (Fin k) R) 𝔞 ⊔ Ideal.span ((X : Fin k → MvPolynomial (Fin k) R) '' T)).IsPrime := by
  rw [← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ker_reduceAndKillVariables]
  exact RingHom.ker_isPrime _

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KillingVariables

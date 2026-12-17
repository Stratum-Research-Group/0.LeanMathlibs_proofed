import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.StableUnderFiniteType
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FrobeniusFiniteField

abbrev pthPowerSubfield (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [CharP F p] : Subfield F := (frobenius F p).fieldRange

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_char_mem_frobeniusRange {F : Type u} [Field F] [CharP F p] (x : F) : x ^ p ∈ pthPowerSubfield p F :=
  RingHom.mem_fieldRange.2 ⟨x, by rw [frobenius_def]⟩

theorem isIntegral_frobeniusRange {F : Type u} [Field F] [CharP F p] (x : F) : IsIntegral (pthPowerSubfield p F) x := by
  refine ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, pow_char_mem_frobeniusRange x⟩,
    Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  exact sub_eq_zero.2 rfl

theorem finiteDimensional_of_isFrobeniusFinite {F : Type u} [Field F] [CharP F p] (h : IsFrobeniusFinite p F) :
    FiniteDimensional (pthPowerSubfield p F) F := by
  have hc : frobenius F p = (pthPowerSubfield p F).subtype.comp (frobenius F p).rangeRestrictField := by ext; rfl
  have h2 : ((pthPowerSubfield p F).subtype).Finite :=
    RingHom.Finite.of_comp_finite (f := (frobenius F p).rangeRestrictField) (hc ▸ h)
  exact h2

theorem isFrobeniusFinite_of_finiteDimensional {F : Type u} [Field F] [CharP F p]
    [h : FiniteDimensional (pthPowerSubfield p F) F] : IsFrobeniusFinite p F := by
  have hc : frobenius F p = (pthPowerSubfield p F).subtype.comp (frobenius F p).rangeRestrictField := by ext; rfl
  unfold IsFrobeniusFinite
  rw [hc]
  refine RingHom.Finite.comp h (RingHom.Finite.of_surjective _ ?_)
  rintro ⟨y, z, rfl⟩
  exact ⟨z, rfl⟩

end FrobeniusFiniteField

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType.FrobeniusFiniteField in
theorem isFrobeniusFinite_of_fg : FrobeniusFiniteStableUnderFiniteType.{u} := by
  classical
  intro p _ k K _ _ _ _ _ hfg hk
  obtain ⟨T, hT⟩ := hfg
  haveI := finiteDimensional_of_isFrobeniusFinite hk
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := pthPowerSubfield p k) (M := k)
  set S : Finset K := s.image (algebraMap k K) ∪ T with hSdef
  set E := IntermediateField.adjoin (pthPowerSubfield p K) (S : Set K) with hEdef
  have hfd : FiniteDimensional (pthPowerSubfield p K) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => isIntegral_frobeniusRange x)
  have hsub : (S : Set K) ⊆ E := IntermediateField.subset_adjoin _ _
  have hKp : ∀ y : K, y ^ p ∈ E := fun y => E.algebraMap_mem ⟨y ^ p, pow_char_mem_frobeniusRange y⟩
  have hkE : ∀ c : k, algebraMap k K c ∈ E := by
    intro c
    have hc : c ∈ Submodule.span (pthPowerSubfield p k) (s : Set k) := by rw [hs]; trivial
    induction hc using Submodule.span_induction with
    | mem x hx => exact hsub (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact E.add_mem hx hy
    | smul a x _ hx =>
      obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 a.2
      rw [Subfield.smul_def, smul_eq_mul, map_mul, ← hz, frobenius_def, map_pow]
      exact E.mul_mem (hKp _) hx
  let E' : IntermediateField k K := { E.toSubfield with algebraMap_mem' := hkE }
  have hTE : ((T : Set K)) ⊆ E' := fun x hx => hsub (by simp [hSdef, hx])
  have hE'top : E' = ⊤ := eq_top_iff.2 (hT ▸ IntermediateField.adjoin_le_iff.2 hTE)
  have hEtop : E = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have : x ∈ E' := hE'top ▸ IntermediateField.mem_top
    exact this
  haveI : FiniteDimensional (pthPowerSubfield p K) (⊤ : IntermediateField (pthPowerSubfield p K) K) := hEtop ▸ hfd
  haveI : FiniteDimensional (pthPowerSubfield p K) K := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  exact isFrobeniusFinite_of_finiteDimensional

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

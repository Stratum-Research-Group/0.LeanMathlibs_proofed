import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.GaussNormEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] (p : ℕ) [hp : Fact p.Prime] [CharP Q p]

lemma isInvariant_of_mem_roots (ψ : A →+* PowerSeries Q) (ι : A →+* Q)
    (h0 : ∀ y, PowerSeries.constantCoeff (ψ y) = ι y) (x : A) (hx : ∀ M : ℕ, ∃ y : A, y ^ p ^ M = x) :
    ψ x = PowerSeries.C (ι x) := by
  have : CharP (PowerSeries Q) p := charP_of_injective_ringHom PowerSeries.C_injective p
  ext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, PowerSeries.coeff_zero_C]
  · obtain ⟨y, rfl⟩ := hx d
    have hX : PowerSeries.X ∣ ψ y - PowerSeries.C (ι y) := by
      rw [PowerSeries.X_dvd_iff, map_sub, h0, PowerSeries.constantCoeff_C, sub_self]
    obtain ⟨g, hg⟩ := hX
    have hψ : ψ y = PowerSeries.C (ι y) + PowerSeries.X * g := by rw [← hg]; ring
    rw [map_pow, hψ, add_pow_char_pow, mul_pow, ← map_pow, PowerSeries.coeff_C,
      if_neg hd.ne', map_add, PowerSeries.coeff_C, if_neg hd.ne', zero_add,
      PowerSeries.coeff_X_pow_mul', if_neg (not_le.2 (Nat.lt_pow_self hp.out.one_lt))]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

def subalgebra (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

variable (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j)

lemma coe_subalgebra : (subalgebra T : Set P) = T.ambientAlgebra := rfl

lemma extension_le_subalgebra {x : P} (hx : x ∈ T.K') : x ∈ subalgebra T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hx))

lemma eta_mem_subalgebra (h : K) : η h ∈ subalgebra T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨h, rfl⟩))

lemma subalgebra_le_ambient {x : P} (hx : x ∈ subalgebra T) : x ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨h, rfl⟩)
    · exact T.le₂ hy
    · exact T.L_le h
  have h2 := Subring.topologicalClosure_minimal _ h1 T.closed
  exact h2 hx

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling

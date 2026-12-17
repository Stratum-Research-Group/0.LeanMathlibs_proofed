import Desingularization.LogResolution.ContractionFlows.EvalAtPoint
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] (p : ℕ) [hp : Fact p.Prime] [CharP Q p]

lemma eq_C_of_forall_exists_pow_char_pow_eq (ψ : A →+* PowerSeries Q) (ι : A →+* Q)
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

def closedSubring (T : UltrametricSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

variable (T : UltrametricSetting p η n n' j)

lemma coe_closedSubring : (closedSubring T : Set P) = T.adjoinRangeClosure := rfl

lemma mem_closedSubring_of_mem_coeffField {x : P} (hx : x ∈ T.K') : x ∈ closedSubring T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hx))

lemma eta_mem_closedSubring (h : K) : η h ∈ closedSubring T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨h, rfl⟩))

lemma mem_ambientField_of_mem_closedSubring {x : P} (hx : x ∈ closedSubring T) : x ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨h, rfl⟩)
    · exact T.le₂ hy
    · exact T.L_le h
  have h2 := Subring.topologicalClosure_minimal _ h1 T.closed
  exact h2 hx

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

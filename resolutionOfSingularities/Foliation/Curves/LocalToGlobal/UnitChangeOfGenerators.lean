import Foliation.Curves.LocalToGlobal.KummerUnitStabilityStatements
import Foliation.Curves.GlobalStep.UnitMulDerivationGood

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalGeneratorAt_eq_unit_mul (D : Derivation k K K) (R₀ : Subalgebra k K) {l l' : K}
    (h : IsLocalGeneratorAt k D R₀ l) (h' : IsLocalGeneratorAt k D R₀ l') :
    ∃ c : K, c ∈ R₀ ∧ c ≠ 0 ∧ c⁻¹ ∈ R₀ ∧ l = c * l' := by
  obtain ⟨c, hc, hlc⟩ := h'.2 l h.1
  obtain ⟨c', hc', hlc'⟩ := h.2 l' h'.1
  by_cases hl' : l' = 0
  · refine ⟨1, R₀.one_mem, one_ne_zero, by rw [inv_one]; exact R₀.one_mem, ?_⟩
    rw [hlc, hl', mul_zero, mul_zero]
  · have hcc : c' * c = 1 := by
      have e : l' = (c' * c) * l' := by rw [mul_assoc, ← hlc, ← hlc']
      exact mul_right_cancel₀ hl' (e.symm.trans (one_mul l').symm)
    have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one hcc
    refine ⟨c, hc, hc0, ?_, hlc⟩
    rw [inv_eq_of_mul_eq_one_left hcc]; exact hc'

theorem eq_unit_mul_of_spanIn_singleton_eq (y : Subalgebra k K) {f f' : K} (hf : f ≠ 0) (h : spanIn y {f} = spanIn y {f'}) :
    ∃ d : K, d ∈ y ∧ d ≠ 0 ∧ d⁻¹ ∈ y ∧ f = d * f' := by
  have h1 : f ∈ spanIn y {f'} := by
    rw [← h]; exact Submodule.subset_span rfl
  have h2 : f' ∈ spanIn y {f} := by
    rw [h]; exact Submodule.subset_span rfl
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨d', hd'⟩ := Submodule.mem_span_singleton.mp h2
  simp only [Subalgebra.smul_def, smul_eq_mul] at hd hd'
  have hf' : f' ≠ 0 := by rintro rfl; rw [mul_zero] at hd; exact hf hd.symm
  have hdd : (d : K) * d' = 1 := by
    have e : f = ((d : K) * d') * f := by rw [mul_assoc, hd', hd]
    exact mul_right_cancel₀ hf (e.symm.trans (one_mul f).symm)
  refine ⟨d, d.2, left_ne_zero_of_mul_eq_one hdd, ?_, hd.symm⟩
  rw [inv_eq_of_mul_eq_one_right hdd]; exact d'.2

variable [CharZero k] {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem vgDataAt_of_unit_mul (D : Derivation k K K) {l l' fπ fπ' : K} {r : ℕ} (n : Fin r → L) (a : Fin r → ℕ)
    (c0 : Fin r → ℤ) (Ot : Subalgebra k L) (M : Ideal Ot) (c d : K) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc : algebraMap K L c ∈ Desingularization.LogRegularModels.localizationAt Ot M) (hc' : algebraMap K L c⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M) (hd : algebraMap K L d ∈ Desingularization.LogRegularModels.localizationAt Ot M)
    (hd' : algebraMap K L d⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M)
    (hl : l = c * l') (hf : fπ = d * fπ') (hV : KummerVeryGoodDataAt D l' fπ' n a c0 Ot M) :
    KummerVeryGoodDataAt D l fπ n a c0 Ot M := by
  obtain ⟨hM, ⟨u, hu0, hu, hu', hfu⟩, hreg, hn, hli, hv4⟩ := hV
  refine ⟨hM, ⟨algebraMap K L d * u, ?_, ?_, ?_, ?_⟩, hreg, hn, hli, ?_⟩
  · exact mul_ne_zero ((map_ne_zero _).2 hd0) hu0
  · exact (Desingularization.LogRegularModels.localizationAt Ot M).mul_mem hd hu
  · rw [mul_inv, ← map_inv₀]; exact (Desingularization.LogRegularModels.localizationAt Ot M).mul_mem hd' hu'
  · rw [hf, map_mul, hfu, mul_assoc]
  · intro δ hδ
    set C : L := algebraMap K L c with hC
    have hC0 : C ≠ 0 := (map_ne_zero _).2 hc0
    let δ' : Derivation k L L := C⁻¹ • δ
    have hδ' : ∀ a' : K, δ' (algebraMap K L a') = algebraMap K L (l' * D a') := by
      intro a'
      show C⁻¹ * δ (algebraMap K L a') = _
      rw [hδ a', hl, hC, ← map_inv₀, ← map_mul]
      congr 1
      field_simp
    obtain ⟨hp, hlog, hgood⟩ := hv4 δ' hδ'
    set g : L := ∏ i, n i ^ c0 i
    have hθ : ∀ x, g⁻¹ * δ x = C * (g⁻¹ * δ' x) := by
      intro x
      show g⁻¹ * δ x = C * (g⁻¹ * (C⁻¹ * δ x))
      field_simp
    refine ⟨fun s hs => ?_, fun i => ?_, ?_⟩
    · show g⁻¹ * δ s ∈ Desingularization.LogRegularModels.localizationAt Ot M
      rw [hθ]; exact (Desingularization.LogRegularModels.localizationAt Ot M).mul_mem hc (hp s hs)
    · obtain ⟨e, he, hne⟩ := hlog i
      refine ⟨C * e, (Desingularization.LogRegularModels.localizationAt Ot M).mul_mem hc he, ?_⟩
      show g⁻¹ * δ (n i) = _
      rw [hθ]
      have : g⁻¹ * δ' (n i) = n i * e := hne
      rw [this]; ring
    · haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt Ot M) := hreg.toIsLocalRing
      let Θ : Derivation k L L := g⁻¹ • δ'
      have hΘ : ∀ x, Θ x = g⁻¹ * δ' x := fun x => rfl
      have hΘS : ∀ s ∈ Desingularization.LogRegularModels.localizationAt Ot M, Θ s ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun s hs => by rw [hΘ]; exact hp s hs
      have hCinv : C⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M := by rw [hC, ← map_inv₀]; exact hc'
      have key := unitMulDerivationLogCanonicalIff k L (Desingularization.LogRegularModels.localizationAt Ot M) inferInstance Θ hΘS C hC0 hc hCinv
      have e1 : (fun x => g⁻¹ * δ x) = fun x => C * Θ x := funext fun x => by rw [hΘ, hθ]
      show IsLogCanonicalAt k (Desingularization.LogRegularModels.localizationAt Ot M) (fun x => g⁻¹ * δ x)
      rw [e1]
      exact key.2 (by
        have e2 : (⇑Θ) = fun x => g⁻¹ * δ' x := funext hΘ
        rw [e2]; exact hgood)

end Foliation.Curves.LocalToGlobal

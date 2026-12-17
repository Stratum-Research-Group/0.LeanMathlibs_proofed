import Foliation.AllRanks.Local.Slicing.SliceExistence
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodEtaleInvariance

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_mapsTo_of_indEtale {S T : Subalgebra k E} (hST : IsLocalIndEtaleOver S T) {θ : Derivation k E E}
    (hθ : ∀ s ∈ S, θ s ∈ S) : ∀ t ∈ T, θ t ∈ T := by
  obtain ⟨h, hie⟩ := hST
  letI : Algebra S T := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let N : Submodule T E := LinearMap.range (Algebra.linearMap T E)
  have hN : ∀ x : E, x ∈ N ↔ x ∈ T := fun x => by
    constructor
    · rintro ⟨t, rfl⟩; exact t.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  haveI : IsScalarTower S T E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsmul : ∀ (t : T) (x : E), t • (Submodule.Quotient.mk x : E ⧸ N) = Submodule.Quotient.mk ((t : E) * x) :=
    fun t x => by rw [← Submodule.Quotient.mk_smul]; rfl
  have hsmulS : ∀ (s : S) (x : E), s • (Submodule.Quotient.mk x : E ⧸ N) = Submodule.Quotient.mk ((s : E) * x) :=
    fun s x => by rw [← Submodule.Quotient.mk_smul]; rfl
  let Dq : Derivation S T (E ⧸ N) :=
    { toFun := fun t => Submodule.Quotient.mk (θ (t : E))
      map_add' := fun a b => by
        show Submodule.Quotient.mk (θ ((a : E) + (b : E))) =
          Submodule.Quotient.mk (θ (a : E)) + Submodule.Quotient.mk (θ (b : E))
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun s t => by
        have e1 : ((s • t : T) : E) = (s : E) * (t : E) := by
          first
            | rfl
            | (rw [Algebra.smul_def]; rfl)
            | (rw [Subalgebra.coe_smul, Algebra.smul_def]; rfl)
            | simp [Algebra.smul_def]
        show Submodule.Quotient.mk (θ ((s • t : T) : E)) = s • Submodule.Quotient.mk (θ (t : E))
        rw [e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Submodule.Quotient.mk_add]
        have h0 : (Submodule.Quotient.mk ((t : E) * θ s) : E ⧸ N) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero, hN]
          exact T.mul_mem t.2 (h (hθ s s.2))
        rw [h0, add_zero, hsmulS]
      map_one_eq_zero' := by
        show Submodule.Quotient.mk (θ ((1 : T) : E)) = 0
        rw [OneMemClass.coe_one, Derivation.map_one_eq_zero, Submodule.Quotient.mk_zero]
      leibniz' := fun a b => by
        show Submodule.Quotient.mk (θ ((a : E) * (b : E))) =
          a • Submodule.Quotient.mk (θ (b : E)) + b • Submodule.Quotient.mk (θ (a : E))
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Submodule.Quotient.mk_add, hsmul, hsmul] }
  have hD := GoodLocus.derivation_eq_zero_of_localIndEtale hie Dq
  intro t ht
  have h0 : Dq ⟨t, ht⟩ = 0 := by rw [hD]; rfl
  have h1 : (Submodule.Quotient.mk (θ t) : E ⧸ N) = 0 := h0
  rw [Submodule.Quotient.mk_eq_zero, hN] at h1
  exact h1

end Gen

section TTR

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem foliationLogDerivations_subset_chartFoliationLogDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.foliationLogDerivations ⊆ P.chartFoliationLogDerivations := by
  intro θ hθ
  have hR : ∀ t ∈ P.chart.R, θ t ∈ P.chart.R := derivation_mapsTo_of_indEtale hP.2.2.2.1.2.2.1 hθ.2.1
  refine ⟨hθ.1, hR, fun b => ?_⟩
  obtain ⟨w, hw, hwe⟩ := hθ.2.2 b
  have hepU := isUnitIn_ep P.chart hP.1.isOfRationalType.2.1 hP.2.2.1 hP.2.2.2.1.1 b
  have hepR : P.boundaryScale b ∈ P.chart.R := hP.2.2.2.1.1 b
  refine ⟨w - θ (P.boundaryScale b) * (P.boundaryScale b)⁻¹, sub_mem (scaledBoundaryNormalization_le_R P hP hw) (mul_mem (hR _ hepR) hepU.2.2), ?_⟩
  have hzs : scaledBoundary P.chart P.boundaryScale b = P.boundaryScale b * chartBoundary P.chart b := rfl
  have hl := θ.leibniz (P.boundaryScale b) (chartBoundary P.chart b)
  rw [← hzs, hwe, hzs, smul_eq_mul, smul_eq_mul] at hl
  have hep0 := hepU.2.1
  field_simp
  linear_combination -hl

end TTR

end Foliation.AllRanks.Local.Slicing

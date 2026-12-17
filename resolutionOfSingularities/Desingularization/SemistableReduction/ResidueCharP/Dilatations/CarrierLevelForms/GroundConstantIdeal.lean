import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealFormExistence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupRadical
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

theorem exists_pow_mem_span_of_forall_mem_spec {A : Subalgebra vk.integer K} {S : Set K} {x : K} (hxA : x ∈ A)
    (hx : ∀ R ∈ spec A, ∃ n : ℕ, x ^ n ∈ span R S) : ∃ n : ℕ, ∀ m, n ≤ m → x ^ m ∈ span A S := by
  let I : Ideal A :=
    { carrier := {a | ∃ n : ℕ, (a : K) * x ^ n ∈ Submodule.span A S}
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have e : ((a + b : A) : K) * x ^ (n + m) = x ^ m * ((a : K) * x ^ n) + x ^ n * ((b : K) * x ^ m) := by
          rw [Subalgebra.coe_add, pow_add]; ring
        rw [e]
        exact add_mem (LocalSubalgebras.mul_mem_span (A.pow_mem hxA m) hn) (LocalSubalgebras.mul_mem_span (A.pow_mem hxA n) hm)
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
        exact LocalSubalgebras.mul_mem_span c.2 hn }
  by_cases hI : I = ⊤
  · have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := h1
    rw [OneMemClass.coe_one, one_mul] at hn
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, mul_comm]
    exact LocalSubalgebras.mul_mem_span (A.pow_mem hxA d) hn
  · exfalso
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    have hR : localizationAt A M ∈ spec A := ⟨M, hM.isPrime, rfl⟩
    obtain ⟨n, hn⟩ := hx _ hR
    obtain ⟨b, hb, u, m⟩ := (LocalSubalgebras.mem_span_iff_of_isLocalizationOf (LocalSubalgebras.isLocalizationOf_localizationAt hM.isPrime)).1 hn
    exact (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hM.isPrime ⟨b, hb⟩).1 (hIM (show (⟨b, hb⟩ : A) ∈ I from ⟨n, m⟩)) u

theorem exists_pow_mem_ideal_of_forall_pow_mem_span {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) (x : K)
    (hx : ∀ R ∈ W, x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ span R (J R)) : ∃ n : ℕ, ∀ R ∈ W, x ^ n ∈ J R := by
  classical
  obtain ⟨⟨s, hfin, -, hch, rfl⟩, -⟩ := hW
  have step : ∀ A ∈ s, ∃ n : ℕ, ∀ m, n ≤ m → ∀ R ∈ spec A, x ^ m ∈ J R := by
    intro A hA
    have hsub : spec A ⊆ ⋃ A ∈ s, spec A := fun R hR => Set.mem_iUnion₂.2 ⟨A, hA, hR⟩
    obtain ⟨S, -, -, -, hS⟩ := hJ A (hch A hA) hsub
    obtain ⟨n, hn⟩ := exists_pow_mem_span_of_forall_mem_spec (S := S) (LocalSubalgebras.mem_iff_forall_mem_spec.2 fun R hR => (hx R (hsub hR)).1) (fun R hR => by
      obtain ⟨n, hn⟩ := (hx R (hsub hR)).2
      rw [hS R hR] at hn
      refine ⟨n, ?_⟩
      unfold span at hn ⊢
      rwa [Submodule.span_eq] at hn)
    refine ⟨n, fun m hm R hR => ?_⟩
    rw [hS R hR]
    exact LocalSubalgebras.mem_span_of_le (LocalSubalgebras.le_of_mem_spec hR) (hn m hm)
  choose! N hN using step
  refine ⟨hfin.toFinset.sup N, fun R hR => ?_⟩
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hN A hA _ (Finset.le_sup (hfin.mem_toFinset.2 hA)) R hRA
end

theorem frame_boundaryIdeal_eq_uniformizer {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) :
    ∀ R ∈ F.X, F.π R = groundConstantIdealOnBase g K R := by
  intro R hR
  rw [F.const R hR]
  unfold groundConstantIdealOnBase
  have hv : g.vE F.ϖ = g.vE g.π := NNReal.coe_injective (F.nrm.trans g.nrm.symm)
  have hπne : g.π ≠ 0 := g.π_ne
  have hπ0 : g.vE g.π ≠ 0 := (Valuation.ne_zero_iff _).2 hπne
  have hϖne : F.ϖ ≠ 0 := by intro h; rw [h, map_zero] at hv; exact hπ0 hv.symm
  set u : g.Eb := F.ϖ / g.π with hu
  have hvu : g.vE u = 1 := by rw [hu, map_div₀, hv, div_self hπ0]
  have hvu' : g.vE u⁻¹ = 1 := by rw [map_inv₀, hvu, inv_one]
  have hu1 : (⟨u, hvu.le⟩ : g.vE.integer) • (algebraMap g.Eb K g.π) = algebraMap g.Eb K F.ϖ := by
    rw [Algebra.smul_def]
    show algebraMap g.Eb K u * algebraMap g.Eb K g.π = _
    rw [← map_mul, hu, div_mul_cancel₀ _ hπne]
  have hu2 : (⟨u⁻¹, hvu'.le⟩ : g.vE.integer) • (algebraMap g.Eb K F.ϖ) = algebraMap g.Eb K g.π := by
    rw [Algebra.smul_def]
    show algebraMap g.Eb K u⁻¹ * algebraMap g.Eb K F.ϖ = _
    rw [← map_mul, hu, inv_div, div_mul_cancel₀ _ hϖne]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, ← hu1]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, ← hu2]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)

theorem isCosupportedIn_groundConstantIdealOnBase_of_isAdmissibleIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j)
    {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hJ : F.IsAdmissibleIdeal F.X J) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn F.X J (groundConstantIdealOnBase g K) := by
  intro R hR x hx
  refine hJ.2.2 R hR (Submodule.subset_span ⟨R, hR, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R, ?_⟩)
  rw [frame_boundaryIdeal_eq_uniformizer F R hR]; exact hx

end Desingularization.SemistableReduction.LevelIdeals

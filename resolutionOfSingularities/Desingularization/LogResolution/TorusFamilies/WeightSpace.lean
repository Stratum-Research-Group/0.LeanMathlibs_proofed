import Desingularization.LogResolution.TorusFamilies.WeightZeroSubalgebra
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

theorem hasPowerWeight_mul_of_hasPowerWeight_zero {l : ℤ} {c x : K'} (hc : HasPowerWeight i μ 0 c) (hx : HasPowerWeight i μ l x) : HasPowerWeight i μ l (c * x) := by
  obtain ⟨g, rfl⟩ := hc
  obtain ⟨g', rfl⟩ := hx
  exact ⟨g * g', by rw [map_mul, zpow_zero]; ring⟩

variable (i μ) in
def weightSpace (R' : Subalgebra k K') (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' where
  carrier := {f | f ∈ R' ∧ HasPowerWeight i μ l f}
  add_mem' := fun ha hb => ⟨R'.add_mem ha.1 hb.1, hasPowerWeight_add i ha.2 hb.2⟩
  zero_mem' := ⟨R'.zero_mem, hasPowerWeight_zero i l⟩
  smul_mem' := fun c x hx => by
    rw [Subalgebra.smul_def]
    exact ⟨R'.mul_mem (weightZeroSubalgebra_le R' c.2) hx.1, hasPowerWeight_mul_of_hasPowerWeight_zero ((mem_weightZeroSubalgebra_iff (μ := μ)).1 c.2).2 hx.2⟩

theorem exists_isUnitIn_hasPowerWeight_generator (hμ : μ ≠ 0) (R' : Subalgebra k K') : ∃ (lam : ℤ) (ν : K'), Desingularization.LogRegularModels.IsUnitIn R' ν ∧ HasPowerWeight i μ lam ν ∧
    ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam := by
  let L : AddSubgroup ℤ :=
    { carrier := {w | ∃ a, Desingularization.LogRegularModels.IsUnitIn R' a ∧ HasPowerWeight i μ w a}
      zero_mem' := ⟨1, isUnitIn_one R', hasPowerWeight_one i⟩
      add_mem' := fun ⟨a, ha, hwa⟩ ⟨b, hb, hwb⟩ => ⟨a * b, isUnitIn_mul ha hb, hasPowerWeight_mul i hμ hwa hwb⟩
      neg_mem' := fun ⟨a, ha, hwa⟩ => ⟨a⁻¹, isUnitIn_inv ha, hasPowerWeight_inv i hwa⟩ }
  obtain ⟨lam, hL⟩ := L.isAddCyclic.exists_zsmul_surjective
  obtain ⟨ν, hν, hνw⟩ := lam.property
  refine ⟨lam, ν, hν, hνw, fun a w ha hw => ?_⟩
  obtain ⟨n, hn⟩ := hL ⟨w, a, ha, hw⟩
  exact ⟨n, (congrArg (fun z : L => (z : ℤ)) hn).symm⟩

theorem exists_eq_mul_zpow_of_isUnitIn {R' : Subalgebra k K'} {lam : ℤ} {ν : K'} (hμ : μ ≠ 0) (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hνw : HasPowerWeight i μ lam ν)
    (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam) {a : K'} {w : ℤ} (ha : Desingularization.LogRegularModels.IsUnitIn R' a)
    (hw : HasPowerWeight i μ w a) : ∃ n : ℤ, w = n * lam ∧ a * ν ^ (-n) ∈ weightZeroSubalgebra i R' ∧ a = a * ν ^ (-n) * ν ^ n := by
  obtain ⟨n, rfl⟩ := hL a w ha hw
  refine ⟨n, rfl, (mem_weightZeroSubalgebra_iff (μ := μ)).2 ⟨R'.mul_mem ha.1 (LaurentEvaluation.zpow_mem_of_isUnitIn hν _), ?_⟩, ?_⟩
  · have h := hasPowerWeight_mul i hμ hw (hasPowerWeight_zpow i hμ hνw (-n))
    convert h using 1
    ring
  · rw [mul_assoc, ← zpow_add₀ hν.2.1, neg_add_cancel, zpow_zero, mul_one]

theorem weightSpace_fg (hb : LocalizationAxioms k) (hG : GradingProperties k) (hGL : GradedLocalChart k) (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {M : ℕ} (hM : 0 < M) (hE : Desingularization.LogRegularModels.IsAffineChart E)
    (hinv : IsPowerInvariant i μ E) {c : K} (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) (l : ℤ) :
    (weightSpace i μ R' l).FG := by
  classical
  obtain ⟨-, hcl2, -, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  obtain ⟨S, hSf, hSE, hSw, hSspan⟩ := hcl2 l
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  refine ⟨hSf.toFinset, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro s hs
    rw [Set.Finite.coe_toFinset] at hs
    exact ⟨hle (hSE hs), hSw s hs⟩
  · intro f hf
    have h1 : f ∈ Desingularization.LogRegularModels.spanIn R' S := by
      rw [← hSspan R' hR]
      exact subset_spanIn _ _ hf
    have h2 := mem_span_weightZeroSubalgebra_of_mem_spanIn hb hG ht htop hinv hR (fun s hs => ⟨l, hSw s hs⟩) hf.2 h1
    rw [Set.Finite.coe_toFinset]
    refine Submodule.span_le.2 ?_ h2
    rintro z ⟨s, hs, a, ha, hah, hz, rfl⟩
    by_cases h0 : a * s = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · have hw0 : HasPowerWeight i μ (l - l) a :=
        hasPowerWeight_of_mul i ht (by rwa [mul_comm]) (hSw s hs) (by rwa [mul_comm]) hah
      rw [sub_self] at hw0
      have haA : a ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra_iff (μ := μ)).2 ⟨ha, hw0⟩
      have hm := Submodule.smul_mem (Submodule.span (weightZeroSubalgebra i R') S) (⟨a, haA⟩ : weightZeroSubalgebra i R')
        (Submodule.subset_span hs)
      rwa [Subalgebra.smul_def] at hm

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

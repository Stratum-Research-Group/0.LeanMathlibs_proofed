import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorModelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorCenter
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem span_singleton_pow {R : Subalgebra k K} (T : K) (r : ℕ) :
    (Submodule.span R {T}) ^ r = Submodule.span R {T ^ r} := by
  induction r with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem spanIn_mul_set_eq_span_mul {R : Subalgebra k K} (I J : Set K) :
    spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} =
      ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  congr 2
  ext f
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {Nn Dd : IdealSheaf k K}

theorem pullToExtension_eq_spanIn_image_of_dominates (hv : VarietyProperties k) {R : Subalgebra k K'} (hl : IsLocalSubalgebra R) {Rx : Subalgebra k K} (hRx : Rx ∈ F.X)
    (hdx : Dominates (comapBase (K := K) R) Rx) (J : IdealSheaf k K) :
    pullToExtension F.X J R = spanIn R (algebraMap K K' '' J Rx) := by
  have hset : {f | ∃ R₀ ∈ F.X, Dominates (comapBase (K := K) R) R₀ ∧ f ∈ J R₀} = J Rx := by
    ext f
    constructor
    · rintro ⟨R₀, hR₀, hd, hf⟩
      rwa [hv.dom_eq F.var hR₀ hRx (CubeExtension.isLocalSubalgebra_comapBase hl) hd hdx] at hf
    · intro hf
      exact ⟨Rx, hRx, hdx, hf⟩
  unfold pullToExtension
  rw [hset]

theorem algebraMap_mem_of_mem_spanIn {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hle : R₀ ≤ comapBase (K := K) R) {S : Set K}
    {P : Set K'} (hP : spanIn R P = P) (h : ∀ x ∈ S, algebraMap K K' x ∈ P) :
    ∀ x ∈ spanIn R₀ S, algebraMap K K' x ∈ P := by
  intro x hx
  have := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hle hx
  rw [← hP]
  exact spanIn_subset_of_subset_spanIn (by rintro _ ⟨y, hy, rfl⟩; exact subset_spanIn (h y hy)) this

theorem spanIn_spanIn_singleton {R : Subalgebra k K'} (a : K') : spanIn R (spanIn R {a}) = spanIn R {a} :=
  spanIn_spanIn_of_le le_rfl _

theorem spanIn_image_torsorIdeals_eq_singleton (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) {c₀ r : ℕ} {T : K'} {R R₁ : Subalgebra k K'}
    (hl : IsLocalSubalgebra R) (hR₁ : R₁ ∈ cube F.X F.π c₀ T) (hdR : Dominates R R₁)
    {Rx : Subalgebra k K} (hRx : Rx ∈ F.X) (hdx₁ : Dominates (comapBase (K := K) R₁) Rx)
    {m₁ m₂ : K} (h₁ : pullToExtension F.X Nn R = spanIn R {algebraMap K K' m₁})
    (h₂ : pullToExtension F.X Dd R = spanIn R {algebraMap K K' m₂})
    (hu : IsUnitIn R (algebraMap K K' (m₂ / m₁) * T ^ r)) :
    spanIn R (algebraMap K K' '' torsorNumeratorIdeal F Nn Dd (r * c₀) Rx) = spanIn R {algebraMap K K' m₁} ∧
    spanIn R (algebraMap K K' '' torsorDenominatorIdeal Nn Dd Rx) = spanIn R {algebraMap K K' m₂} ∧
    Dominates (comapBase (K := K) R) Rx := by
  have hdx : Dominates (comapBase (K := K) R) Rx := dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hdR) hdx₁
  have hle : Rx ≤ comapBase (K := K) R := hdx.1
  have hl₁ : IsLocalSubalgebra R₁ := by
    obtain ⟨⟨_, _, _, _, _, A, _, hA, _⟩, _⟩ := hR₁
    exact (hb.spec_iff.1 hA).1
  have hm₁ : m₁ ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, div_zero, map_zero, zero_mul]
  have hm₂ : m₂ ≠ 0 := by
    intro h
    apply hu.2.1
    rw [h, zero_div, map_zero, zero_mul]
  have hm₁' : algebraMap K K' m₁ ≠ 0 := (map_ne_zero _).2 hm₁
  have hm₂' : algebraMap K K' m₂ ≠ 0 := (map_ne_zero _).2 hm₂
  have hTR : T ∈ R := hdR.1 (TranscendentalExtension.mem_of_mem_cube hb hR₁)
  have hcube : ∀ x ∈ idealPow F.π c₀ Rx, algebraMap K K' x ∈ Submodule.span R {T} := by
    intro x hx
    have h1 : algebraMap K K' x ∈ pullToExtension F.X (idealPow F.π c₀) R₁ := by
      rw [pullToExtension_eq_spanIn_image_of_dominates hv hl₁ hRx hdx₁]
      exact subset_spanIn ⟨x, hx, rfl⟩
    exact spanIn_mono_subalgebra hdR.1 _ (hR₁.2 h1)
  have hpow : ∀ x ∈ idealPow F.π (r * c₀) Rx, algebraMap K K' x ∈ spanIn R {T ^ r} := by
    intro x hx
    rw [mul_comm] at hx
    have := algebraMap_mem_pow_of_mem_idealPow_mul hle hcube r x hx
    rw [span_singleton_pow] at this
    exact this
  have hN : ∀ x ∈ Nn Rx, algebraMap K K' x ∈ spanIn R {algebraMap K K' m₁} := by
    intro x hx
    rw [← h₁, pullToExtension_eq_spanIn_image_of_dominates hv hl hRx hdx]
    exact subset_spanIn ⟨x, hx, rfl⟩
  have hD : ∀ x ∈ Dd Rx, algebraMap K K' x ∈ spanIn R {algebraMap K K' m₂} := by
    intro x hx
    rw [← h₂, pullToExtension_eq_spanIn_image_of_dominates hv hl hRx hdx]
    exact subset_spanIn ⟨x, hx, rfl⟩
  have hm12 : algebraMap K K' (m₁ / m₂) ∈ R := by
    have e : algebraMap K K' (m₁ / m₂) = T ^ r * (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ := by
      have hT0 : T ^ r ≠ 0 := by
        intro h0
        apply hu.2.1
        rw [h0, mul_zero]
      rw [map_div₀, map_div₀]
      field_simp
    rw [e]
    exact R.mul_mem (R.pow_mem hTR _) hu.2.2
  refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_, hdx⟩
  · refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨x, hx, rfl⟩
    refine algebraMap_mem_of_mem_spanIn hle (spanIn_spanIn_singleton _) ?_ x hx
    rintro y (hy | hy)
    · exact hN y hy
    · refine algebraMap_mem_of_mem_spanIn hle (spanIn_spanIn_singleton _) ?_ y hy
      rintro _ ⟨a, ha, b, hb', rfl⟩
      obtain ⟨c, hc, hca⟩ := exists_mul_of_mem_spanIn_singleton (hpow a ha)
      obtain ⟨d, hd, hdb⟩ := exists_mul_of_mem_spanIn_singleton (hD b hb')
      rw [map_mul, hca, hdb]
      have e : c * T ^ r * (d * algebraMap K K' m₂) =
          (c * d * (algebraMap K K' (m₂ / m₁) * T ^ r)) * algebraMap K K' m₁ := by
        rw [map_div₀]
        field_simp
      rw [e]
      exact mem_spanIn_singleton.2 ⟨⟨_, R.mul_mem (R.mul_mem hc hd) hu.1⟩, rfl⟩
  · refine spanIn_subset_of_subset_spanIn ?_
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have : algebraMap K K' m₁ ∈ spanIn R (algebraMap K K' '' Nn Rx) := by
      rw [← pullToExtension_eq_spanIn_image_of_dominates hv hl hRx hdx, h₁]
      exact subset_spanIn rfl
    exact spanIn_mono (Set.image_mono (fun z hz => subset_spanIn (Or.inl hz))) this
  · refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨x, hx, rfl⟩
    refine algebraMap_mem_of_mem_spanIn hle (spanIn_spanIn_singleton _) ?_ x hx
    rintro y (hy | hy)
    · obtain ⟨c, hc, hcy⟩ := exists_mul_of_mem_spanIn_singleton (hN y hy)
      rw [hcy]
      have e : c * algebraMap K K' m₁ = (c * algebraMap K K' (m₁ / m₂)) * algebraMap K K' m₂ := by
        rw [map_div₀]
        field_simp
      rw [e]
      exact mem_spanIn_singleton.2 ⟨⟨_, R.mul_mem hc hm12⟩, rfl⟩
    · exact hD y hy
  · refine spanIn_subset_of_subset_spanIn ?_
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have : algebraMap K K' m₂ ∈ spanIn R (algebraMap K K' '' Dd Rx) := by
      rw [← pullToExtension_eq_spanIn_image_of_dominates hv hl hRx hdx, h₂]
      exact subset_spanIn rfl
    exact spanIn_mono (Set.image_mono (fun z hz => subset_spanIn (Or.inr hz))) this
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal

import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricAdicChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u

section
variable {r : ℕ}

def monoidAdjoinDifferences (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (q₀ : Fin r → ℤ) : AddSubmonoid (Fin r → ℤ) :=
  AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun q => q - q₀) '' Γ)

theorem exists_eq_sub_nsmul_of_mem_monoidAdjoinDifferences {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {q₀ : Fin r → ℤ} (hΓ : Γ ⊆ Q) :
    ∀ x ∈ monoidAdjoinDifferences Q Γ q₀, ∃ b ∈ Q, ∃ m : ℕ, x = b - m • q₀ := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · exact ⟨x, hx, 0, by simp⟩
    · exact ⟨q, hΓ hq, 1, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b₁, h₁, m₁, rfl⟩ := hx
    obtain ⟨b₂, h₂, m₂, rfl⟩ := hy
    exact ⟨b₁ + b₂, Q.add_mem h₁ h₂, m₁ + m₂, by rw [add_smul]; abel⟩

theorem le_monoidAdjoinDifferences (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (q₀ : Fin r → ℤ) : Q ≤ monoidAdjoinDifferences Q Γ q₀ :=
  fun x hx => AddSubmonoid.subset_closure (Or.inl hx)

theorem sub_mem_monoidAdjoinDifferences (Q : AddSubmonoid (Fin r → ℤ)) {Γ : Set (Fin r → ℤ)} (q₀ : Fin r → ℤ) {q : Fin r → ℤ}
    (hq : q ∈ Γ) : q - q₀ ∈ monoidAdjoinDifferences Q Γ q₀ :=
  AddSubmonoid.subset_closure (Or.inr ⟨q, hq, rfl⟩)

theorem exists_eq_add_zsmul_of_mem_saturation_monoidAdjoinDifferences {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) {Γ : Set (Fin r → ℤ)} {q₀ α : Fin r → ℤ}
    (hΓ : Γ ⊆ Q) (hα : α ∈ Q) (hq₀ : q₀ ∈ Q) :
    ∀ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀ := by
  intro a ha
  obtain ⟨n, hn, hna⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 ha
  obtain ⟨b, hb, m, hbm⟩ := exists_eq_sub_nsmul_of_mem_monoidAdjoinDifferences hΓ _ hna
  have hγ : α + q₀ ∈ Q := Q.add_mem hα hq₀
  have hkey : n • (a + m • (α + q₀)) = b + m • α + ((n - 1) * m) • (α + q₀) := by
    have e : n • a = b - m • q₀ := hbm
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [smul_add, e]
    simp only [Nat.add_sub_cancel, add_smul, one_smul, mul_smul, smul_add]
    rw [smul_comm n' m]
    abel
  have hmem : a + m • (α + q₀) ∈ Q := hQ.2.1 _ n hn (by
    rw [hkey]; exact Q.add_mem (Q.add_mem hb (Q.nsmul_mem hα m)) (Q.nsmul_mem hγ _))
  refine ⟨a + m • (α + q₀), hmem, -(m : ℤ), -(m : ℤ), ?_⟩
  simp only [neg_smul, natCast_zsmul, smul_add]
  abel

theorem exists_neg_eq_add_zsmul_of_nsmul_sub_mem {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {q₀ α q₁ : Fin r → ℤ} (hq₁ : q₁ ∈ Γ)
    {N : ℕ} (hN : N • α - q₁ ∈ Q) : ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), ∃ s : ℤ, -q₀ = a + s • α := by
  refine ⟨(q₁ - q₀) + (N • α - q₁), Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ((monoidAdjoinDifferences Q Γ q₀).add_mem (sub_mem_monoidAdjoinDifferences Q q₀ hq₁)
    (le_monoidAdjoinDifferences Q Γ q₀ hN)), -(N : ℤ), ?_⟩
  simp only [neg_smul, natCast_zsmul]
  abel

theorem isToric_saturation_monoidAdjoinDifferences {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) {Γ : Set (Fin r → ℤ)} (hΓf : Γ.Finite)
    (q₀ : Fin r → ℤ) : IsToric (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀)) :=
  ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation _ (fg_closure_union_of_finite hQ.1 (hΓf.image _)), Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _,
    closure_eq_top_of_le hQ.2.2 ((le_monoidAdjoinDifferences Q Γ q₀).trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _))⟩

theorem le_saturation_monoidAdjoinDifferences (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (q₀ : Fin r → ℤ) :
    Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀) := (le_monoidAdjoinDifferences Q Γ q₀).trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_mem_adjoin_of_mem_monoidAdjoinDifferences {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) {Γ : Set (Fin r → ℤ)} (hΓ : Γ ⊆ Q) (q₀ : Fin r → ℤ) :
    ∀ x ∈ monoidAdjoinDifferences Q Γ q₀, unitMonomial e x ∈ Algebra.adjoin k ((A : Set K) ∪ (fun f => f / unitMonomial e q₀) '' ((unitMonomial e) '' Γ)) := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (hQA x hx))
    · refine Algebra.subset_adjoin (Or.inr ⟨unitMonomial e q, ⟨q, hq, rfl⟩, ?_⟩)
      show unitMonomial e q / unitMonomial e q₀ = unitMonomial e (q - q₀)
      rw [unitMonomial_sub]
  | zero => rw [unitMonomial_zero]; exact Subalgebra.one_mem _
  | add x y _ _ hx hy => rw [unitMonomial_add]; exact Subalgebra.mul_mem _ hx hy

theorem normalizedBlowupChart_unitMonomial_eq_adjoin {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) {Γ : Set (Fin r → ℤ)} (hΓ : Γ ⊆ Q) (q₀ : Fin r → ℤ)
    (hnorm : normalization (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), f = unitMonomial e q})) =
      Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), f = unitMonomial e q})) :
    normalizedBlowupChart A ((unitMonomial e) '' Γ) (unitMonomial e q₀) =
      Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), f = unitMonomial e q}) := by
  set A' := Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q Γ q₀), f = unitMonomial e q})
  set B := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / unitMonomial e q₀) '' ((unitMonomial e) '' Γ))
  have hBA' : B ≤ A' := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · refine Algebra.subset_adjoin (Or.inr ⟨q - q₀, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (sub_mem_monoidAdjoinDifferences Q q₀ hq), ?_⟩)
      rw [unitMonomial_sub]
  apply le_antisymm
  · unfold normalizedBlowupChart
    rw [← hnorm]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.normalization_mono hBA'
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.le_normalization B (Algebra.subset_adjoin (Or.inl hx))
    · obtain ⟨n, hn, hna⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 ha
      have hpow : unitMonomial e a ^ n ∈ B := by
        rw [← unitMonomial_nsmul]; exact unitMonomial_mem_adjoin_of_mem_monoidAdjoinDifferences hQA hΓ q₀ _ hna
      have hint : IsIntegral B (unitMonomial e a) := by
        refine IsIntegral.of_pow hn ?_
        exact (isIntegral_algebraMap : IsIntegral B (algebraMap B K ⟨_, hpow⟩))
      exact Algebra.subset_adjoin hint

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences

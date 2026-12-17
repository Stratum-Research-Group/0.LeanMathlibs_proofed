import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ZariskiChartAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupChartBounds
section
section
open IsLocalRing
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_subset_of_subset {R : Subalgebra kb Kb} {S T : Set Kb} (h : S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_spanIn_of_subset h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_spanIn_of_mem {R : Subalgebra kb Kb} {S : Set Kb} {x : Kb} (hx : x ∈ S) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S :=
  Submodule.subset_span hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_away_self (A : Subalgebra kb Kb) (F : Kb) (hF : F ∈ A) : F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A F :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A F hF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.inv_mem_away (A : Subalgebra kb Kb) (F : Kb) : F⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A F :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away A F

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isUnitIn_pow {R : Subalgebra kb Kb} {x : Kb} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x ^ n) := by
  refine ⟨pow_mem hx.1 n, pow_ne_zero n hx.2.1, ?_⟩
  rw [← inv_pow]
  exact pow_mem hx.2.2 n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.le_normalization (B : Subalgebra kb Kb) : B ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := Kb) (x := ⟨x, hx⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.div_mem_normalizedBlowupChart (A : Subalgebra kb Kb) {S : Set Kb} (s : Kb) {f : Kb} (hf : f ∈ S) :
    f / s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A S s :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_eq_spanIn_singleton_of_div_mem {Af : Subalgebra kb Kb} {T : Set Kb} {f₀ : Kb} (hf₀ : f₀ ∈ T) (h0 : f₀ ≠ 0)
    (hdiv : ∀ f ∈ T, f / f₀ ∈ Af) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Af T = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Af {f₀} := by
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_subset_of_subset
    intro f hf
    have e : f = (⟨f / f₀, hdiv f hf⟩ : Af) • f₀ := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_subset_of_subset
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_spanIn_of_mem hf₀

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_singleton_eq_of_eq_unit_mul {Af : Subalgebra kb Kb} {w X f₀ : Kb} (hw : w ∈ Af) (hwi : w⁻¹ ∈ Af) (hw0 : w ≠ 0)
    (hf : f₀ = w * X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Af {f₀} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn Af {X} := by
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_subset_of_subset
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have e : f₀ = (⟨w, hw⟩ : Af) • X := by
      rw [Subalgebra.smul_def, smul_eq_mul, hf]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.spanIn_subset_of_subset
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have e : X = (⟨w⁻¹, hwi⟩ : Af) • f₀ := by
      rw [Subalgebra.smul_def, smul_eq_mul, hf]
      field_simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isUnitIn_away (A : Subalgebra kb Kb) {F : Kb} (hF : F ∈ A) (h0 : F ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A F) F :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_away_self A F hF, h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.inv_mem_away A F⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_form_of_mem_away (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) {R : Subalgebra kb Kb} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) {T : Finset Kb}
    (hT : ∀ f ∈ T, f ∈ R)
    {f₀ : Kb} (hf₀ : f₀ ∈ T) (h00 : f₀ ≠ 0) {A'' : Subalgebra kb Kb} {F : Kb}
    (hFN : F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart R (T : Set Kb) f₀)
    (hNA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart R (T : Set Kb) f₀ ≤ A'') (h0 : F ≠ 0) (hAN : A'' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart R (T : Set Kb) f₀) F)
    (x : Kb) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' F) :
    ∃ (m : ℕ) (u a a₁ : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A'' F) u ∧ a ∈ R ∧ a₁ ∈ R ∧
      a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R (T : Set Kb) ^ m : Submodule R Kb) : Set Kb) ∧
      a₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R (T : Set Kb) ^ m : Submodule R Kb) : Set Kb) ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * x = a := by
  have hFA := hNA hFN
  obtain ⟨n, hn⟩ := (hB.mem_away hFA h0).1 hx
  obtain ⟨n', hn'⟩ := (hB.mem_away hFN h0).1 (hAN hn)
  set k := n' + n
  have hy : F ^ k * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart R (T : Set Kb) f₀ := by
    have e : F ^ k * x = F ^ n' * (F ^ n * x) := by rw [pow_add]; ring
    rw [e]
    exact hn'
  obtain ⟨M1, hM1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_mul_pow_mem_of_mem_normalizedBlowupChart hB hR hT hf₀ h00 hy
  obtain ⟨M2, hM2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_mul_pow_mem_of_mem_normalizedBlowupChart hB hR hT hf₀ h00 (pow_mem hFN k)
  set M := max M1 M2
  obtain ⟨ha, hai⟩ := hM1 M (le_max_left _ _)
  obtain ⟨ha₁, ha₁i⟩ := hM2 M (le_max_right _ _)
  refine ⟨M, F ^ k, F ^ k * x * f₀ ^ M, F ^ k * f₀ ^ M, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isUnitIn_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isUnitIn_away A'' hFA h0) k, ha, ha₁,
    hai, ha₁i, by ring, by ring⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal {S'' : Type u} [CommRing S''] {A'' Rb : Subalgebra kb Kb} [IsLocalRing Rb] (σ'' : S'' →+* A'')
    (hAR : A'' ≤ Rb) : Ideal S'' :=
  Ideal.comap ((Subalgebra.inclusion hAR).toRingHom.comp σ'') (maximalIdeal Rb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff {S'' : Type u} [CommRing S''] {A'' Rb : Subalgebra kb Kb} [IsLocalRing Rb] (σ'' : S'' →+* A'')
    (hAR : A'' ≤ Rb) (s : S'') :
    s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal σ'' hAR ↔ (⟨((σ'' s : A'') : Kb), hAR (σ'' s).2⟩ : Rb) ∈ maximalIdeal Rb :=
  Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal_isPrime {S'' : Type u} [CommRing S''] {A'' Rb : Subalgebra kb Kb} [IsLocalRing Rb] (σ'' : S'' →+* A'')
    (hAR : A'' ≤ Rb) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal σ'' hAR).IsPrime :=
  Ideal.comap_isPrime _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_nonUnitsIn_iff_comapMaximalIdeal (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) {S'' : Type u} [CommRing S''] {A'' Rb : Subalgebra kb Kb} [IsLocalRing Rb]
    (σ'' : S'' →+* A'') (hσ : Function.Surjective σ'') (hAR : A'' ≤ Rb) :
    ∀ a : A'', (a : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal σ'' hAR, σ'' s = a := by
  intro a
  have key : ∀ s : S'', s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.comapMaximalIdeal σ'' hAR ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((σ'' s : A'') : Kb) := by
    intro s
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.mem_comapMaximalIdeal_iff, mem_maximalIdeal, mem_nonunits_iff, hB.isU_iff (⟨_, hAR (σ'' s).2⟩ : Rb)]
  constructor
  · intro ha
    obtain ⟨s, rfl⟩ := hσ a
    exact ⟨s, (key s).2 ha.2, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hAR (σ'' s).2, (key s).1 hs⟩

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupChartBounds

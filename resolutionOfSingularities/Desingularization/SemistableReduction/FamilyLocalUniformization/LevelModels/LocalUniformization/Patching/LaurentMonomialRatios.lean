import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.Patching.LogCoordinatesOfMonomialAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ModelRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem monomialTerm_ne_zero {r : ℕ} (e : Fin r → Kˣ) {q : k × (Fin r → ℤ)} (h : q.1 ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ≠ 0 :=
  mul_ne_zero ((map_ne_zero (algebraMap k K)).2 h) (Units.ne_zero _)

theorem monomialTerm_div {r : ℕ} (e : Fin r → Kˣ) (p q : k × (Fin r → ℤ)) (hq : q.1 ≠ 0) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (p.1 / q.1, p.2 - q.2) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mul e (p.1 / q.1, p.2 - q.2) q
  dsimp only at h
  rw [div_mul_cancel₀ _ hq, sub_add_cancel] at h
  rw [eq_div_iff (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hq)]
  exact h.symm

theorem exists_adjoin_ratios_eq_adjoin_monomialTerm {R : Subalgebra vk.integer K} {r : ℕ} (e : Fin r → Kˣ) (Mo : Set K)
    (hM : ∀ m ∈ Mo, ∃ q : k × (Fin r → ℤ), q.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)) {E : Set K} (hEf : E.Finite)
    (hE : ∀ x ∈ E, ∃ a ∈ Mo, ∃ b ∈ Mo, x = a / b) :
    ∃ D : Set (k × (Fin r → ℤ)), D.Finite ∧ (∀ d ∈ D, d.1 ≠ 0) ∧
      Algebra.adjoin vk.integer ((R : Set K) ∪ E) = Algebra.adjoin vk.integer ((R : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e '' D) := by
  have h : ∀ x ∈ E, ∃ d : k × (Fin r → ℤ), ∃ v : K, d.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R v ∧ x = v * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e d := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hE x hx
    obtain ⟨α, hα0, hα⟩ := hM a ha
    obtain ⟨β, hβ0, hβ⟩ := hM b hb
    refine ⟨(α.1 / β.1, α.2 - β.2), (a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e α) / (b / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e β), div_ne_zero hα0 hβ0, ?_, ?_⟩
    · have := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_mul hα (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_inv hβ); rwa [← div_eq_mul_inv] at this
    · have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hα0
      have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hβ0
      have h3 : b ≠ 0 := by
        intro h0; apply hβ.2.1; rw [h0, zero_div]
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_div e α β hβ0]; field_simp
  choose! dsel v hv using h
  refine ⟨dsel '' E, hEf.image _, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (hv x hx).1
  · refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rw [(hv x hx).2.2]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (hv x hx).2.1.1))
        (Algebra.subset_adjoin (Or.inr ⟨dsel x, ⟨x, hx, rfl⟩, rfl⟩))
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have hu := (hv y hy).2.1
      have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (dsel y) = y * (v y)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hu.2.1, mul_comm]; exact (hv y hy).2.2.symm
      rw [this]
      exact mul_mem (Algebra.subset_adjoin (Or.inr hy)) (Algebra.subset_adjoin (Or.inl hu.2.2))

section
variable (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk)
include L

theorem isOpenSubspace_self {j} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk K j) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => L.var.pt F.var hR⟩

theorem pullback_boundaryIdeal_subset_and_span_of_dominates {j} {F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk K j} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {R S : Subalgebra vk.integer K}
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X s) (lS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S) (hSR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R ⊆ R ∧ (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π S) ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R) := by
  have hX := F.var
  have ptR := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (F.π R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (F.π R0) := L.idls.pull_at hX hR0 lS (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.dominates_trans hSR dRR0)
  have h0 : F.π R0 ⊆ R0 := (L.idls.at_pt (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.isOpenSubspace_self L F) F.idl hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf; rw [e1] at hf; rw [e2]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.span_subset_of_le hSR.1 _ hf
  · rw [e2]; exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators.subset_span R _ hy) hx

theorem isPointOfLogBlowup_trans {j} {F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary vk K j} {s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {R S T : Subalgebra vk.integer K} (hs : F.IsAdmissibleIdeal F.X s)
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup F.X s) (hg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R) (h1 : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R S)
    (h2 : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) S T) : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R T := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isPoint_of_mem_normalizedBlowup L F.var hs.1 hR
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := h1
  obtain ⟨dTS, E', hE'f, hE'm, hTE'⟩ := h2
  have lS := (hB.spec_iff.1 hSE).1
  obtain ⟨hπR, hπRS, hπSR⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.pullback_boundaryIdeal_subset_and_span_of_dominates L hs hR lS dSR
  have hCut : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk := L.cut
  obtain ⟨D, hDf, hD0, hD⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_adjoin_ratios_eq_adjoin_monomialTerm C.e (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R)
    (fun m hm => let ⟨q, _, h0, h⟩ := L.monoForm K _ R ptR C m hm; ⟨q, h0, h⟩) hEf hEm
  rw [hD] at hSE
  obtain ⟨ptS, C', φ, hφs, hφu, -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_logCoordinates_of_mem_spec_adjoin_monomialTerm hB hCut L.goodChart L.chartGood L.chartSat ptR dSR hπR hπRS hπSR C D hDf hD0 hSE
  have hMS : ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) S, ∃ q : k × (Fin C.r → ℤ), q.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e q) := by
    intro m hm
    obtain ⟨b, -, hb0, hb⟩ := L.monoForm K _ S ptS C' m hm
    obtain ⟨a, ha⟩ := hφs b.2
    obtain ⟨c, hc0, hcu⟩ := hφu a
    refine ⟨(b.1 / c, a), div_ne_zero hb0 hc0, ?_⟩
    have h := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_mul hb (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_inv hcu)
    have e : m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e b * (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial C.e a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e (c, φ a))⁻¹ = m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (b.1 / c, a) := by
      rw [ha]
      show m / (algebraMap k K b.1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial C'.e b.2) * (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial C.e a / (algebraMap k K c * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial C'.e b.2))⁻¹ =
        m / (algebraMap k K (b.1 / c) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial C.e a)
      have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.laurentMonomial_ne_zero C'.e b.2
      have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.laurentMonomial_ne_zero C.e a
      have h3 : algebraMap k K b.1 ≠ 0 := (map_ne_zero (algebraMap k K)).2 hb0
      have h4 : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).2 hc0
      rw [map_div₀]; field_simp
    rwa [e] at h
  obtain ⟨D', hD'f, hD'0, hD'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_adjoin_ratios_eq_adjoin_monomialTerm C.e _ hMS hE'f hE'm
  rw [hD'] at hTE'
  have hl1 := (hB.spec_iff.1 hSE).2
  have hl2 := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_normalize hB L.icl (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_adjoin_union hl1 (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D'))
  have heq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer
      ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D)) : Set K) ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D')) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D'))) := by
    apply le_antisymm
    · refine Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normalize_le hB (Algebra.adjoin_le ?_) (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normal_normalize hB _)
      rintro z (hz | hz)
      · exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normalize_mono hB (Algebra.adjoin_mono
          (Set.union_subset_union_right _ Set.subset_union_left)) hz
      · exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inr (Or.inr hz)))
    · refine Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normalize_mono hB (Algebra.adjoin_le ?_)
      rintro z (hz | hz | hz)
      · exact Algebra.subset_adjoin (Or.inl (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inl hz))))
      · exact Algebra.subset_adjoin (Or.inl (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inr hz))))
      · exact Algebra.subset_adjoin (Or.inr hz)
  rw [heq] at hl2
  obtain ⟨lT, hl3⟩ := hB.spec_iff.1 hTE'
  have hT := hB.spec_iff.2 ⟨lT, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_trans hl2 hl3⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.dominates_trans dTS dSR, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D ∪ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e '' D', (hDf.image _).union (hD'f.image _), ?_, hT⟩
  have key : ∀ d : k × (Fin C.r → ℤ), d.1 ≠ 0 →
      ∃ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R, ∃ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F.X F.π) R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e d = a / b := by
    intro d hd0
    obtain ⟨c, hc0, hc1, hcq⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) C.t d
    have m1 := (L.monomialsMemMono K _ R ptR hπR C (c * d.1, d.2) hcq (mul_ne_zero hc0 hd0)).1
    have m2 := (L.monomialsMemMono K _ R ptR hπR C (c, 0) (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc1) hc0).1
    refine ⟨_, m1, _, m2, ?_⟩
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_div C.e (c * d.1, d.2) (c, 0) hc0]
    dsimp only
    rw [mul_div_cancel_left₀ _ hc0, sub_zero]
  rintro x (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
  · exact key d (hD0 d hd)
  · exact key d (hD'0 d hd)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints

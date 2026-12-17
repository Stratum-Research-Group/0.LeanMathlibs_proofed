import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.NormalizedBlowupMembership
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_one (S : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_mul_right {S : Subalgebra k K} {x y : K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S (x * y)) (hx : x ∈ S) (hy : y ∈ S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S y := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hy, hy0, ?_⟩
  have : y⁻¹ = x * (x * y)⁻¹ := by field_simp
  rw [this]; exact mul_mem hx h.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.mem_of_isIntegral_of_mem_spec {A R : Subalgebra k K} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) {x : K}
    (hx : IsIntegral R x) : x ∈ R := by
  obtain ⟨q, hq, rfl⟩ := hR
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt A q
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt A q hq
  haveI : IsScalarTower A (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, hm⟩, hmx⟩ := hx.exists_multiple_integral_of_isLocalization q.primeCompl x
  have h1 : (m : K) * x ∈ A := by
    have := hA.2.2 _ hmx
    rwa [Submonoid.smul_def, Subalgebra.smul_def, smul_eq_mul] at this
  have hm0 : (m : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hm
  have e : x = ((m : K) * x) * (m : K)⁻¹ := by field_simp
  rw [e]
  exact mul_mem (Algebra.subset_adjoin (Or.inl h1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_normalization (B : Subalgebra k K) : B ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (R := B) (x := ⟨x, hx⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.nonunit_of_mem_spanIn {S : Subalgebra k K} [IsLocalRing S] {R : Subalgebra k K} (hRS : R ≤ S) {T : Set K}
    (hT : ∀ t ∈ T, t ∈ S ∧ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S t) : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T, x ∈ S ∧ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S x := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add a b _ _ ha hb =>
    refine ⟨add_mem ha.1 hb.1, fun h => ?_⟩
    have h1 : ¬ IsUnit (⟨a, ha.1⟩ : S) := fun h' => ha.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff _).2 h')
    have h2 : ¬ IsUnit (⟨b, hb.1⟩ : S) := fun h' => hb.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff _).2 h')
    exact IsLocalRing.nonunits_add h1 h2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff ((⟨a, ha.1⟩ : S) + ⟨b, hb.1⟩)).1 h)
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact ⟨mul_mem (hRS r.2) ha.1, fun h => ha.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_mul_right h (hRS r.2) ha.1)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.mem_variety_of_mem_normalizedBlowup {l : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K l) {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {S : Subalgebra k K}
    [IsLocalRing S] (hS : S ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup F.X J) (h1 : (1 : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π S) : S ∈ F.X ∧ (1 : K) ∈ F.π S := by
  obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hSA, hd⟩ := hS
  obtain ⟨f, hfπ, hfu⟩ : ∃ f ∈ F.π R₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S f := by
    by_contra hne
    push Not at hne
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.nonunit_of_mem_spanIn (R := S) le_rfl (T := {f | ∃ R₁ ∈ F.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates S R₁ ∧ f ∈ F.π R₁}) ?_ 1 h1
    · exact this.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_one S)
    · rintro t ⟨R₁, hR₁, hd₁, ht⟩
      have e : R₁ = R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.eq_of_dominates F.var hR₁ hR₀ hd₁ hd
      subst e
      exact ⟨hd₁.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.idealSheaf_subset F.var F.idl hR₁ ht), hne t ht⟩
  have hfR₀ : f ∈ R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.idealSheaf_subset F.var F.idl hR₀ hfπ
  have hfu₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ f := by by_contra h; exact (hd.2 ⟨hfR₀, h⟩).2 hfu
  have hπ1 : (1 : K) ∈ F.π R₀ := by
    obtain ⟨A₀, hA₀c, hR₀A, hA₀X⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_chart F.var hR₀
    obtain ⟨S₀, -, -, -, eS⟩ := F.idl A₀ hA₀c hA₀X
    rw [eS R₀ hR₀A] at hfπ ⊢
    change f ∈ Submodule.span R₀ S₀ at hfπ
    change (1 : K) ∈ Submodule.span R₀ S₀
    have := Submodule.smul_mem (Submodule.span R₀ S₀) (⟨f⁻¹, hfu₀.2.2⟩ : R₀) hfπ
    have e : ((⟨f⁻¹, hfu₀.2.2⟩ : R₀) : K) * f = 1 := inv_mul_cancel₀ hfu₀.2.1
    rwa [Subalgebra.smul_def, smul_eq_mul, e] at this
  have hJsub : J R₀ ⊆ R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.idealSheaf_subset F.var hJ.1 hR₀
  obtain ⟨-, n, hn⟩ := hJ.2.2 R₀ hR₀ (Submodule.subset_span ⟨R₀, hR₀, ⟨le_rfl, subset_rfl⟩, hπ1⟩)
  rw [one_pow] at hn
  obtain ⟨g, hgJ, hgu⟩ : ∃ g ∈ J R₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ g := by
    by_contra hne
    push Not at hne
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.nonunit_of_mem_spanIn (S := S) hd.1 (T := J R₀)
      (fun t ht => ⟨hd.1 (hJsub ht), fun hu => (hd.2 ⟨hJsub ht, hne t ht⟩).2 hu⟩) 1 hn
    exact this.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_one S)
  set B := Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' J R₀) with hB
  have hAS : A ≤ S := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec hSA
  have hgjA : g / j ∈ A := by
    rw [hA]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_normalization B (Algebra.subset_adjoin (Or.inr ⟨g, hgJ, rfl⟩))
  have hgS : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S g := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_mono hd.1 hgu
  have hjR₀ : j ∈ R₀ := hJsub hj
  have hjS : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S j := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S ((g / j) * j) := by rw [div_mul_cancel₀ g hj0]; exact hgS
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_mul_right this (hAS hgjA) (hd.1 hjR₀)
  have hju : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ j := by by_contra h; exact (hd.2 ⟨hjR₀, h⟩).2 hjS
  have hBR : B ≤ R₀ := by
    rw [hB, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · show f / j ∈ R₀
      rw [div_eq_mul_inv]; exact mul_mem (hJsub hf) hju.2.2
  have hAR₀ : A ≤ R₀ := by
    rw [hA]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨A₀, hA₀c, hR₀A, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_chart F.var hR₀
    letI : Algebra B R₀ := (Subalgebra.inclusion hBR).toAlgebra
    haveI : IsScalarTower B R₀ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.mem_of_isIntegral_of_mem_spec hA₀c hR₀A (IsIntegral.tower_top (A := R₀) hx)
  have hSR₀ : S ≤ R₀ := by
    obtain ⟨q, hq, hSq⟩ := hSA
    intro x hx
    rw [hSq] at hx
    obtain ⟨a, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q hq x hx
    have hbS : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S (b : K) := by
      rw [hSq]
      exact ⟨Algebra.subset_adjoin (Or.inl b.2), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q hb⟩
    have hbR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ (b : K) := by by_contra h; exact (hd.2 ⟨hAR₀ b.2, h⟩).2 hbS
    have ex : x = (a : K) * (b : K)⁻¹ := by rw [← e, mul_assoc, mul_inv_cancel₀ hbR.2.1, mul_one]
    rw [ex]; exact mul_mem (hAR₀ a.2) hbR.2.2
  have e : S = R₀ := le_antisymm hSR₀ hd.1
  rw [e]
  exact ⟨hR₀, hπ1⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.NormalizedBlowupMembership

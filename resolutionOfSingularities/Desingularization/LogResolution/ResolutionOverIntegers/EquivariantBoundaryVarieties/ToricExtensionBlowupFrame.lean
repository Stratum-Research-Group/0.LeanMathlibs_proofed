import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem pullToExtension_eq_of_dominates_unique {X : PointSpace k K} {J : IdealSheaf k K} {R' : Subalgebra k K'} {R₁ : Subalgebra k K} {T : Set K}
    (hR₁ : R₁ ∈ X) (hd : Dominates (comapBase R') R₁) (huniq : ∀ R ∈ X, Dominates (comapBase R') R → R = R₁)
    (hJ : J R₁ = spanIn R₁ T) : pullToExtension X J R' = spanIn R' (algebraMap K K' '' T) := by
  have hset : {f | ∃ R ∈ X, Dominates (comapBase R') R ∧ f ∈ J R} = J R₁ := by
    ext f
    constructor
    · rintro ⟨R, hR, hdR, hf⟩
      rw [huniq R hR hdR] at hf
      exact hf
    · intro hf
      exact ⟨R₁, hR₁, hd, hf⟩
  unfold pullToExtension
  rw [hset, hJ]
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R' (algebraMap K K' '' spanIn R₁ T) := hx
    refine (Submodule.span_le.2 ?_) hx'
    rintro _ ⟨y, hy, rfl⟩
    exact algebraMap_mem_spanIn_image (R' := R') (fun a ha => hd.1 ha) hy
  · intro x hx
    have hx' : x ∈ Submodule.span R' (algebraMap K K' '' T) := hx
    exact Submodule.span_mono (Set.image_mono (fun y hy => (Submodule.subset_span hy :
      y ∈ Submodule.span R₁ T))) hx'
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_normalizedBlowupChart (A : Subalgebra k K) (T : Set K) (t : K) : A ≤ normalizedBlowupChart A T t :=
  fun _ ha => le_normalization _ (Algebra.subset_adjoin (Or.inl ha))

theorem pullback_eq_spanIn_of_mem_normalizedBlowupChart (hB : ChartAxioms k) (hI : IdealSheafProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K}
    {A : Subalgebra k K} {S T : Set K} {t : K} (hAX : spec A ⊆ X) (hπ : ∀ R ∈ spec A, π R = spanIn R S)
    {R : Subalgebra k K} (hR : R ∈ spec (normalizedBlowupChart A T t)) : pullback X π R = spanIn R S := by
  have hloc := (hB.spec_iff.1 hR).1
  have hAR : A ≤ R := (le_normalizedBlowupChart A T t).trans (le_of_mem_spec hR)
  obtain ⟨R₁, ⟨hR₁A, hd⟩, _⟩ := hB.centre hloc hAR
  rw [hI.pull_at hX (hAX hR₁A) hloc hd, hπ R₁ hR₁A, spanIn_spanIn_of_le hd.1]

variable (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
  {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J)
include hB hV hI hN hJ

theorem isLogRegular_pullback_of_one_mem : ∀ R ∈ normalizedBlowup F.X J, (1 : K) ∈ pullback F.X F.π R → IsLogRegular (pullback F.X F.π) R := by
  intro R hR h1
  obtain ⟨hJi, _, hJc⟩ := hJ
  have hvar := hN.var F.var hJi
  obtain ⟨R₀, hR₀, hd⟩ := hvar.2.1.1 R hR
  have hloc : IsLocalSubalgebra R := (hB.pt (by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt hvar.1 hR
    exact ⟨A, hA, hRA⟩)).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  rw [hI.pull_at F.var hR₀ hloc hd] at h1
  have hπ0 := hI.at_pt hXo F.idl hR₀
  have h1π : (1 : K) ∈ F.π R₀ := by
    by_contra hn
    have hsub : F.π R₀ ⊆ nonUnitsIn R := by
      intro f hf
      refine hd.2 ⟨hπ0.1 hf, fun hu => hn ?_⟩
      rw [← hπ0.2.1]
      have : (1 : K) = (⟨f⁻¹, hu.2.2⟩ : R₀) • f := by
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact (inv_mul_cancel₀ hu.2.1).symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h1' : (1 : K) ∈ nonUnitsIn R := by
      rw [← hB.nonU_add hloc]
      exact (Submodule.span_mono hsub) h1
    exact h1'.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hJ0 := hI.at_pt hXo hJi hR₀
  have h1J : (1 : K) ∈ J R₀ := by
    have hc := hJc R₀ hR₀
    rw [hI.pull_self F.var F.idl hR₀] at hc
    obtain ⟨_, n, hn⟩ := hc h1π
    rw [one_pow, hJ0.2.1] at hn
    exact hn
  have hprin : IsPrincipalAt J R₀ := by
    refine ⟨1, ?_⟩
    ext x
    constructor
    · intro hx
      have hxR := hJ0.1 hx
      show x ∈ Submodule.span R₀ {1}
      rw [Submodule.mem_span_singleton]
      exact ⟨⟨x, hxR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    · intro hx
      rw [← hJ0.2.1]
      have hx' : x ∈ Submodule.span R₀ {(1 : K)} := hx
      exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span h1J))) hx'
  have hR₀n : R₀ ∈ normalizedBlowup F.X J := (hN.of_princ F.var hJi hR₀).2 hprin
  have heq : R = R₀ := hV.dom_eq hvar.1 hR hR₀n hloc ⟨le_rfl, subset_rfl⟩ hd
  rw [heq]
  unfold IsLogRegular
  rw [hI.pull_self F.var F.idl hR₀]
  exact F.reg _ hR₀ h1π

theorem exists_chart_boundaryIdeal_gens_degree_zero : ∀ R ∈ normalizedBlowup F.X J, ∃ A, IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ normalizedBlowup F.X J ∧
    ∃ S : Set K, S ⊆ A ∧ (∀ f ∈ S, f ∈ F.G.pc 0) ∧ ∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' S := by
  intro R hR
  obtain ⟨hJi, hJinv, _⟩ := hJ
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var F.var hJi).2.1.1 R hR
  obtain ⟨A, hA, hAi, hR₀A, hAX, S, hSA, hS0, hSg⟩ := F.πdeg0 R₀ hR₀
  obtain ⟨T, hTf, hTg, hTh, hT0, _⟩ := hI.inv_fin hJi hJinv hA hAi hAX
  have hAR : A ≤ R := (le_of_mem_spec hR₀A).trans hd.1
  obtain ⟨t, ht, _, hRB⟩ := (hN.charts F.var hAX hTg).1 ⟨hR, hAR⟩
  have hBc := hN.blc_chart (s := t) hA hTf
  exact ⟨normalizedBlowupChart A T t, hBc.1, hBc.2 F.G hAi hTh (hTh t ht), hRB,
    fun R' hR' => ((hN.charts F.var hAX hTg).2 ⟨t, ht, hT0 t ht, hR'⟩).1, S,
    fun f hf => le_normalizedBlowupChart A T t (hSA hf), hS0, fun R' hR' => pullback_eq_spanIn_of_mem_normalizedBlowupChart hB hI F.var hAX hSg hR'⟩

noncomputable def blowupFrame : EquivariantBoundaryVariety k K j where
  X := normalizedBlowup F.X J
  G := F.G
  π := pullback F.X F.π
  var := (hN.var F.var hJ.1).1
  inv := (hN.var F.var hJ.1).2.2.2 F.G F.inv hJ.2.1
  idl := (hI.pull_idl F.var ⟨subset_rfl, fun _ hR => hV.pt (hN.var F.var hJ.1).1 hR⟩
    (hN.var F.var hJ.1).2.1.1 F.idl).1
  πinv := (hI.pull_idl F.var ⟨subset_rfl, fun _ hR => hV.pt (hN.var F.var hJ.1).1 hR⟩
    (hN.var F.var hJ.1).2.1.1 F.idl).2.2 F.G F.inv ((hN.var F.var hJ.1).2.2.2 F.G F.inv hJ.2.1) F.πinv
  reg := isLogRegular_pullback_of_one_mem hB hV hI hN F hJ
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := (hN.var F.var hJ.1).2.1.1 R hR
    exact Submodule.subset_span ⟨R₀, hR₀, hd, F.pπ R₀ hR₀⟩
  πdeg0 := exists_chart_boundaryIdeal_gens_degree_zero hB hV hI hN F hJ
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup

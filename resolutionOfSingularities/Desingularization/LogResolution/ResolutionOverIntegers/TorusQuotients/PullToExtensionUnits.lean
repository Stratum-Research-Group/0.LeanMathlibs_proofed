import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousCenterValues
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K'']
  [Algebra k K''] [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K'']

theorem isUnitIn_of_pullToExtension_eq_spanIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {j : ℕ} (F : EquivariantBoundaryVariety k K' j) {J : IdealSheaf k K'} (hJ : F.IsAdmissibleIdeal F.X J)
    {S : Subalgebra k K'} (hS : S ∈ F.X) (h1 : (1 : K') ∈ F.π S) {R' : Subalgebra k K''}
    (hdown : comapBase (K := K') R' ≤ S) {m : K'} (hm0 : m ≠ 0)
    (hm : pullToExtension F.X J R' = spanIn R' {algebraMap K' K'' m}) : IsUnitIn S m := by
  have hm0' : algebraMap K' K'' m ≠ 0 := (map_ne_zero _).2 hm0
  have hmem : algebraMap K' K'' m ∈ pullToExtension F.X J R' := by
    rw [hm]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨R₀, hR₀X, hd₀⟩ : ∃ R₀ ∈ F.X, Dominates (comapBase (K := K') R') R₀ := by
    by_contra hne
    push Not at hne
    have he : {f | ∃ R ∈ F.X, Dominates (comapBase (K := K') R') R ∧ f ∈ J R} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, hd, -⟩
      exact hne R hR hd
    unfold pullToExtension at hmem
    rw [he, Set.image_empty] at hmem
    unfold spanIn at hmem
    rw [Submodule.span_empty] at hmem
    exact hm0' hmem
  have hvar := F.var
  obtain ⟨⟨s, -, -, hch, hXe⟩, hsep⟩ := hvar
  have hR₀' := hR₀X
  rw [hXe] at hR₀'
  simp only [Set.mem_iUnion] at hR₀'
  obtain ⟨A, hAs, hR₀A⟩ := hR₀'
  have hAX : spec A ⊆ F.X := hXe ▸ Set.subset_biUnion_of_mem hAs
  have hAS : A ≤ S := (hB.spec_iff.1 hR₀A).2.1.trans (hd₀.1.trans hdown)
  have hSpt : IsChartPoint S := by
    have hS' := hS
    rw [hXe] at hS'
    simp only [Set.mem_iUnion] at hS'
    obtain ⟨A', hA's, hSA'⟩ := hS'
    exact ⟨A', hch A' hA's, hSA'⟩
  have hSloc : IsLocalSubalgebra S := (hB.pt hSpt).1
  obtain ⟨Rs, ⟨hRsA, hdS⟩, -⟩ := hB.centre hSloc hAS
  obtain ⟨O, hOv, hOS⟩ := hB.val_ex hSloc
  have hSeq : S = Rs := hsep S hS Rs (hAX hRsA) O hOv hOS (CubeVariety.dominates_trans hOS hdS)
  have hSA : S ∈ spec A := hSeq ▸ hRsA
  obtain ⟨G, -, -, -, hJG⟩ := hJ.1 A (hch A hAs) hAX
  have h1pull : (1 : K') ∈ pullback F.X F.π S := Submodule.subset_span ⟨S, hS, ⟨le_rfl, subset_rfl⟩, h1⟩
  obtain ⟨-, n, hn⟩ := hJ.2.2 S hS h1pull
  rw [one_pow, hJG S hSA] at hn
  have hn' : (1 : K') ∈ spanIn S G := by
    unfold spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn
  have hG : ∀ g ∈ G, g * m⁻¹ ∈ S := by
    intro g hg
    have hgJ : g ∈ J R₀ := by rw [hJG R₀ hR₀A]; exact Submodule.subset_span hg
    have hgp : algebraMap K' K'' g ∈ pullToExtension F.X J R' := Submodule.subset_span ⟨g, ⟨R₀, hR₀X, hd₀, hgJ⟩, rfl⟩
    rw [hm] at hgp
    unfold spanIn at hgp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hgp
    have e : algebraMap K' K'' (g * m⁻¹) = (a : K'') := by
      rw [map_mul, map_inv₀, ← ha, Subalgebra.smul_def]
      field_simp
      rw [smul_eq_mul, mul_comm]
    exact hdown (show algebraMap K' K'' (g * m⁻¹) ∈ R' from e ▸ a.2)
  have hspan : ∀ x ∈ spanIn S G, x * m⁻¹ ∈ S := by
    intro x hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hG x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact S.mul_mem a.2 hx
  have hinv : m⁻¹ ∈ S := by simpa using hspan 1 hn'
  have hpuR : pullToExtension F.X J R' ⊆ (R' : Set K'') := by
    apply spanIn_subset
    rintro _ ⟨f, ⟨R₂, hR₂, hd₂, hf⟩, rfl⟩
    exact hd₂.1 (subset_of_isCoherentIdeal F.var hJ.1 R₂ hR₂ hf)
  have hmS : m ∈ S := hdown (hpuR hmem)
  exact ⟨hmS, hm0, hinv⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension

import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOn
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isUnitIn_of_one_mem_spanIn (hB : ChartAxioms k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {S : Set K} (hS : S ⊆ R)
    (h1 : (1 : K) ∈ spanIn R S) : ∃ g ∈ S, IsUnitIn R g := by
  by_contra hn
  push Not at hn
  have hsub : S ⊆ nonUnitsIn R := fun g hg => ⟨hS hg, hn g hg⟩
  have h1' : (1 : K) ∈ nonUnitsIn R := by
    rw [← hB.nonU_add hR]
    exact Submodule.span_mono hsub h1
  exact h1'.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isQuasiProjectiveOn_of_isOpenSubspace (hB : ChartAxioms k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) {j : ℕ} {G : TorusGrading k K j} {W V' : PointSpace k K}
    (hW : IsNormalVariety W) (hGW : G.IsCoveredByHomogeneousCharts W) (hq : IsQuasiProjectiveOn G W) (hV' : IsOpenSubspace V' W) (hGV : G.IsCoveredByHomogeneousCharts V')
    (hne : V'.Nonempty) : IsQuasiProjectiveOn G V' := by
  classical
  obtain ⟨T, hTf, hT, hcov⟩ := hq
  let I : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V' → f ∈ nonUnitsIn R'}
  have hc : IsCoherentIdeal W I ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V') ∧
      ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V' → G.IsHomogeneousIdeal W I := hId.compl hW hV' hne
  obtain ⟨hIidl, hI1, hIinv⟩ := hc
  have : Finite T := hTf.to_subtype
  let s : T → K := fun t => t.1
  have hs : ∀ i, s i ≠ 0 := fun i => (hT i.1 i.2).1
  have hsp := fun i : T => (hT i.1 i.2).2.2
  choose B hBc hBi hBD using hsp
  have hBD' : ∀ i, spec (B i) = {R | R ∈ W ∧ ∀ l, s l / s i ∈ R} := by
    intro i; rw [hBD i]; ext R
    exact ⟨fun h => ⟨h.1, fun l => h.2 l.1 l.2⟩, fun h => ⟨h.1, fun t ht => h.2 ⟨t, ht⟩⟩⟩
  have hBW : ∀ i, spec (B i) ⊆ W := fun i R hR => by rw [hBD' i] at hR; exact hR.1
  have hS := fun i => hId.inv_fin hIidl (hIinv G hGW hGV) (hBc i) (hBi i) (hBW i)
  choose S hSf hSgen hShom hSne _ using hS
  have hA : ∀ i l, s l / s i ∈ B i := fun i l =>
    hB.mem_local.2 fun R hR => by rw [hBD' i] at hR; exact hR.2 l
  have hreg : ∀ i l, ∀ g ∈ S l, ∃ n : ℕ, (s l / s i) ^ n * g ∈ spanIn (B i) (S i) := by
    intro i l g hg
    refine exists_pow_mul_mem_spanIn_of_isGeneratedOn hB hId (hBc i) (hA i l) (div_ne_zero (hs l) (hs i)) ?_ (hSgen i) (hSgen l) hg
    intro R hR
    rw [(hB.away_chart (hBc i) (hA i l) (div_ne_zero (hs l) (hs i))).2] at hR
    obtain ⟨hRi, hU⟩ := hR
    rw [hBD' i] at hRi
    rw [hBD' l]
    refine ⟨hRi.1, fun x => ?_⟩
    have hx : s x / s l = (s x / s i) * (s l / s i)⁻¹ := by
      rw [inv_div]; field_simp [hs i, hs l]
    rw [hx]; exact R.mul_mem (hRi.2 x) hU.2.2
  obtain ⟨N, hNN⟩ := exists_uniform_pow_mul_mem_spanIn s B S hSf hA hreg
  have hV'W : V' ⊆ W := hV'.1
  have hat : ∀ R ∈ V', ∃ a, B a ≤ R ∧ ∃ g₀ ∈ S a, ∀ g ∈ S a, g / g₀ ∈ R := by
    intro R hR
    obtain ⟨hloc, -⟩ := isLocalSubalgebra_and_isNormal_of_mem hB hV hW (hV'W hR)
    obtain ⟨t, ht, hrat⟩ := hcov R (hV'W hR)
    have hRa : R ∈ spec (B ⟨t, ht⟩) := by rw [hBD ⟨t, ht⟩]; exact ⟨hV'W hR, hrat⟩
    have haR := (hB.spec_iff.1 hRa).2.1
    have h1 : (1 : K) ∈ spanIn R (S ⟨t, ht⟩) := by
      rw [← (hSgen ⟨t, ht⟩).2 R hRa]; exact (hI1 R (hV'W hR)).2 hR
    obtain ⟨g₀, hg₀, hU⟩ := exists_isUnitIn_of_one_mem_spanIn hB hloc (fun x hx => haR ((hSgen _).1 hx)) h1
    refine ⟨⟨t, ht⟩, haR, g₀, hg₀, fun g hg => ?_⟩
    rw [div_eq_mul_inv]; exact R.mul_mem (haR ((hSgen _).1 hg)) hU.2.2
  have hkey : ∀ i, ∀ f ∈ S i, spec (away (B i) f) =
      {R | R ∈ V' ∧ ∀ l, ∀ g ∈ S l, s l ^ (N + 1) * g / (s i ^ (N + 1) * f) ∈ R} := by
    intro i f hf
    have hfB : f ∈ B i := (hSgen i).1 hf
    have hf0 := hSne i f hf
    rw [(hB.away_chart (hBc i) hfB hf0).2]
    ext R
    constructor
    · rintro ⟨hRi, hU⟩
      have hle := (hB.spec_iff.1 hRi).2.1
      have hRV : R ∈ V' := by
        refine (hI1 R (hBW i hRi)).1 ?_
        rw [(hSgen i).2 R hRi]
        have hm := mul_mem_spanIn (A := R) hU.2.2 (Submodule.subset_span hf : f ∈ spanIn R (S i))
        rwa [inv_mul_cancel₀ hf0] at hm
      refine ⟨hRV, pow_succ_mul_div_mem_of_le s B S N hs hA hNN hf0 hle (fun g hg => ?_)⟩
      rw [div_eq_mul_inv]; exact R.mul_mem (hle ((hSgen i).1 hg)) hU.2.2
    · rintro ⟨hRV, hrat⟩
      obtain ⟨hloc, -⟩ := isLocalSubalgebra_and_isNormal_of_mem hB hV hW (hV'W hRV)
      obtain ⟨a, haR, g₀, hg₀, hg₀R⟩ := hat R hRV
      have hdom := le_of_le_of_isUnitIn_div hB s B hBD' hs hloc a
      obtain ⟨hiR, hfR⟩ := le_and_div_mem_of_pow_succ_mul_div_mem s B S N hs hSne hA hNN hg₀ haR hg₀R (hdom · haR) hf hrat
      have hRi : R ∈ spec (B i) := hV.chart_mem hW (hBW i) (hV'W hRV) hiR
      refine ⟨hRi, hiR hfB, hf0, ?_⟩
      have h1 : (1 : K) ∈ spanIn R (S i) := by
        rw [← (hSgen i).2 R hRi]; exact (hI1 R (hV'W hRV)).2 hRV
      have hd := div_mem_of_mem_spanIn (le_refl R) hfR h1
      rwa [one_div] at hd
  refine ⟨⋃ i, (fun f => s i ^ (N + 1) * f) '' S i, finite_iUnion_image_pow_succ_mul s S N hSf, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, f, hf, rfl⟩ := (mem_iUnion_image_pow_succ_mul_iff s S N).1 ht
    have hfB : f ∈ B i := (hSgen i).1 hf
    have hf0 := hSne i f hf
    refine ⟨mul_ne_zero (pow_ne_zero _ (hs i)) hf0,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_pow (hT i.1 i.2).2.1 _) (hShom i f hf),
      away (B i) f, (hB.away_chart (hBc i) hfB hf0).1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_away G (hBi i) (hShom i f hf), ?_⟩
    rw [hkey i f hf]
    ext R
    simp only [Set.mem_ofPred_eq]
    rw [forall_mem_iUnion_image_pow_succ_mul_iff s S N (fun t => t / (s i ^ (N + 1) * f) ∈ R)]
  · intro R hRV
    obtain ⟨a, haR, g₀, hg₀, hg₀R⟩ := hat R hRV
    refine ⟨s a ^ (N + 1) * g₀, (mem_iUnion_image_pow_succ_mul_iff s S N).2 ⟨a, g₀, hg₀, rfl⟩, ?_⟩
    rw [forall_mem_iUnion_image_pow_succ_mul_iff s S N (fun t => t / (s a ^ (N + 1) * g₀) ∈ R)]
    exact pow_succ_mul_div_mem_of_le s B S N hs hA hNN (hSne a g₀ hg₀) haR hg₀R

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel

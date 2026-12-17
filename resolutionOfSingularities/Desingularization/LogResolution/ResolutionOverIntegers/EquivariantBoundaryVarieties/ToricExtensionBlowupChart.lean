import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupComm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem normalization_mono {A B : Subalgebra k K'} (h : A ≤ B) : normalization A ≤ normalization B := by
  apply Algebra.adjoin_le
  rintro x ⟨p, hm, hp⟩
  apply Algebra.subset_adjoin
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem toricExtensionChart_le_toricExtensionLocalChart {A R : Subalgebra k K} (hAR : A ≤ R) {S : Set K} {g : K} (hS : S ⊆ spanIn R {g})
    (c₀ : ℕ) (μ : K') : toricExtensionChart A S c₀ μ ≤ toricExtensionLocalChart R g c₀ μ := by
  unfold toricExtensionChart toricExtensionLocalChart
  apply normalization_mono
  apply Algebra.adjoin_le
  rintro x (hx | ⟨s, hs, rfl⟩)
  · refine (Algebra.adjoin_le ?_) hx
    rintro y (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := hy
      exact Algebra.subset_adjoin (Or.inl ⟨a, hAR ha, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hy]
      exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  · have hr : ∀ i, ∃ r ∈ R, s i = r * g := by
      intro i
      have h' : s i ∈ Submodule.span R {g} := hS (hs i)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h'
      exact ⟨a, a.2, ha.symm⟩
    choose r hrR hrs using hr
    have hprod : (∏ i, s i) = (∏ i, r i) * g ^ c₀ := by
      simp_rw [hrs]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, map_mul, mul_div_assoc, map_pow]
    refine Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Or.inl ⟨_, Subalgebra.prod_mem _ (fun i _ => hrR i), rfl⟩))
      (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
open scoped Pointwise
universe u
variable (k : Type u) [CommRing k]

theorem toricExtensionBlowupPointMemChart (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    ToricExtensionBlowupPointMemChart k := by
  intro K _ _ _ j F c₀ hc K' _ _ _ _ μ htr hadj J hJ R hR g hg R' hR' hdom
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨G', hG'⟩ := toricExtensionGradingExists k K j F.G K' μ htr hadj
  have hCV := toricExtensionIsVariety_of_properties k hB hG hV hI hN
  have hCN := toricExtensionBlowupComm_of_toricExtensionIsVariety k hB hV hI hN hCV K j F c₀ hc K' μ htr hadj J hJ
  obtain ⟨A, hA, hAi, hRA, hAX, S, hSA, hS0, hSg⟩ := exists_chart_boundaryIdeal_gens_degree_zero hB hV hI hN F hJ R hR
  have hch := (hCV K j (blowupFrame hB hV hI hN F hJ) c₀ hc K' μ G' htr hadj hG').2.2 A S hA hAi hAX hSA hS0 hSg
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hupR : mapToExtensionField (K' := K') R ≤ R' := mapToExtensionField_le_iff.2 hdom.1
  have hR'c : R' ∈ spec (toricExtensionChart A S c₀ μ) := by
    rw [hch.2.2.1]
    refine ⟨?_, mapToExtensionField_le_iff.2 (hAR.trans hdom.1)⟩
    have h := hR'
    rw [hCN] at h
    exact h
  have hcR' : toricExtensionChart A S c₀ μ ≤ R' := le_of_mem_spec hR'c
  obtain ⟨hlocR', hnR', -⟩ := hB.pt (⟨_, hch.1, hR'c⟩ : IsChartPoint R')
  have hSpan : spanIn R S = spanIn R {g} := by rw [← hSg R hRA, hg]
  have hSR : S ⊆ spanIn R {g} := fun s hs => by
    rw [← hSpan]
    exact (Submodule.subset_span hs : s ∈ Submodule.span R S)
  have hle1 := toricExtensionChart_le_toricExtensionLocalChart hAR hSR c₀ μ
  have hμR' : μ ∈ R' := hcR' (le_normalization _ (Algebra.subset_adjoin (Or.inl (mem_adjoinElement_self A μ))))
  have hgR' : (algebraMap K K' g) ^ c₀ / μ ∈ R' := by
    have hg1 : g ∈ Submodule.span R S := by
      have : g ∈ spanIn R {g} := (Submodule.subset_span (Set.mem_singleton g) : g ∈ Submodule.span R {g})
      rw [← hSpan] at this
      exact this
    have hgc : g ^ c₀ ∈ Submodule.span R (S ^ c₀) := by
      rw [← Submodule.span_pow]
      exact Submodule.pow_mem_pow _ hg1 c₀
    rw [← map_pow]
    suffices key : ∀ z ∈ Submodule.span R (S ^ c₀), algebraMap K K' z / μ ∈ R' from key _ hgc
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := mem_pow_iff_exists_prod.1 hx
      exact hcR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)))
    | zero =>
      rw [map_zero, zero_div]
      exact Subalgebra.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact Subalgebra.add_mem _ ha hb
    | smul r a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc]
      exact Subalgebra.mul_mem _ (hupR ⟨r, r.2, rfl⟩) ha
  have hle2 : toricExtensionLocalChart R g c₀ μ ≤ R' := by
    unfold toricExtensionLocalChart
    refine normalization_le (Algebra.adjoin_le ?_) hnR'
    rintro x (hx | hx | hx)
    · exact hupR hx
    · rw [Set.mem_singleton_iff.1 hx]
      exact hμR'
    · rw [Set.mem_singleton_iff.1 hx]
      exact hgR'
  refine ⟨⟨A, hA, hRA⟩, hB.mid hR'c hle1 hle2, ?_⟩
  obtain ⟨R₀, hR₀, hdR⟩ := (hN.var F.var hJ.1).2.1.1 R hR
  obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd₂⟩ := hR'
  have hO := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj
  have hlocD := isLocalSubalgebra_comapBase (K := K) hlocR'
  have hdR' : Dominates (comapBase R') R₀ := dominates_trans hdom hdR
  have hcent : ∀ R₅ : Subalgebra k K', Dominates R' R₅ → ∀ R₄ ∈ F.X, Dominates (comapBase R₅) R₄ → R₄ = R₀ :=
    fun R₅ hd₅ R₄ hR₄ hd₄ => hV.dom_eq F.var hR₄ hR₀ hlocD (dominates_trans (dominates_comapBase hd₅) hd₄) hdR'
  have hgen : ∀ h ∈ F.π R₀, algebraMap K K' h ∈ spanIn R' {algebraMap K K' g} := by
    intro h hh
    have h1 : h ∈ pullback F.X F.π R := (Submodule.subset_span ⟨R₀, hR₀, hdR, hh⟩ :
      h ∈ Submodule.span R {f | ∃ R₆ ∈ F.X, Dominates R R₆ ∧ f ∈ F.π R₆})
    rw [hg] at h1
    have := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hdom.1 ha) h1
    rwa [Set.image_singleton] at this
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R'
        {f | ∃ R₅ ∈ cube F.X F.π c₀ μ, Dominates R' R₅ ∧ f ∈ pullToExtension F.X F.π R₅} := hx
    refine (Submodule.span_le.2 ?_) hx'
    rintro f ⟨R₅, hR₅, hd₅, hf⟩
    have hf'' : f ∈ Submodule.span R'
        (algebraMap K K' '' {h | ∃ R₄ ∈ F.X, Dominates (comapBase R₅) R₄ ∧ h ∈ F.π R₄}) :=
      mem_spanIn_of_le hd₅.1 hf
    refine (Submodule.span_le.2 ?_) hf''
    rintro _ ⟨h, ⟨R₄, hR₄, hd₄, hh⟩, rfl⟩
    rw [hcent R₅ hd₅ R₄ hR₄ hd₄] at hh
    exact hgen h hh
  · intro x hx
    have hx' : x ∈ Submodule.span R' {algebraMap K K' g} := hx
    refine (Submodule.span_le.2 ?_) hx'
    rintro _ rfl
    have h1 : g ∈ pullback F.X F.π R := by
      rw [hg]
      exact (Submodule.subset_span rfl : g ∈ Submodule.span R {g})
    have h2 := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hdom.1 ha) h1
    refine (Submodule.span_mono ?_) h2
    rintro _ ⟨h, ⟨R₄, hR₄, hd₄, hh⟩, rfl⟩
    obtain ⟨-, R₃, hR₃, hd₃, -⟩ := hO R₂ hR₂
    refine ⟨R₂, hR₂, hd₂, Submodule.subset_span ⟨h, ⟨R₃, hR₃, hd₃, ?_⟩, rfl⟩⟩
    rw [hcent R₂ hd₂ R₃ hR₃ hd₃, ← hV.dom_eq F.var hR₄ hR₀ hlocD (dominates_trans hdom hd₄) hdR']
    exact hh

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

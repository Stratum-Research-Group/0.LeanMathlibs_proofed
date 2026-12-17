import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorChartDescent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
  {F' : EquivariantBoundaryVariety k K' (j + 1)} {Wp Vp : PointSpace k K'}

theorem isNormalVariety_of_torsorDescentHypotheses (hV : VarietyProperties k) (hM : ModelProperties k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) : IsNormalVariety V' :=
  hV.openVar K V' W (hM.var H.1).1 H.2.1 H.2.2.1

theorem exists_dominates_comapBase_of_mem_spec (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {A : Subalgebra k K} {m₁ m₂ : K} {R₀ : Subalgebra k K'}
    (hRA : R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r T)) :
    ∃ R₃ ∈ spec A, Dominates (comapBase (K := K) R₀) R₃ := by
  have hl₀ : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hRA).1
  obtain ⟨R₃, ⟨hR₃A, hd₃⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hl₀) (le_comapBase_of_mem_spec_radiusTorsorChart hRA)
  exact ⟨R₃, hR₃A, hd₃⟩

theorem weightIdealProduct_isCosupportedIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) :
    IsCosupportedIn Vp (weightIdealProduct F'.G r) (pullback F'.X F'.π) := by
  have H' := H
  have hV'v := isNormalVariety_of_torsorDescentHypotheses hV hM H
  obtain ⟨-, -, -, -, hr, ⟨-, -, -, -, -, hmono⟩, hTO, hWp, hVp, -, -⟩ := H
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hT : T ∈ F'.G.pc (Pi.single (Fin.last j) 1) := snoc_zero_one_eq_single ▸ hTO.2.2.2.2.2.2.1
  intro R hR
  have hTR : T ∈ R := (mem_and_exists_homogeneous_isUnitIn hB hV H' hR).1
  obtain ⟨n, hn⟩ := WeightIdealPullback.exists_pow_mem_weightIdealProduct F'.G (r + 1) hT hTR
  have key : ∀ g : K, (∃ R₀ ∈ F'.X, Dominates R R₀ ∧ ∃ R₂ ∈ V', Dominates (comapBase (K := K) R₀) R₂ ∧
      g ∈ pullback F.X F.π R₂) → algebraMap K K' g ∈ R ∧
      ∃ e : ℕ, (algebraMap K K' g) ^ e ∈ Submodule.span R (weightIdealProduct F'.G (r + 1) R) := by
    rintro g ⟨R₀, hR₀, hd₀, R₂, hR₂, hd₂, hg⟩
    obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA, hu, hm₁, hm₂⟩ := exists_radiusTorsorChart_isUnitIn hTO hR₀
    obtain ⟨R₃, hR₃A, hd₃⟩ := exists_dominates_comapBase_of_mem_spec hB hRA
    have hl₀ : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hRA).1
    have he : R₂ = R₃ := hV.dom_eq hV'v hR₂ (hRadiusTorsorChartData.2.2.1 hR₃A) (CubeExtension.isLocalSubalgebra_comapBase hl₀) hd₂ hd₃
    subst he
    obtain ⟨⟨m, hm, hNm⟩, -⟩ := hmono R₂ hR₂
    obtain ⟨hgR₂, e, hge⟩ := hm.2.2 hg
    have hN1 := (hRadiusTorsorChartData.2.2.2.2.2.2.2 R₂ hR₃A).1
    have hmm : m ∈ spanIn R₂ {m₁} := by rw [← hN1, hNm]; exact Submodule.subset_span rfl
    obtain ⟨c, hc, hce⟩ := WeightIdealPullback.mem_spanIn_singleton_iff.1 hge
    obtain ⟨c', hc', hc'e⟩ := WeightIdealPullback.mem_spanIn_singleton_iff.1 hmm
    have hdown : ∀ x ∈ R₂, algebraMap K K' x ∈ R := fun x hx => hd₀.1 (hd₂.1 hx)
    have hm₂R : algebraMap K K' m₂ ∈ R := hd₀.1 (le_comapBase_of_mem_spec_radiusTorsorChart hRA hRadiusTorsorChartData.2.2.2.2.1)
    set u := algebraMap K K' (m₂ / m₁) * T ^ (r + 1) with hu_def
    have hm₁' : algebraMap K K' m₁ ≠ 0 := (map_ne_zero _).2 hm₁
    have hm1eq : algebraMap K K' m₁ = u⁻¹ * (algebraMap K K' m₂ * T ^ (r + 1)) := by
      have hT0 : T ≠ 0 := RadiusTorsor.ne_zero_of_transcendental hTO.1
      have hm₂' : algebraMap K K' m₂ ≠ 0 := (map_ne_zero _).2 hm₂
      rw [hu_def, map_div₀]; field_simp
    refine ⟨hdown g hgR₂, ?_⟩
    have hcc : algebraMap K K' (c * c') ∈ R := hdown _ (mul_mem hc hc')
    have hge' : (algebraMap K K' g) ^ e =
        algebraMap K K' (c * c') * (u⁻¹ * (algebraMap K K' m₂ * T ^ (r + 1))) := by
      rw [← map_pow, hce, hc'e, ← hm1eq, ← map_mul, mul_assoc]
    have huR : u⁻¹ ∈ R := hd₀.1 hu.2.2
    have hcoef : (algebraMap K K' (c * c') * u⁻¹ * algebraMap K K' m₂ * T ^ r) ^ n ∈ R :=
      pow_mem (mul_mem (mul_mem (mul_mem hcc huR) hm₂R) (pow_mem hTR _)) _
    refine ⟨e * n, ?_⟩
    have : (algebraMap K K' g) ^ (e * n) =
        (algebraMap K K' (c * c') * u⁻¹ * algebraMap K K' m₂ * T ^ r) ^ n * T ^ n := by
      rw [pow_mul, hge', ← mul_pow, pow_succ]; ring
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R) (Submodule.subset_span hn)
  intro f hf
  have hgen : {x | ∃ R₀ ∈ F'.X, Dominates R R₀ ∧ x ∈ F'.π R₀} ⊆
      (Submodule.span R ((algebraMap K K') '' {g | ∃ R₀ ∈ F'.X, Dominates R R₀ ∧ ∃ R₂ ∈ V',
        Dominates (comapBase (K := K) R₀) R₂ ∧ g ∈ pullback F.X F.π R₂}) : Set K') := by
    rintro x ⟨R₀, hR₀, hd₀, hx⟩
    rw [hTO.2.2.2.1 R₀ hR₀] at hx
    apply WeightIdealPullback.mem_spanIn_of_le hd₀.1
    change x ∈ Submodule.span R₀ _ at hx
    refine Submodule.span_mono (Set.image_mono ?_) hx
    rintro g ⟨R₂, hR₂, hd₂, hg⟩
    exact ⟨R₀, hR₀, hd₀, R₂, hR₂, hd₂, hg⟩
  have hf' := (Submodule.span_le.mpr hgen) hf
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.mem_and_exists_pow_mem_of_mem_span R (Submodule.span R (weightIdealProduct F'.G (r + 1) R))
    (by rintro x ⟨g, hg, rfl⟩; exact key g hg) f hf'

theorem weightIdealProduct_isAdmissibleIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k)
    (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) : F'.IsAdmissibleIdeal Vp (weightIdealProduct F'.G r) :=
  ⟨(weightIdealProduct_isCoherentIdeal_isHomogeneousIdeal hB hV hG hI H).1, (weightIdealProduct_isCoherentIdeal_isHomogeneousIdeal hB hV hG hI H).2, weightIdealProduct_isCosupportedIn hB hV hM H⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent

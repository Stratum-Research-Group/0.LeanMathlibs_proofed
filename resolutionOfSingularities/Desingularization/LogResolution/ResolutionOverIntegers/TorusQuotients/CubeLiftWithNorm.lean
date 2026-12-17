import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeLiftNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Polynomial
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_prod_le_pow_card (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ b) : (∏ i ∈ s, f i) ∈ w.R ∧ w.v (∏ i ∈ s, f i) ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one, w.R.one_mem]
  | insert a s ha ih =>
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, w.mul _ ha'.1 _ ih'.1, pow_succ']
    refine ⟨w.R.mul_mem ha'.1 ih'.1, ?_⟩
    exact mul_le_mul ha'.2 ih'.2 (w.nonneg _) hb
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem toricExtensionChart_le_valuationSubalgebra_gaussPoint (hB : ChartAxioms k) (w : LocalSeminorm k K) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {μ : K'} (hμ : Transcendental K μ)
    (hadj : IntermediateField.adjoin K {μ} = ⊤) {A : Subalgebra k K} (hA : IsNormalAffineChart A) (hAR : A ≤ w.R)
    (hA1 : ∀ a ∈ A, w.v a ≤ 1) {S : Set K} (hSA : S ⊆ A) {c₀ : ℕ}
    (hprod : ∀ s : Fin c₀ → K, (∀ i, s i ∈ S) → w.v (∏ i, s i) ≤ t) :
    toricExtensionChart A S c₀ μ ≤ RadiusTorsor.valuationSubalgebra (gaussPoint w t ht μ hμ) := by
  set G := gaussPoint w t ht μ hμ with hG
  have hμ0 : μ ≠ 0 := ne_zero_of_transcendental hμ
  have hXn : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm w t X ≠ 0 := by rw [gaussNorm_X]; exact ht.ne'
  set C0 := Algebra.adjoin k ((adjoinElement A μ : Set K') ∪
    {x | ∃ s : Fin c₀ → K, (∀ i, s i ∈ S) ∧ x = algebraMap K K' (∏ i, s i) / μ}) with hC0d
  have hadjO : adjoinElement A μ ≤ RadiusTorsor.valuationSubalgebra G := by
    apply Algebra.adjoin_le
    rintro x (⟨a, ha, rfl⟩ | hx)
    · obtain ⟨h1, h2⟩ := gaussValue_algebraMap_of_mem w ht hμ (K' := K') (hAR ha)
      exact ⟨h1, by rw [gaussPoint_apply]; exact h2 ▸ hA1 a ha⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨(gaussValue_generator w ht hμ).1, by rw [gaussPoint_apply, (gaussValue_generator w ht hμ).2]; exact ht1⟩
  have hC0 : C0 ≤ RadiusTorsor.valuationSubalgebra G := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hadjO hx
    · have hpR : (∏ i, s i) ∈ w.R := (toFun_prod_le_pow_card w Finset.univ s zero_le_one
        (fun i _ => ⟨hAR (hSA (hs i)), hA1 _ (hSA (hs i))⟩)).1
      have e : algebraMap K K' (∏ i, s i) / μ = evalAt w μ (C ⟨_, hpR⟩) / evalAt w μ X := by rw [evalAt_C, evalAt_X]
      refine ⟨⟨C ⟨_, hpR⟩, X, hXn, e⟩, ?_⟩
      show gaussValue w t ht μ hμ _ ≤ 1
      rw [gaussValue_eq_div w ht hμ hXn e, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint.gaussNorm_C, gaussNorm_X, div_le_one ht]
      exact hprod s hs
  have hBc : IsNormalAffineChart (adjoinElement A μ) := CubeVariety.isNormalAffineChart_adjoinElement hA hμ hadj
  obtain ⟨hBch, -⟩ := hB.away_chart hBc (CubeVariety.mem_adjoinElement_self A μ) hμ0
  have hAB : adjoinElement A μ ≤ away (adjoinElement A μ) μ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmi : μ⁻¹ ∈ away (adjoinElement A μ) μ := Algebra.subset_adjoin (Or.inr rfl)
  have hC0B : C0 ≤ away (adjoinElement A μ) μ := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hAB hx
    · rw [div_eq_mul_inv]
      refine mul_mem (hAB (CubeVariety.mapToExtensionField_le_adjoinElement A μ (CubeVariety.algebraMap_mem_mapToExtensionField (prod_mem fun i _ => hSA (hs i))))) hmi
  have hBO : away (adjoinElement A μ) μ ≤ gaussPointSupport w t ht μ hμ := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact (hadjO hx).1
    · rw [Set.mem_singleton_iff.1 hx]; exact (gaussValue_generator_inv w ht hμ).1
  unfold toricExtensionChart ToricExtension.normalization
  apply Algebra.adjoin_le
  intro x hx
  have hxB : x ∈ away (adjoinElement A μ) μ := RadiusTorsor.normalization_le_of_le hC0B hBch.2.2 (Algebra.subset_adjoin hx)
  have hxO : x ∈ gaussPointSupport w t ht μ hμ := hBO hxB
  exact ⟨hxO, RadiusTorsor.toFun_le_one_of_isIntegral G (fun y hy => (hC0 hy).1) (fun y hy => (hC0 hy).2) hxO hx⟩
end

variable (k : Type u) [CommRing k]

theorem existsCubeLiftWithNorm_of_toricExtensionIsVariety (hB : ChartAxioms k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hCG : ToricExtensionGradingExists k) (hCV : ToricExtensionIsVariety k) (hToricExtensionTubeEq : ToricExtensionTubeEq k) :
    ExistsCubeLiftWithNorm k := by
  intro K K' _ _ _ _ _ _ _ _ j F c₀ μ F' hc0 hcube w hw t ht1 ht2
  obtain ⟨htr, hadj, hX', hπ', -, -, -⟩ := hcube
  have ht : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht1
  have hwL := hw
  obtain ⟨hwT, hnorm⟩ := hw
  have hwT' := hwT
  obtain ⟨hwX, h1π, Rc, hRc, hc⟩ := hwT
  obtain ⟨A, hA, hAinv, hRcA, hAX, S, hSA, hS0, hSgen⟩ := F.πdeg0 Rc hRc
  have hARc : A ≤ Rc := RadiusTorsor.le_of_mem_spec hRcA
  have hAR : A ≤ w.R := hARc.trans hc.1
  have hA1 : ∀ a ∈ A, w.v a ≤ 1 := fun a ha => (hc.2 a (hARc ha)).1
  have hwA : w.R ∈ spec A := hV.chart_mem F.var hAX hwX hAR
  obtain ⟨S', hS'f, hS'A, ⟨f0, hf0S, -⟩, hS'gen⟩ := F.idl A hA hAX
  have hnb := (hP.norm (J := F.π) F.var hRc hc hS'f ⟨f0, hf0S⟩ (fun x hx => hARc (hS'A hx)) (hS'gen Rc hRcA)).2
  have hs1 : ∀ s ∈ S, w.v s ≤ Real.exp (-1) := by
    intro s hs
    rw [← hnorm]
    apply hnb
    rw [hSgen Rc hRcA]; exact Submodule.subset_span hs
  have hprod : ∀ s : Fin c₀ → K, (∀ i, s i ∈ S) → w.v (∏ i, s i) ≤ t := by
    intro s hs
    have h := (toFun_prod_le_pow_card w Finset.univ s (Real.exp_pos _).le
      (fun i _ => ⟨hAR (hSA (hs i)), hs1 _ (hs i)⟩)).2
    rw [Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h
    refine h.trans (le_trans (le_of_eq ?_) ht1)
    congr 1; ring
  set G := gaussPoint w t ht μ htr with hG
  set Cc := toricExtensionChart A S c₀ μ with hCc
  have hCG' := toricExtensionChart_le_valuationSubalgebra_gaussPoint hB w ht ht2 htr hadj hA hAR hA1 hSA hprod
  have hAC : ∀ {a : K}, a ∈ A → algebraMap K K' a ∈ Cc := fun ha =>
    RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inl (CubeVariety.mapToExtensionField_le_adjoinElement A μ (CubeVariety.algebraMap_mem_mapToExtensionField ha))))
  have hμC : μ ∈ Cc := RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inl (CubeVariety.mem_adjoinElement_self A μ)))
  let v' : Cc → ℝ := fun c => G.v c
  have hv : IdealNormsSeparatePoints.IsBoundedNonarchAbsValue v' :=
    { one := G.one
      zero := RadiusTorsor.toFun_zero G
      mul := fun a b => G.mul _ (hCG' a.2).1 _ (hCG' b.2).1
      add := fun a b => G.add _ (hCG' a.2).1 _ (hCG' b.2).1
      nonneg := fun a => G.nonneg _
      le_one := fun a => (hCG' a.2).2 }
  set w' := IdealNormsSeparatePoints.toPoint hv with hw'
  have key : ∀ x ∈ w'.R, x ∈ G.R ∧ w'.v x = G.v x := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (IdealNormsSeparatePoints.mem_localizationAt_ker_iff hv).1 hx
    have hbu : IsUnitIn G.R (b : K') := by
      by_contra hn; exact hb ((G.supp _ (hCG' b.2).1).2 hn)
    have hxG : (a : K') / b ∈ G.R := by rw [div_eq_mul_inv]; exact mul_mem (hCG' a.2).1 hbu.2.2
    refine ⟨hxG, ?_⟩
    show IdealNormsSeparatePoints.extendDiv v' ((a : K') / b) = G.v ((a : K') / b)
    rw [IdealNormsSeparatePoints.extendDiv_div hv a b hb]
    have e : G.v (a : K') = G.v ((a : K') / b) * G.v b := by
      rw [← G.mul _ hxG _ (hCG' b.2).1, div_mul_cancel₀ _ hbu.2.1]
    show G.v a / G.v b = _
    rw [e, mul_div_cancel_right₀ _ hb]
  have hdown : w.R = comapBase w'.R := by
    ext f
    constructor
    · intro hf
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hwA).2.2 f hf
      show algebraMap K K' (a / b) ∈ w'.R
      rw [IdealNormsSeparatePoints.toPoint_point, IdealNormsSeparatePoints.mem_localizationAt_ker_iff]
      refine ⟨⟨_, hAC ha⟩, ⟨_, hAC hb⟩, ?_, by simp [map_div₀]⟩
      show G.v (algebraMap K K' b) ≠ 0
      rw [gaussPoint_apply, (gaussValue_algebraMap_coe w ht htr ⟨b, hAR hb⟩).2]
      exact fun h => ((w.supp _ (hAR hb)).1 h) hbu
    · intro hf
      exact mem_point_of_algebraMap_mem_gaussPointSupport w ht htr (key _ hf).1
  have hres : w'.RestrictsTo w := by
    refine ⟨hdown, fun f => ?_⟩
    by_cases hf : f ∈ w.R
    · have hm : algebraMap K K' f ∈ w'.R := by
        have : f ∈ comapBase w'.R := hdown ▸ hf
        exact this
      rw [(key _ hm).2, gaussPoint_apply, (gaussValue_algebraMap_coe w ht htr ⟨f, hf⟩).2]
    · rw [w.junk f hf, w'.junk]
      intro hm
      exact hf (hdown ▸ (show f ∈ comapBase w'.R from hm))
  have hvμ : w'.v μ = t := by
    rw [show w'.v μ = v' ⟨μ, hμC⟩ from IdealNormsSeparatePoints.toPoint_toFun_coe hv ⟨μ, hμC⟩]
    show G.v μ = t
    rw [gaussPoint_apply, (gaussValue_generator w ht htr).2]
  obtain ⟨G', hG'⟩ := hCG K j F.G K' μ htr hadj
  obtain ⟨-, -, hch⟩ := hCV K j F c₀ hc0 K' μ G' htr hadj hG'
  have hspec := (hch A S hA hAinv hAX hSA hS0 hSgen).2.2.1
  have hw'X : w'.R ∈ F'.X := by
    rw [hX']
    have h := IdealNormsSeparatePoints.toPoint_point_mem_spec hv
    rw [hspec] at h
    exact h.1
  have hpow : idealNorm F.X (idealPow F.π c₀) w = Real.exp (-(c₀ : ℝ)) := by
    rw [(hP.norm_ops F.var F.idl F.idl ⟨Rc, hRc, hc⟩).2.2.1 c₀, hnorm, ← Real.exp_nat_mul]
    congr 1; ring
  obtain ⟨hTiff, hLiff⟩ := hToricExtensionTubeEq K j F c₀ hc0 K' μ htr hadj F' hX' hπ'
  have hw'T : w' ∈ F'.tube F'.X :=
    (hTiff w').2 ⟨hw'X, w, hres, hwT', by rw [hpow, hvμ]; exact ht1, by rw [hvμ]; exact ht2⟩
  exact ⟨w', (hLiff w' w hres).2 ⟨hwL, hw'T⟩, hres, hvμ⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeLiftNorm

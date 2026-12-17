import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadicalPullback
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_spanIn_union_mul_eq_pair {R R' : Subalgebra k K} (hle : R ≤ R') (a₁ a₂ t : K) :
    spanIn R' (spanIn R (spanIn R {a₁} ∪ spanIn R {f | ∃ a ∈ spanIn R {a₂}, ∃ b ∈ spanIn R {t}, f = a * b})) =
      spanIn R' {a₁, a₂ * t} := by
  rw [spanIn_spanIn_of_le hle]
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn (Set.union_subset ?_ ?_)
    · exact (spanIn_mono_subalgebra hle _).trans (spanIn_mono (by simp))
    · refine (spanIn_mono_subalgebra hle _).trans (spanIn_subset_of_subset_spanIn ?_)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨c, hc, rfl⟩ := exists_mul_of_mem_spanIn_singleton ha
      obtain ⟨d, hd, rfl⟩ := exists_mul_of_mem_spanIn_singleton hb
      have e : c * a₂ * (d * t) = (c * d) * (a₂ * t) := by ring
      rw [e]
      exact mul_mem_spanIn (hle (R.mul_mem hc hd)) (subset_spanIn (by simp))
  · refine spanIn_subset_of_subset_spanIn ?_
    intro x hx
    rcases hx with rfl | hx
    · exact subset_spanIn (Or.inl (subset_spanIn rfl))
    · rw [Set.mem_singleton_iff.1 hx]
      exact subset_spanIn (Or.inr (subset_spanIn ⟨a₂, subset_spanIn rfl, t, subset_spanIn rfl, rfl⟩))

theorem div_mem_of_mem_spanIn_of_isUnitIn_div {R : Subalgebra k K} {g x y : K} (hx : x ∈ spanIn R {g}) (hy : IsUnitIn R (y / g)) :
    x / y ∈ R := by
  obtain ⟨c, hc, rfl⟩ := exists_mul_of_mem_spanIn_singleton hx
  have hg : g ≠ 0 := by
    intro h
    apply hy.2.1
    rw [h, div_zero]
  have e : c * g / y = c * (y / g)⁻¹ := by
    rw [inv_div]
    ring
  rw [e]
  exact R.mul_mem hc hy.2.2
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem radiusTorsorOfIdeals_subset_normalizedBlowup (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hk : KrullDomainProperty k)
    (hnf : NormalizationFinite k) {W V' : PointSpace k K} {N D : IdealSheaf k K} {r c₀ : ℕ} (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' N D r) {T : K'}
    (hTt : Transcendental K T) (hTa : IntermediateField.adjoin K {T} = ⊤) (hWv : IsNormalVariety W)
    (hbound : ∀ R ∈ V', idealMul (idealPow (pullback F.X F.π) (r * c₀)) D R ⊆ N R)
    {FW : EquivariantBoundaryVariety k K j} (hFWX : FW.X = W) (hFWG : FW.G = F.G) (hFWπ : FW.π = pullback F.X F.π)
    (hchart : ∀ (A : Subalgebra k K) (S : Set K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → F.G.IsHomogeneous A → spec A ⊆ W → S ⊆ (A : Set K) →
      (∀ f ∈ S, f ∈ F.G.pc 0) → (∀ R ∈ spec A, pullback F.X F.π R = spanIn R S) →
      spec (toricExtensionChart A S c₀ T) = {R' | R' ∈ cube W (pullback F.X F.π) c₀ T ∧ mapToExtensionField A ≤ R'})
    (hWcv : IsNormalVariety (cube W (pullback F.X F.π) c₀ T))
    (hCOW : ∀ R' ∈ cube W (pullback F.X F.π) c₀ T, ∃ Rw ∈ W, Dominates (comapBase (K := K) R') Rw)
    {Nb Db : IdealSheaf k K} (hNb : ∀ R ∈ V', Nb R = N R) (hDb : ∀ R ∈ V', Db R = D R)
    (hNc : IsCoherentIdeal (cube W (pullback F.X F.π) c₀ T) (idealAdd (pullToExtension W Nb) (idealMul (pullToExtension W Db) (spanSingleton (T ^ r))))) :
    radiusTorsorOfIdeals F.G V' N D r T ⊆ normalizedBlowup (cube W (pullback F.X F.π) c₀ T) (idealAdd (pullToExtension W Nb) (idealMul (pullToExtension W Db) (spanSingleton (T ^ r)))) := by
  intro R₀ hR₀t
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hR₀C⟩ := hR₀t
  obtain ⟨hCc, hm₁, hm₂, hm12⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isChart_torsorChart hb hnf hH hTa hRadiusTorsorChartData
  have hRW : comapBase (K := K) R₀ ∈ spec A := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.comapBase_mem_spec_of_mem_spec_torsorChart hb hk hH hTt hTa hRadiusTorsorChartData hR₀C
  have hRwV : comapBase (K := K) R₀ ∈ V' := hRadiusTorsorChartData.2.2.1 hRW
  have hRwW : comapBase (K := K) R₀ ∈ W := hH.2.1.1 hRwV
  obtain ⟨hl₀, hn₀, -⟩ := hb.pt ⟨_, hCc, hR₀C⟩
  have hCle : radiusTorsorChart A m₁ m₂ r T ≤ R₀ := RadiusTorsor.le_of_mem_spec hR₀C
  have hr : 0 < r := hH.2.2.2.2.1
  obtain ⟨huC, huiC⟩ := RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T
  unfold radiusTorsorUnit at huC huiC
  set u := algebraMap K K' (m₂ / m₁) * T ^ r with hu_def
  have hm₁' : algebraMap K K' m₁ ≠ 0 := (map_ne_zero _).2 hm₁
  have hm₂' : algebraMap K K' m₂ ≠ 0 := (map_ne_zero _).2 hm₂
  have hT0 : T ≠ 0 := fun h => hTt (h ▸ isAlgebraic_zero)
  have hu0 : u ≠ 0 := mul_ne_zero ((map_ne_zero _).2 (div_ne_zero hm₂ hm₁)) (pow_ne_zero _ hT0)
  have huU : IsUnitIn R₀ u := ⟨hCle huC, hu0, hCle huiC⟩
  have hAup : ∀ a ∈ A, algebraMap K K' a ∈ R₀ := fun a ha => hCle (map_le_torsorChart A m₁ m₂ r T (algebraMap_mem_map_of_mem ha))
  have hTR : T ∈ R₀ := by
    refine mem_of_pow_mem hn₀ hr ?_
    have e : T ^ r = algebraMap K K' (m₁ / m₂) * u := by
      rw [hu_def, map_div₀, map_div₀]
      field_simp
    rw [e]
    exact R₀.mul_mem (hAup _ hm12) huU.1
  have hN1 : N (comapBase (K := K) R₀) = spanIn _ {m₁} := (hRadiusTorsorChartData.2.2.2.2.2.2.2 _ hRW).1
  have hD1 : D (comapBase (K := K) R₀) = spanIn _ {m₂} := (hRadiusTorsorChartData.2.2.2.2.2.2.2 _ hRW).2
  have hRwFW : comapBase (K := K) R₀ ∈ FW.X := by
    rw [hFWX]
    exact hRwW
  obtain ⟨A₁, hA₁c, hA₁i, hRwA₁, hA₁X, S, hSA, hS0, hSπ⟩ := FW.πdeg0 _ hRwFW
  rw [hFWX] at hA₁X
  rw [hFWG] at hA₁i hS0
  rw [hFWπ] at hSπ
  have hA₁le : A₁ ≤ comapBase (K := K) R₀ := RadiusTorsor.le_of_mem_spec hRwA₁
  have hcc : toricExtensionChart A₁ S c₀ T ≤ R₀ := by
    refine MonomialAtPoint.normalization_le_of_isNormal (Algebra.adjoin_le (Set.union_subset ?_ ?_)) hn₀
    · intro x hx
      refine (Algebra.adjoin_le (Set.union_subset ?_ ?_) : adjoinElement A₁ T ≤ R₀) hx
      · rintro _ ⟨a, ha, rfl⟩
        exact mem_comapBase.1 (hA₁le ha)
      · intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        exact hTR
    · rintro _ ⟨s, hs, rfl⟩
      refine mem_of_pow_mem hn₀ hr ?_
      have hP : ∏ i, s i ∈ (Submodule.span (comapBase (K := K) R₀) (pullback F.X F.π (comapBase (K := K) R₀))) ^ c₀ :=
        prod_mem_pow c₀ s (fun i => Submodule.subset_span (by rw [hSπ _ hRwA₁]; exact subset_spanIn (hs i)))
      have hPr' : (∏ i, s i) ^ r ∈ (Submodule.span (comapBase (K := K) R₀) (pullback F.X F.π (comapBase (K := K) R₀))) ^ (r * c₀) := by
        rw [mul_comm, pow_mul]
        exact Submodule.pow_mem_pow _ hP r
      have hPr : (∏ i, s i) ^ r ∈ idealPow (pullback F.X F.π) (r * c₀) (comapBase (K := K) R₀) := hPr'
      have hmul : (∏ i, s i) ^ r * m₂ ∈ N (comapBase (K := K) R₀) :=
        hbound _ hRwV (subset_spanIn ⟨_, hPr, m₂, by rw [hD1]; exact subset_spanIn rfl, rfl⟩)
      rw [hN1] at hmul
      obtain ⟨c, hc, hcm⟩ := exists_mul_of_mem_spanIn_singleton hmul
      have e : (algebraMap K K' (∏ i, s i) / T) ^ r = algebraMap K K' c * u⁻¹ := by
        have h2 : (algebraMap K K' (∏ i, s i)) ^ r * algebraMap K K' m₂ = algebraMap K K' c * algebraMap K K' m₁ := by
          rw [← map_pow, ← map_mul, ← map_mul, hcm]
        have hu' : u = algebraMap K K' m₂ * T ^ r / algebraMap K K' m₁ := by
          rw [hu_def, map_div₀]
          ring
        rw [hu', inv_div, div_pow, ← mul_div_assoc, ← h2, mul_comm ((algebraMap K K' (∏ i, s i)) ^ r),
          mul_div_mul_left _ _ hm₂']
      rw [e]
      exact R₀.mul_mem (mem_comapBase.1 hc) huU.2.2
  obtain ⟨Rc, ⟨hRcS, hdc⟩, -⟩ := hb.centre hl₀ hcc
  rw [hchart A₁ S hA₁c hA₁i hA₁X hSA hS0 hSπ] at hRcS
  have hRc := hRcS.1
  have htr : ∀ R' ∈ cube W (pullback F.X F.π) c₀ T, Dominates R₀ R' →
      Dominates (comapBase (K := K) R') (comapBase (K := K) R₀) := by
    intro R' hR' hd
    obtain ⟨Rw, hRw, hdw⟩ := hCOW R' hR'
    have e : Rw = comapBase (K := K) R₀ := hv.dom_eq hWv hRw hRwW (CubeExtension.isLocalSubalgebra_comapBase hl₀)
      (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hdw) (dominates_refl _)
    rw [← e]
    exact hdw
  have hNcat : ∀ R' ∈ cube W (pullback F.X F.π) c₀ T, Dominates R₀ R' → ∀ R'' : Subalgebra k K', R' ≤ R'' →
      spanIn R'' (idealAdd (pullToExtension W Nb) (idealMul (pullToExtension W Db) (spanSingleton (T ^ r))) R') =
        spanIn R'' {algebraMap K K' m₁, algebraMap K K' m₂ * T ^ r} := by
    intro R' hR' hd R'' hle
    have hl' : IsLocalSubalgebra R' := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWcv hR').1
    have hdw := htr R' hR' hd
    have e₁ := pullToExtension_eq_spanIn_singleton_of_eq hv hWv hl' hRwW hdw (J := Nb) (by rw [hNb _ hRwV, hN1])
    have e₂ := pullToExtension_eq_spanIn_singleton_of_eq hv hWv hl' hRwW hdw (J := Db) (by rw [hDb _ hRwV, hD1])
    show spanIn R'' (spanIn R' (pullToExtension W Nb R' ∪ spanIn R' {f | ∃ a ∈ pullToExtension W Db R', ∃ b ∈ spanSingleton (T ^ r) R', f = a * b})) = _
    rw [e₁, e₂]
    exact spanIn_spanIn_union_mul_eq_pair hle _ _ _
  have hm2u : algebraMap K K' m₂ * T ^ r = u * algebraMap K K' m₁ := by
    rw [hu_def, map_div₀]
    field_simp
  obtain ⟨R₀', hR₀', hd'⟩ := hN.up hWcv hNc hRc hl₀ hn₀ hdc ⟨algebraMap K K' m₁, by
    rw [hNcat Rc hRc hdc R₀ hdc.1]
    apply Set.Subset.antisymm
    · refine spanIn_subset_of_subset_spanIn ?_
      intro x hx
      rcases hx with rfl | hx
      · exact subset_spanIn rfl
      · rw [Set.mem_singleton_iff.1 hx, hm2u]
        exact mul_mem_spanIn huU.1 (subset_spanIn rfl)
    · exact spanIn_mono (by simp)⟩
  obtain ⟨hWtv, -, hprinc, -⟩ := hN.var hWcv hNc
  obtain ⟨hl', hn', -⟩ := isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWtv hR₀'
  obtain ⟨Rc', hRc', hdc'⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup (cube W (pullback F.X F.π) c₀ T) _) _) R₀' hR₀'
  have hdd : Dominates R₀ Rc' := dominates_trans hd' hdc'
  have hAle : ∀ a ∈ A, algebraMap K K' a ∈ R₀' := by
    intro a ha
    have h1 : a ∈ comapBase (K := K) R₀ := RadiusTorsor.le_of_mem_spec hRW ha
    have h2 := (htr Rc' hRc' hdd).1 h1
    exact hdc'.1 (mem_comapBase.1 h2)
  obtain ⟨g, hg⟩ := hprinc R₀' hR₀'
  rw [hI.pull_at hWcv hRc' hl' hdc', hNcat Rc' hRc' hdd R₀' hdc'.1] at hg
  have hg0 : g ≠ 0 := by
    intro h0
    have : algebraMap K K' m₁ ∈ spanIn R₀' {g} := by
      rw [← hg]
      exact subset_spanIn (by simp)
    rw [h0] at this
    obtain ⟨c, -, hc⟩ := exists_mul_of_mem_spanIn_singleton this
    exact hm₁' (by rw [hc, mul_zero])
  obtain ⟨s, hs, hsu⟩ := exists_mem_isUnitIn_div_of_spanIn_eq_singleton hb hl' hg0 hg
  have hx1 : algebraMap K K' m₁ ∈ spanIn R₀' {g} := by
    rw [← hg]
    exact subset_spanIn (by simp)
  have hx2 : algebraMap K K' m₂ * T ^ r ∈ spanIn R₀' {g} := by
    rw [← hg]
    exact subset_spanIn (by simp)
  have huR : u ∈ R₀' ∧ u⁻¹ ∈ R₀' := by
    rcases hs with rfl | hs
    · have h1 := div_mem_of_mem_spanIn_of_isUnitIn_div hx2 hsu
      have e : algebraMap K K' m₂ * T ^ r / algebraMap K K' m₁ = u := by
        rw [hm2u]
        field_simp
      rw [e] at h1
      exact ⟨h1, (isUnitIn_of_dominates hd' h1 huU).2.2⟩
    · rw [Set.mem_singleton_iff.1 hs] at hsu
      have h1 := div_mem_of_mem_spanIn_of_isUnitIn_div hx1 hsu
      have e : algebraMap K K' m₁ / (algebraMap K K' m₂ * T ^ r) = u⁻¹ := by
        rw [hm2u]
        field_simp
      rw [e] at h1
      have h2 := (isUnitIn_of_dominates hd' h1 (isUnitIn_inv huU)).2.2
      rw [inv_inv] at h2
      exact ⟨h2, h1⟩
  have hC' : radiusTorsorChart A m₁ m₂ r T ≤ R₀' := by
    refine MonomialAtPoint.normalization_le_of_isNormal (Algebra.adjoin_le (Set.union_subset ?_ ?_)) hn'
    · rintro _ ⟨a, ha, rfl⟩
      exact hAle a ha
    · intro x hx
      rcases hx with rfl | hx
      · exact huR.1
      · rw [Set.mem_singleton_iff.1 hx]
        exact huR.2
  have hle : R₀ ≤ R₀' := by
    intro x hx
    obtain ⟨a, ha, b, hbC, hbU, rfl⟩ := (hb.spec_iff.1 hR₀C).2.2 x hx
    have hbU' := isUnitIn_of_dominates hd' (hC' hbC) hbU
    rw [div_eq_mul_inv]
    exact R₀'.mul_mem (hC' ha) hbU'.2.2
  have e : R₀ = R₀' := le_antisymm hle hd'.1
  rw [e]
  exact hR₀'
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal

import Desingularization.SemistableReduction.LogChartAlgebra.JacobianDeterminant
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartResidueField
open MvPowerSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem existsLogCoordinatesAtPrime_of_logChartTrdegEq (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (h1 : LogChartTrdegEq k) (ha : LogChartMaximalIdealSpan k) (hb2 : LogChartResidueFieldSeparable k) (hc : ExistsJacobianCoordinatesAtPolynomialPrime k) : ExistsLogCoordinatesAtPrime k := by
  intro K _ _ π A r c d e Q y W a₀ hL p hp r' φ b hsurj hbφ hker' hunit
  classical
  have hRspec : Desingularization.LogRegularModels.localizationAt A p ∈ Desingularization.LogRegularModels.spec A := ⟨p, hp, rfl⟩
  have hloc : IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p) := ((hB.spec_iff (A := A)).1 hRspec).1
  have hspan := hB.nonU_add hloc
  have hnadd : ∀ x y, x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) → y ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) → x + y ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
    intro x y hx hy
    rw [← hspan]
    exact Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hnmul : ∀ x y, x ∈ Desingularization.LogRegularModels.localizationAt A p → y ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) → x * y ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
    intro x y hx hy
    rw [← hspan]
    exact mul_mem_spanIn hx hy
  have hL0 := hL
  obtain ⟨-, -, -, -, ⟨hPA, -⟩, -⟩ := hL
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hyR : ∀ i, y i ∈ Desingularization.LogRegularModels.localizationAt A p := fun i =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  have hWR : ∀ i, W i ∈ Desingularization.LogRegularModels.localizationAt A p := fun i =>
    hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  obtain ⟨s, g, Pinv, eb, hg0, hgspan, hP⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix.exists_ker_generators_with_rightInverse φ b hbφ
  have hv : ∀ l, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e (g l)) := by
    intro l
    have := hunit (g l)
    simp only [hg0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, laurentMonomial_zero, div_one] at this
    exact this
  have hgF : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (laurentMonomial e a) → ∃ m : Fin s → ℤ, a = ∑ l, m l • g l :=
    fun a ha hu => hgspan a ((hker' a ha).2 hu)
  set z : (Fin s ⊕ Fin c ⊕ Fin d) → K := Sum.elim (fun l => laurentMonomial e (g l)) (Sum.elim y W) with hzdef
  set ψ := MvPolynomial.aeval (R := k) z with hψ
  have hzR : ∀ t, z t ∈ Desingularization.LogRegularModels.localizationAt A p := by
    rintro (l | i | i)
    · exact (hv l).1
    · exact hyR i
    · exact hWR i
  have hψR : ∀ G, ψ G ∈ Desingularization.LogRegularModels.localizationAt A p := by
    intro G
    have : ψ G ∈ Algebra.adjoin k (Set.range z) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
    exact (Algebra.adjoin_le (by rintro _ ⟨t, rfl⟩; exact hzR t)) this
  have hLplus : Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W) = ψ.range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hzdef, Set.Sum.elim_range, Set.Sum.elim_range, Set.union_assoc]
  let q : Ideal (MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) k) :=
    { carrier := {G | ψ G ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢; exact hnadd _ _ hx hy
      zero_mem' := by
        simp only [Set.mem_setOf_eq, map_zero]
        exact ⟨Subalgebra.zero_mem _, fun h => h.2.1 rfl⟩
      smul_mem' := fun x y hy => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hy ⊢; exact hnmul _ _ (hψR x) hy }
  have hqmem : ∀ G, G ∈ q ↔ ψ G ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) := fun G => Iff.rfl
  have hunitq : ∀ G, G ∉ q → Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (ψ G) := fun G hG => by
    by_contra hu; exact hG ((hqmem G).2 ⟨hψR G, hu⟩)
  have hq : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hqmem, map_one]; exact fun h => h.2 (isUnitIn_one _)
    · intro G H hGH
      by_contra hne
      push_neg at hne
      have := isUnitIn_mul (hunitq G hne.1) (hunitq H hne.2)
      rw [← map_mul] at this
      exact ((hqmem _).1 hGH).2 this
  obtain ⟨c', d', y'', W'', hz, hyq, hgen, hind, hsep, hdet⟩ := hc _ q hq
  have hWL : ∀ j, ψ (W'' j) ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W) := by
    intro j; rw [hLplus]; exact ⟨_, rfl⟩
  have haevW : ∀ P : MvPolynomial (Fin d') k, MvPolynomial.aeval (fun j => ψ (W'' j)) P = ψ (MvPolynomial.aeval W'' P) := by
    intro P; rw [MvPolynomial.comp_aeval_apply]
  have haevO : ∀ (G : MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) k) (P : MvPolynomial (Option (Fin d')) k),
      MvPolynomial.aeval (fun o => Option.elim o (ψ G) (fun j => ψ (W'' j))) P =
        ψ (MvPolynomial.aeval (fun o => Option.elim o G W'') P) := by
    intro G P
    rw [MvPolynomial.comp_aeval_apply]
    congr 2; funext o; cases o <;> rfl
  have hind' : ∀ P : MvPolynomial (Fin d') k, P ≠ 0 →
      MvPolynomial.aeval (fun j => ψ (W'' j)) P ∉ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
    intro P hP; rw [haevW]; exact hind P hP
  have hsepL : ∀ x ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W),
      ∃ P : MvPolynomial (Option (Fin d')) k,
        MvPolynomial.aeval (fun o => Option.elim o x (fun j => ψ (W'' j))) P ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) ∧
        MvPolynomial.aeval (fun o => Option.elim o x (fun j => ψ (W'' j))) (MvPolynomial.pderiv none P) ∉
          Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
    intro x hx
    rw [hLplus] at hx
    obtain ⟨G, rfl⟩ := (AlgHom.mem_range _).1 hx
    obtain ⟨P, hP1, hP2⟩ := hsep G
    exact ⟨P, by rw [haevO]; exact hP1, by rw [haevO]; exact hP2⟩
  have hsepR := hb2 K π A r c d e Q y W a₀ hL0 p hp s g hv hgF d' (fun j => ψ (W'' j)) hWL hind' hsepL
  have hmax := ha K π A r c d e Q y W a₀ hL0 p hp s g hv hgF
  have spanSub : ∀ {S T : Set K}, S ⊆ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) T → Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) S ⊆ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) T := by
    intro S T hST x hx
    have : Submodule.span (Desingularization.LogRegularModels.localizationAt A p) S ≤ Submodule.span (Desingularization.LogRegularModels.localizationAt A p) T := Submodule.span_le.2 hST
    exact this hx
  refine ⟨c', d', fun j => ψ (y'' j), fun j => ψ (W'' j), fun j => hψR _, fun j => hψR _, ?_,
    ⟨fun P hP => ?_, fun f hf => ?_⟩, hsepR, h1 K π A r c d e Q y W a₀ hL0,
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eb.symm (Equiv.refl (Fin c ⊕ Fin d)))).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin r')) hz.symm).symm, fun τ hτ => ?_⟩
  · rw [hmax]
    apply Set.Subset.antisymm
    · refine spanSub ?_
      rintro x (hx | ⟨hxL, hxN⟩)
      · exact Submodule.subset_span (Or.inl hx)
      · rw [hLplus] at hxL
        obtain ⟨G, rfl⟩ := (AlgHom.mem_range _).1 hxL
        obtain ⟨t, ht, htG⟩ := hgen G hxN
        obtain ⟨cf, hcf⟩ := (Ideal.mem_span_range_iff_exists_fun).1 htG
        have hu := hunitq t ht
        have h2 : ψ t * ψ G = ∑ i, ψ (cf i) * ψ (y'' i) := by
          rw [← map_mul, ← hcf, map_sum]; simp only [map_mul]
        have h3 : ψ G = (ψ t)⁻¹ * ∑ i, ψ (cf i) * ψ (y'' i) := by
          rw [← h2, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
        show ψ G ∈ Submodule.span (Desingularization.LogRegularModels.localizationAt A p) _
        rw [h3, Finset.mul_sum]
        refine Submodule.sum_mem _ (fun i _ => ?_)
        rw [← mul_assoc]
        exact mul_mem_spanIn (Subalgebra.mul_mem _ hu.2.2 (hψR _)) (Or.inr ⟨i, rfl⟩)
    · refine spanSub ?_
      rintro x (hx | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Or.inl hx)
      · refine Submodule.subset_span (Or.inr ⟨?_, hyq j⟩)
        rw [hLplus]; exact ⟨_, rfl⟩
  · rw [haevW]; exact hunitq _ (hind P hP)
  · obtain ⟨P, hP1, hP2⟩ := hsepR f hf
    refine ⟨P, ?_, hP1⟩
    rintro rfl
    simp at hP2
    exact hP2.2.1 rfl
  · exact isUnitIn_det_coordinateChangeSeries_of_jacobian hL0 hτ (Desingularization.LogRegularModels.localizationAt A p) b g Pinv eb hP hv (Sum.elim y'' W'') hz (hunitq _ hdet)

theorem logChartPointHasLogCoord_of_taylorExistsUnique (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hT : LogChartTaylorExistsUnique k) (h1 : LogChartTrdegEq k) (ha : LogChartMaximalIdealSpan k) (hb : LogChartResidueFieldSeparable k)
    (hc : ExistsJacobianCoordinatesAtPolynomialPrime k) : LogChartPointHasLogCoord k :=
  logChartPointHasLogCoord_of_existsLogCoordinatesAtPrime hT (existsLogCoordinatesAtPrime_of_logChartTrdegEq hB h1 ha hb hc)
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates

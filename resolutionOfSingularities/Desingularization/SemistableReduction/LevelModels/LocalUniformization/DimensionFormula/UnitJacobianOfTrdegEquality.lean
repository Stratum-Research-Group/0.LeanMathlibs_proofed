import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianOfReparametrizedCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersAtPrimesOverIntegers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem existsParametersWithUnitJacobian_of_logChartTrdegEq (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (h1 : LogChartTrdegEq vk) (ha : LogChartMaximalIdealSpan vk) (hb2 : LogChartResidueSeparable vk) (hc : ExistsJacobianParametersAtPrimeOverIntegers vk) : ExistsParametersWithUnitJacobian vk := by
  intro K _ _ π A r c d e Q y W a₀ hL p hp r' φ b hsurj hbφ hker' hunit
  classical
  have hRspec : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hloc : IsLocalSubalgebra (localizationAt A p) := ((hB.spec_iff (A := A)).1 hRspec).1
  have hspan := hB.nonU_add hloc
  have hnadd : ∀ x y, x ∈ nonunitsIn (localizationAt A p) → y ∈ nonunitsIn (localizationAt A p) → x + y ∈ nonunitsIn (localizationAt A p) := by
    intro x y hx hy
    rw [← hspan]
    exact Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hnmul : ∀ x y, x ∈ localizationAt A p → y ∈ nonunitsIn (localizationAt A p) → x * y ∈ nonunitsIn (localizationAt A p) := by
    intro x y hx hy
    rw [← hspan]
    exact mul_mem_span hx hy
  have hL0 := hL
  obtain ⟨-, hQ, ⟨hPA, -⟩, -⟩ := hL
  have hQc : ∀ a : vk.integer, (((a : k), 0) : k × (Fin r → ℤ)) ∈ Q := by
    obtain ⟨m, t, -, rfl⟩ := hQ
    exact fun a => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid a.2
  have hAR : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hyR : ∀ i, y i ∈ localizationAt A p := fun i =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  have hWR : ∀ i, W i ∈ localizationAt A p := fun i =>
    hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  obtain ⟨s, g0, Pinv, eb, hg0, hgspan, hP⟩ := exists_ker_generators_of_map_eq_single φ b hbφ
  choose cg hcg0 hcgU using fun l => hunit (g0 l) (hg0 l)
  let g : Fin s → k × (Fin r → ℤ) := fun l => (cg l, g0 l)
  have hv : ∀ l, IsUnitIn (localizationAt A p) (monomialTerm e (g l)) := hcgU
  have hgF : ∀ q ∈ Q, IsUnitIn (localizationAt A p) (monomialTerm e q) → ∃ m : Fin s → ℤ, q.2 = ∑ l, m l • (g l).2 := by
    intro q hq hu
    have h0 : q.1 ≠ 0 := fun h => hu.2.1 (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_eq_zero e h)
    exact hgspan q.2 (hker' q hq h0 hu)
  set z : (Fin s ⊕ Fin c ⊕ Fin d) → K := Sum.elim (fun l => monomialTerm e (g l)) (Sum.elim y W) with hzdef
  set ψ := MvPolynomial.aeval (R := vk.integer) z with hψ
  have hzR : ∀ t, z t ∈ localizationAt A p := by
    rintro (l | i | i)
    · exact (hv l).1
    · exact hyR i
    · exact hWR i
  have hψR : ∀ G, ψ G ∈ localizationAt A p := by
    intro G
    have : ψ G ∈ Algebra.adjoin vk.integer (Set.range z) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
    exact (Algebra.adjoin_le (by rintro _ ⟨t, rfl⟩; exact hzR t)) this
  have hLplus : Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) = ψ.range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hzdef, Set.Sum.elim_range, Set.Sum.elim_range, Set.union_assoc]
  let q : Ideal (MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) vk.integer) :=
    { carrier := {G | ψ G ∈ nonunitsIn (localizationAt A p)}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢; exact hnadd _ _ hx hy
      zero_mem' := by
        simp only [Set.mem_setOf_eq, map_zero]
        exact ⟨Subalgebra.zero_mem _, fun h => h.2.1 rfl⟩
      smul_mem' := fun x y hy => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hy ⊢; exact hnmul _ _ (hψR x) hy }
  have hqmem : ∀ G, G ∈ q ↔ ψ G ∈ nonunitsIn (localizationAt A p) := fun G => Iff.rfl
  have hunitq : ∀ G, G ∉ q → IsUnitIn (localizationAt A p) (ψ G) := fun G hG => by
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
  have hyk : ∀ G₀ : MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) vk.integer,
      MvPolynomial.aeval (R := k) z (MvPolynomial.map (algebraMap vk.integer k) G₀) = ψ G₀ :=
    fun G₀ => MvPolynomial.aeval_map_algebraMap k z G₀
  have hconst : ∀ a : vk.integer, ψ (MvPolynomial.C a) = monomialTerm e (((a : k), 0) : k × (Fin r → ℤ)) := by
    intro a
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const]
    exact MvPolynomial.aeval_C z a
  have hWL : ∀ j, ψ (W'' j) ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) := by
    intro j; rw [hLplus]; exact ⟨_, rfl⟩
  have haevW : ∀ P : MvPolynomial (Fin d') vk.integer,
      MvPolynomial.aeval (fun j => ψ (W'' j)) P = ψ (MvPolynomial.aeval W'' P) := by
    intro P; rw [MvPolynomial.comp_aeval_apply]
  have haevO : ∀ (G : MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) vk.integer) (P : MvPolynomial (Option (Fin d')) vk.integer),
      MvPolynomial.aeval (fun o => Option.elim o (ψ G) (fun j => ψ (W'' j))) P =
        ψ (MvPolynomial.aeval (fun o => Option.elim o G W'') P) := by
    intro G P
    rw [MvPolynomial.comp_aeval_apply]
    congr 2; funext o; cases o <;> rfl
  have hres1 : ∀ P : MvPolynomial (Fin d') k, IsPrimitive vk P → IsUnitIn (localizationAt A p) (MvPolynomial.aeval (fun j => ψ (W'' j)) P) := by
    intro P hP
    obtain ⟨P₀, rfl⟩ := exists_map_integer_eq_of_valuation_coeff_le_one P hP.1
    obtain ⟨n, hn⟩ := hP.2
    rw [MvPolynomial.coeff_map] at hn
    rw [MvPolynomial.aeval_map_algebraMap, haevW]
    exact hunitq _ (hind P₀ ⟨n, hn⟩)
  have hind' : ∀ P : MvPolynomial (Fin d') k, IsPrimitive vk P →
      MvPolynomial.aeval (fun j => ψ (W'' j)) P ∉ nonunitsIn (localizationAt A p) := fun P hP h => h.2 (hres1 P hP)
  have hsepL : ∀ x ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W),
      ∃ P : MvPolynomial (Option (Fin d')) k, (∀ n, vk (P.coeff n) ≤ 1) ∧
        MvPolynomial.aeval (fun o => Option.elim o x (fun j => ψ (W'' j))) P ∈ nonunitsIn (localizationAt A p) ∧
        MvPolynomial.aeval (fun o => Option.elim o x (fun j => ψ (W'' j))) (MvPolynomial.pderiv none P) ∉
          nonunitsIn (localizationAt A p) := by
    intro x hx
    rw [hLplus] at hx
    obtain ⟨G, rfl⟩ := (AlgHom.mem_range _).1 hx
    obtain ⟨P, hP1, hP2⟩ := hsep G
    refine ⟨MvPolynomial.map (algebraMap vk.integer k) P, fun n => ?_, ?_, ?_⟩
    · rw [MvPolynomial.coeff_map]; exact (P.coeff n).2
    · rw [MvPolynomial.aeval_map_algebraMap, haevO]; exact hP1
    · rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap, haevO]; exact hP2
  have hsepR := hb2 K π A r c d e Q y W a₀ hL0 p hp s g hv hgF d' (fun j => ψ (W'' j)) hWL hind' hsepL
  have hmax := ha K π A r c d e Q y W a₀ hL0 p hp s g hv hgF
  have spanSub : ∀ {S T : Set K}, S ⊆ span (localizationAt A p) T → span (localizationAt A p) S ⊆ span (localizationAt A p) T := by
    intro S T hST x hx
    have : Submodule.span (localizationAt A p) S ≤ Submodule.span (localizationAt A p) T := Submodule.span_le.2 hST
    exact this hx
  have hspanψ : ∀ H ∈ Ideal.span (Set.range y'' ∪ {x | x ∈ q ∧ ∃ a : vk.integer, x = MvPolynomial.C a}),
      ψ H ∈ Submodule.span (localizationAt A p) ({f | ∃ q₁ ∈ Q, ¬ IsUnitIn (localizationAt A p) (monomialTerm e q₁) ∧ f = monomialTerm e q₁} ∪
        Set.range (fun j => ψ (y'' j))) := by
    intro H hH
    induction hH using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩ | ⟨hxq, a, rfl⟩
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
      · refine Submodule.subset_span (Or.inl ⟨((a : k), 0), hQc a, ?_, hconst a⟩)
        rw [← hconst a]; exact ((hqmem _).1 hxq).2
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (⟨ψ a, hψR a⟩ : localizationAt A p) hx
  refine ⟨c', d', fun j => ψ (y'' j), fun j => ψ (W'' j), fun j => hψR _, fun j => hψR _, ?_,
    ⟨hres1, fun f hf => ?_⟩, hsepR, h1 K π A r c d e Q y W a₀ hL0,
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
        have hu := hunitq t ht
        have h3 : ψ G = (ψ t)⁻¹ * ψ (t * G) := by
          rw [map_mul, inv_mul_cancel_left₀ hu.2.1]
        show ψ G ∈ Submodule.span (localizationAt A p) _
        rw [h3]
        exact Submodule.smul_mem _ (⟨(ψ t)⁻¹, hu.2.2⟩ : localizationAt A p) (hspanψ _ htG)
    · refine spanSub ?_
      rintro x (hx | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Or.inl hx)
      · refine Submodule.subset_span (Or.inr ⟨?_, hyq j⟩)
        rw [hLplus]; exact ⟨_, rfl⟩
  · obtain ⟨P, hPint, hP1, hP2⟩ := hsepR f hf
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP2
      exact hP2.2.1 rfl
    obtain ⟨c₀, hc0, ⟨n0, hcn⟩, hPrim⟩ := exists_isPrimitive_C_inv_mul (vk := vk) P hP0
    have hevR : ∀ P₀ : MvPolynomial (Option (Fin d')) vk.integer,
        MvPolynomial.aeval (R := k) (fun o => Option.elim o f (fun j => ψ (W'' j))) (MvPolynomial.map (algebraMap vk.integer k) P₀) ∈ localizationAt A p := by
      intro P₀
      rw [MvPolynomial.aeval_map_algebraMap]
      have h2 : MvPolynomial.aeval (R := vk.integer) (fun o => Option.elim o f (fun j => ψ (W'' j))) P₀ ∈
          Algebra.adjoin vk.integer (Set.range (fun o => Option.elim o f (fun j => ψ (W'' j)))) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P₀, rfl⟩
      refine (Algebra.adjoin_le ?_) h2
      rintro _ ⟨o, rfl⟩
      cases o
      · exact hf
      · exact hψR _
    obtain ⟨P₀', hP₀'⟩ := exists_map_integer_eq_of_valuation_coeff_le_one _ hPrim.1
    have hc0K : algebraMap k K c₀ ≠ 0 := (map_ne_zero _).2 hc0
    have hcR : algebraMap k K c₀ ∈ localizationAt A p :=
      Subalgebra.algebraMap_mem _ (⟨c₀, by rw [hcn]; exact hPint n0⟩ : vk.integer)
    have hA : MvPolynomial.aeval (R := k) (fun o => Option.elim o f (fun j => ψ (W'' j))) (MvPolynomial.C c₀⁻¹ * P) =
        (algebraMap k K c₀)⁻¹ * MvPolynomial.aeval (R := k) (fun o => Option.elim o f (fun j => ψ (W'' j))) P := by
      rw [map_mul, MvPolynomial.aeval_C, map_inv₀]
    have hD : MvPolynomial.aeval (R := k) (fun o => Option.elim o f (fun j => ψ (W'' j)))
          (MvPolynomial.pderiv none (MvPolynomial.C c₀⁻¹ * P)) =
        (algebraMap k K c₀)⁻¹ * MvPolynomial.aeval (R := k) (fun o => Option.elim o f (fun j => ψ (W'' j)))
          (MvPolynomial.pderiv none P) := by
      rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, map_inv₀]
    have hDR : MvPolynomial.aeval (R := k) (fun o => Option.elim o f (fun j => ψ (W'' j)))
          (MvPolynomial.pderiv none (MvPolynomial.C c₀⁻¹ * P)) ∈ localizationAt A p := by
      rw [← hP₀', MvPolynomial.pderiv_map]; exact hevR _
    have hcU : IsUnitIn (localizationAt A p) (algebraMap k K c₀) :=
      isUnitIn_of_isUnitIn_mul hcR hDR (by rw [hD, mul_inv_cancel_left₀ hc0K]; exact hP2)
    exact ⟨MvPolynomial.C c₀⁻¹ * P, hPrim, by rw [hA]; exact hnmul _ _ hcU.2.2 hP1⟩
  · have hJU := isUnitIn_jacobian_reparametrizedCoordinates hL0 hτ (localizationAt A p) b g Pinv eb hP hv
      (fun i => MvPolynomial.map (algebraMap vk.integer k) (Sum.elim y'' W'' i)) hz (by
        have hdm : Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') => MvPolynomial.pderiv (hz.symm l)
              (MvPolynomial.map (algebraMap vk.integer k) (Sum.elim y'' W'' i))) =
            MvPolynomial.map (algebraMap vk.integer k) (Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') =>
              MvPolynomial.pderiv (hz.symm l) (Sum.elim y'' W'' i))) := by
          rw [RingHom.map_det]; congr 1; ext i l; simp [MvPolynomial.pderiv_map]
        show IsUnitIn _ (MvPolynomial.aeval z (Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') => MvPolynomial.pderiv (hz.symm l)
              (MvPolynomial.map (algebraMap vk.integer k) (Sum.elim y'' W'' i)))))
        rw [hdm, hyk]; exact hunitq _ hdet)
    have hy1 : ∀ G₀ : MvPolynomial (Fin s ⊕ Fin c ⊕ Fin d) vk.integer,
        MvPolynomial.aeval (R := k) (Sum.elim (fun l => monomialTerm e (g l)) (Sum.elim y W)) (MvPolynomial.map (algebraMap vk.integer k) G₀) = ψ G₀ := hyk
    simp only [Sum.elim_inl, Sum.elim_inr, hy1] at hJU
    exact hJU

theorem pointsOfLogChartGood_of_logChartTrdegEq (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hT : LogChartTaylorExistsUnique vk) (h1 : LogChartTrdegEq vk) (ha : LogChartMaximalIdealSpan vk) (hb : LogChartResidueSeparable vk)
    (hc : ExistsJacobianParametersAtPrimeOverIntegers vk) (hM5 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.FaceCutOutByVertices.{u}) : PointsOfLogChartGood vk :=
  pointsOfLogChartGood_of_existsParametersWithUnitJacobian hM5 hT (existsParametersWithUnitJacobian_of_logChartTrdegEq hB h1 ha hb hc)
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters

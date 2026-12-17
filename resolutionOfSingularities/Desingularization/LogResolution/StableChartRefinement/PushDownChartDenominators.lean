import Desingularization.LogResolution.StableChartRefinement.UnitDivMonomialDenominator
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem pushDownChart_denOver : PushedChartDenOver (X := X) (Y := Y) := by
  intro Z _j _hj hZ H₀ hG
  obtain ⟨T, hDT, hTA⟩ := exists_finset_adjoinVars_le_adjoin_groundUnion hZ.1 Z
  have ht : ∀ t ∈ T, ∃ n ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀),
      ∃ d ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ‖Z.Qb d‖ = 1 ∧ t = n / d :=
    fun t htT => exists_eq_div_of_extendedPoint_mem_chart Z hG ((hasMonomialDenominators_map_adjoinVars Z).1 (Subalgebra.mem_map.2 ⟨t, hTA t htT, rfl⟩))
  choose! nt hnt dt hdt hdt1 htq using ht
  choose! β hβ hhβ ne hne de hde hne1 hde1 α hα using exists_denominator_eq_unit_div_mul_monomial Z hG
  refine ⟨T.image dt ∪ H₀.image ne ∪ H₀.image de, fun c ϑ hT hK C' hR hX => ?_⟩
  have kdt : ∀ t ∈ T, ‖ϑ (dt t)‖ = 1 := fun t h =>
    (hK _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))).trans (hdt1 t h)
  have kne : ∀ h ∈ H₀, ‖ϑ (ne h)‖ = 1 := fun t h =>
    (hK _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))).trans (hne1 t h)
  have kde : ∀ h ∈ H₀, ‖ϑ (de h)‖ = 1 := fun t h =>
    (hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))).trans (hde1 t h)
  have hmono : ∀ h ∈ H₀, C'.IsMonomial (ϑ (β h)) := fun h hh =>
    isMonomial_apply_of_eq_unit_div_mul_monomial Z hR hX (hne h hh) (hde h hh) (kne h hh) (kde h hh) (α h) (hα h hh)
  set P := ∏ h ∈ H₀, β h with hPdef
  have hP : P ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := prod_mem (fun h hh => hβ h hh)
  have hPm : C'.IsMonomial (ϑ P) := by
    rw [hPdef, map_prod]
    exact Finset.prod_induction _ C'.IsMonomial (fun _ _ => isMonomial_mul C') (isMonomial_of_norm_eq_one C' (one_mem _) (by simp)) hmono
  have hpow : ∀ x ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ∃ m : ℕ,
      x * P ^ m ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, mul_one]; exact (isAffineModel_adjoinVars hZ.1 Z).1.ground_subset _ hx⟩
      refine ⟨1, ?_⟩
      rw [pow_one, hPdef, ← Finset.mul_prod_erase H₀ β hx, ← mul_assoc]
      exact mul_mem (hhβ x hx) (prod_mem (fun h hh => hβ h (Finset.mem_of_mem_erase hh)))
    | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨mx, hmx⟩ := hx
      obtain ⟨my, hmy⟩ := hy
      refine ⟨mx + my, ?_⟩
      have : (x + y) * P ^ (mx + my) = (x * P ^ mx) * P ^ my + (y * P ^ my) * P ^ mx := by ring
      rw [this]; exact add_mem (mul_mem hmx (pow_mem hP _)) (mul_mem hmy (pow_mem hP _))
    | mul x y _ _ hx hy =>
      obtain ⟨mx, hmx⟩ := hx
      obtain ⟨my, hmy⟩ := hy
      refine ⟨mx + my, ?_⟩
      have : (x * y) * P ^ (mx + my) = (x * P ^ mx) * (y * P ^ my) := by ring
      rw [this]; exact mul_mem hmx hmy
  constructor
  · intro z hz
    obtain ⟨d, hd, rfl⟩ := Subalgebra.mem_map.1 hz
    have hle : (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg T)).map ϑ ≤ C'.R := by
      rw [← adjoin_image_eq_map]
      apply Algebra.adjoin_le
      rintro _ ⟨t, htT | htT, rfl⟩
      · exact apply_mem_centerRing_of_mem_adjoin Z hR (Algebra.subset_adjoin (Or.inl htT))
      rw [htq t htT]
      exact apply_div_mem_centerRing_of_norm_eq_one Z hR (hnt t htT) (hdt t htT) (kdt t htT)
    exact hle (Subalgebra.mem_map.2 ⟨d, hDT hd, rfl⟩)
  · intro f hf
    have hf' : f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
      rw [← hR.1]; exact hf
    obtain ⟨g, hg, h', hh', hw, rfl⟩ := hf'
    obtain ⟨nn, hnn, rfl⟩ := exists_apply_eq_of_mem_adjoin_image hg
    obtain ⟨dd, hdd, rfl⟩ := exists_apply_eq_of_mem_adjoin_image hh'
    have hdd1 : ‖ϑ dd‖ = 1 := by
      have : ‖ϑ dd‖₊ = 1 := hw
      simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    have hdd0 : ϑ dd ≠ 0 := by intro h0; rw [h0] at hdd1; simp at hdd1
    obtain ⟨mn, hmn⟩ := hpow nn hnn
    obtain ⟨md, hmd⟩ := hpow dd hdd
    refine ⟨ϑ (dd * P ^ md * P ^ mn), Subalgebra.mem_map.2 ⟨_, mul_mem hmd (pow_mem hP _), rfl⟩, ?_, ?_⟩
    · rw [map_mul, map_mul, map_pow, map_pow]
      exact isMonomial_mul C' (isMonomial_mul C' (isMonomial_of_norm_eq_one C' (apply_mem_centerRing_of_mem_adjoin Z hR hdd) hdd1) (isMonomial_pow C' hPm md)) (isMonomial_pow C' hPm mn)
    · refine Subalgebra.mem_map.2 ⟨nn * P ^ mn * P ^ md, mul_mem hmn (pow_mem hP _), ?_⟩
      simp only [map_mul, map_pow]
      field_simp

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
